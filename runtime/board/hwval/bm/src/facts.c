/*
 * Bare-metal kit, P0: board facts and a write test (bm_facts.efi).
 *
 * Reads CPUID, IA32_PAT, the MTRRs, CR0/CR4, IA32_TSC_ADJUST and the
 * split-lock/UC-lock controls (only where CPUID enumerates them) on every CPU;
 * measures the TSC offset of each AP against the BSP; finds the MADT, HPET
 * and MCFG tables; checks that the kit's page tables and PAT work (a short
 * load/store timing per memory type on the kit's own RAM); writes
 * \kraken\bm-<stamp>\facts.txt on the boot stick, reads it back, and shows a
 * large-font digest. Writes no device register, no MTRR, no NVRAM.
 */
#include "bm.h"
#include "facts.h"

static char out_mem[256 * 1024];
static struct tbuf T;
struct cpu_feat F;
struct mtrr_state M;
/* Results of facts_run, for the digest and the kit's checks. */
int win, hpet_read, win_all_wb;
u64 hpet_cap, hpet_c1, hpet_c2, all, rtt_max;
u32 n_atom, n_core, pat_same, mtrr_same, cr3_same;
i64 skew_max;

struct cpu_rec {
    int valid, if_on, have_adj, have_cc, have_mc;
    u32 apic, core_type;
    u64 pat, cr0, cr3, cr4, tsc_adj, core_caps, mem_ctrl, mtrr_crc, rsp;
};
static struct cpu_rec rec[BM_MAXCPU];
static struct mtrr_state cpu_mtrr[BM_MAXCPU];

static void job_percpu(int slot, void *arg)
{
    (void)arg;
    struct cpu_rec *r = &rec[slot];
    struct mtrr_state *mp = &cpu_mtrr[slot];
    u32 c[4];
    msr_guard_on(slot);
    r->apic = cpu_apic_id();
    r->core_type = cpu_core_type();
    r->if_on = (rflags() >> 9) & 1;
    r->cr0 = rdcr0();
    r->cr3 = rdcr3();
    r->cr4 = rdcr4();
    r->rsp = (u64)&c;
    bm_cpuid(1, 0, c);
    if (c[3] >> 16 & 1) r->pat = rdmsr(0x277);
    bm_cpuid(0, 0, c);
    u32 maxl = c[0];
    int cc = 0, ucl = 0;
    if (maxl >= 7) {
        bm_cpuid(7, 0, c);
        if (c[1] >> 1 & 1) r->have_adj = rdmsr_safe(0x3B, &r->tsc_adj) ? 1 : -1;
        cc = c[3] >> 30 & 1;
        if (c[0] >= 2) { bm_cpuid(7, 2, c); ucl = c[3] >> 6 & 1; }
    }
    if (cc) r->have_cc = rdmsr_safe(0xCF, &r->core_caps) ? 1 : -1;
    /* MSR_MEMORY_CTRL (33H) only where split-lock or UC-lock disable is enumerated (SDM 11.1.2.3). */
    if ((r->have_cc == 1 && (r->core_caps & 0x30)) || ucl) r->have_mc = rdmsr_safe(0x33, &r->mem_ctrl) ? 1 : -1;
    mtrr_read(mp);
    msr_guard_off(slot);
    r->mtrr_crc = crc32(mp, sizeof *mp);
    r->valid = 1;
}

/* ---- TSC offset of AP `k` against the BSP, by ping-pong ---- */
#define SKEW_N 4000
static struct {
    volatile u64 req __attribute__((aligned(64)));
    volatile u64 resp __attribute__((aligned(64)));
    volatile u64 t1 __attribute__((aligned(64)));
} sk;
struct skew_res { i64 lo, hi; u64 rtt_min; };
static struct skew_res skew[BM_MAXCPU];
static void job_skew(int slot, void *arg)
{
    int k = (int)(u64)arg;
    if (slot == k) {
        for (u64 i = 1; i <= SKEW_N; i++) {
            while (__atomic_load_n(&sk.req, __ATOMIC_ACQUIRE) != i) cpu_relax();
            sk.t1 = rdtsc_ordered();
            __atomic_store_n(&sk.resp, i, __ATOMIC_RELEASE);
        }
    } else if (slot == 0) {
        i64 lo = (i64)0x8000000000000000ULL, hi = 0x7FFFFFFFFFFFFFFFLL;
        u64 rmin = ~0ULL;
        for (u64 i = 1; i <= SKEW_N; i++) {
            u64 t0 = rdtsc_ordered();
            __atomic_store_n(&sk.req, i, __ATOMIC_RELEASE);
            while (__atomic_load_n(&sk.resp, __ATOMIC_ACQUIRE) != i) cpu_relax();
            u64 t2 = rdtsc_ordered();
            i64 t1 = (i64)sk.t1;
            /* AP clock = BSP clock + d, and the AP read happened in [t0, t2]: d in [t1-t2, t1-t0]. */
            if (t1 - (i64)t2 > lo) lo = t1 - (i64)t2;
            if (t1 - (i64)t0 < hi) hi = t1 - (i64)t0;
            if (t2 - t0 < rmin) rmin = t2 - t0;
        }
        skew[k].lo = lo; skew[k].hi = hi; skew[k].rtt_min = rmin;
    }
}

/* ---- memory types: enter and leave the kit's tables on every CPU ---- */
void job_enter(int slot, void *arg) { (void)arg; win_enter_this_cpu(slot); }
void job_leave(int slot, void *arg) { (void)arg; win_leave_this_cpu(slot); }
struct type_res { u64 ld, st, ld_same; };
static struct type_res tres[MT_N];
static u64 line_addr(int mt, int i) { return win_type_base(mt) + (u64)(i % 128) * 4096 + (u64)(i / 128) * 64; }
static void measure_types(void)
{
    volatile u64 sink = 0;
    /* One pass over every line first: TLB entries and (for WB/WT) cache fills. */
    for (int mt = 0; mt < MT_N; mt++)
        for (int i = 0; i < 256; i++) sink += *(volatile u64 *)line_addr(mt, i);
    for (int mt = 0; mt < MT_N; mt++) {
        u64 t = rdtsc_ordered();
        for (int i = 0; i < 256; i++) sink += *(volatile u64 *)line_addr(mt, i);
        tres[mt].ld = (rdtsc_ordered() - t) / 256;
        t = rdtsc_ordered();
        for (int i = 0; i < 256; i++) *(volatile u64 *)line_addr(mt, i) = (u64)i;
        __asm__ volatile("sfence; mfence" ::: "memory");
        tres[mt].st = (rdtsc_ordered() - t) / 256;
        t = rdtsc_ordered();
        for (int i = 0; i < 256; i++) sink += *(volatile u64 *)line_addr(mt, 0);
        tres[mt].ld_same = (rdtsc_ordered() - t) / 256;
    }
    (void)sink;
}

/* ---- firmware leaf for an identity-mapped address ---- */
static int fw_leaf(u64 va, u64 *e, unsigned *pat_idx)
{
    u64 *t = (u64 *)(rdcr3() & 0x000FFFFFFFFFF000ULL);
    for (int lvl = 3; lvl >= 0; lvl--) {
        u64 x = t[(va >> (12 + 9 * lvl)) & 511];
        if (!(x & 1)) return 0;
        if (lvl == 0 || (lvl <= 2 && (x & 0x80))) {
            int large = lvl != 0;
            *e = x;
            *pat_idx = (unsigned)((x & (large ? 0x1000ULL : 0x80ULL)) != 0) << 2 | (unsigned)((x >> 4) & 1) << 1 | (unsigned)((x >> 3) & 1);
            return 1;
        }
        t = (u64 *)(x & 0x000FFFFFFFFFF000ULL);
    }
    return 0;
}

void facts_status(const char *k, EFI_STATUS s)
{
    tb_s(&T, k); tb_s(&T, ": "); tb_s(&T, EFI_ERROR(s) ? "FAILED " : "ok "); tb_x(&T, s, 16); tb_c(&T, '\n');
}

static void c16_to_tb(const CHAR16 *w)
{
    for (int i = 0; w && w[i] && i < 80; i++) tb_c(&T, w[i] < 128 ? (char)w[i] : '?');
}

static const char *core_name(u32 t) { return t == 0x20 ? "atom" : t == 0x40 ? "core" : t == 0 ? "-" : "other"; }

static void facts_header(void)
{
    tb_s(&T, "# Kraken bare-metal kit: board facts (bm_facts, P0)\n");
    tb_s(&T, "firmware: "); c16_to_tb(ST->FirmwareVendor); tb_s(&T, " rev "); tb_x(&T, ST->FirmwareRevision, 8);
    tb_s(&T, " uefi "); tb_u(&T, ST->Hdr.Revision >> 16); tb_c(&T, '.'); tb_u(&T, (ST->Hdr.Revision & 0xFFFF) / 10); tb_c(&T, '\n');
    tb_ks(&T, "cpu.vendor", F.vendor);
    tb_ks(&T, "cpu.brand", F.brand);
    tb_s(&T, "cpu.family_model_stepping: "); tb_x(&T, F.family, 2); tb_c(&T, ' '); tb_x(&T, F.model, 2); tb_c(&T, ' '); tb_u(&T, F.stepping); tb_c(&T, '\n');
    tb_kx(&T, "cpu.max_leaf", F.max_leaf);
    tb_kx(&T, "cpu.max_ext_leaf", F.max_ext);
    tb_kv(&T, "cpu.hybrid", (u64)F.hybrid);
    tb_kv(&T, "cpu.pat", (u64)F.pat);
    tb_kv(&T, "cpu.mtrr", (u64)F.mtrr);
    tb_kv(&T, "cpu.self_snoop", (u64)F.self_snoop);
    tb_kv(&T, "cpu.invariant_tsc", (u64)F.invariant_tsc);
    tb_kv(&T, "cpu.tsc_adjust_msr", (u64)F.tsc_adjust);
    tb_kv(&T, "cpu.tsc_hz_cpuid", F.tsc_hz);
    tb_kv(&T, "cpu.core_capabilities_msr", (u64)F.core_caps);
    tb_kv(&T, "cpu.uc_lock_disable_cpuid", (u64)F.uc_lock_cpuid);
    tb_kv(&T, "cpu.sse2", (u64)F.sse2);
    tb_kv(&T, "cpu.avx", (u64)F.avx);
    tb_kv(&T, "cpu.cx16", (u64)F.cx16);
    tb_kv(&T, "cpu.clflushopt", (u64)F.clflushopt);
    tb_kv(&T, "cpu.rdtscp", (u64)F.rdtscp);
    tb_kv(&T, "cpu.x2apic", (u64)F.x2apic);
    tb_kv(&T, "cpu.la57_supported", (u64)F.la57_cpu);
    tb_kx(&T, "bsp.cr0", rdcr0());
    tb_kx(&T, "bsp.cr4", rdcr4());
    tb_kx(&T, "bsp.ia32_pat_firmware", F.pat ? rdmsr(0x277) : 0);
    /* MTRRs */
    tb_kv(&T, "mtrr.present", (u64)M.present);
    if (M.present) {
        tb_kx(&T, "mtrr.cap", M.cap);
        tb_kx(&T, "mtrr.def_type", M.def_type);
        tb_ks(&T, "mtrr.default", mtrr_type_name((int)(M.def_type & 0xFF)));
        for (int i = 0; i < 11; i++) { tb_s(&T, "mtrr.fixed["); tb_u(&T, (u64)i); tb_s(&T, "]: "); tb_x(&T, M.fixed[i], 16); tb_c(&T, '\n'); }
        for (u32 n = 0; n < M.nvar; n++) {
            tb_s(&T, "mtrr.var["); tb_u(&T, n); tb_s(&T, "]: base "); tb_x(&T, M.var_base[n], 16);
            tb_s(&T, " mask "); tb_x(&T, M.var_mask[n], 16);
            if (M.var_mask[n] >> 11 & 1) { tb_c(&T, ' '); tb_s(&T, mtrr_type_name((int)(M.var_base[n] & 0xFF))); }
            else tb_s(&T, " off");
            tb_c(&T, '\n');
        }
    }
    /* ACPI */
    tb_kv(&T, "acpi.xsdt", (u64)ACPI.have_xsdt);
    tb_kv(&T, "acpi.madt.lapic_enabled", ACPI.lapic_enabled);
    tb_kv(&T, "acpi.madt.lapic_total", ACPI.lapic_total);
    tb_kv(&T, "acpi.madt.x2apic_entries", ACPI.x2apic_entries);
    for (u32 i = 0; i < ACPI.n_ioapic; i++) {
        tb_s(&T, "acpi.ioapic["); tb_u(&T, i); tb_s(&T, "]: id "); tb_u(&T, ACPI.ioapic[i].id);
        tb_s(&T, " addr "); tb_x(&T, ACPI.ioapic[i].addr, 8); tb_s(&T, " gsi "); tb_u(&T, ACPI.ioapic[i].gsi);
        tb_s(&T, " mtrr "); tb_s(&T, mtrr_type_name(mtrr_type_of(&M, ACPI.ioapic[i].addr))); tb_c(&T, '\n');
    }
    tb_kx(&T, "acpi.hpet.base", ACPI.hpet_base);
    if (ACPI.hpet_base) tb_ks(&T, "acpi.hpet.mtrr", mtrr_type_name(mtrr_type_of(&M, ACPI.hpet_base)));
    for (u32 i = 0; i < ACPI.n_mcfg; i++) {
        tb_s(&T, "acpi.mcfg["); tb_u(&T, i); tb_s(&T, "]: base "); tb_x(&T, ACPI.mcfg_ent[i].base, 16);
        tb_s(&T, " seg "); tb_u(&T, ACPI.mcfg_ent[i].seg); tb_s(&T, " bus "); tb_u(&T, ACPI.mcfg_ent[i].bus0);
        tb_c(&T, '-'); tb_u(&T, ACPI.mcfg_ent[i].bus1);
        tb_s(&T, " mtrr "); tb_s(&T, mtrr_type_name(mtrr_type_of(&M, ACPI.mcfg_ent[i].base))); tb_c(&T, '\n');
    }
}

struct tbuf *facts_tb(void) { return &T; }

/* The static facts: CPUID, MTRRs and ACPI of the BSP. */
void facts_begin(void)
{
    tb_init(&T, out_mem, sizeof out_mem);
    cpu_features(&F);
    mtrr_read(&M);
    acpi_scan();
    facts_header();
}

/* MP services: the processor list, then every AP into the kit's job loop. */
void facts_mp(void)
{
    /* MP services. */
    mp_init();
    tb_kv(&T, "mp.present", (u64)MP.present);
    tb_kv(&T, "mp.total", MP.total);
    tb_kv(&T, "mp.enabled", MP.enabled);
    for (u64 i = 0; i < MP.total && i < BM_MAXCPU; i++) {
        tb_s(&T, "mp.proc["); tb_u(&T, i); tb_s(&T, "]: apic "); tb_u(&T, MP.proc[i].proc_id);
        tb_s(&T, " flags "); tb_x(&T, MP.proc[i].flags, 2); tb_s(&T, " pkg "); tb_u(&T, MP.proc[i].pkg);
        tb_s(&T, " core "); tb_u(&T, MP.proc[i].core); tb_s(&T, " thread "); tb_u(&T, MP.proc[i].thread); tb_c(&T, '\n');
    }
    mp_launch();
    tb_kx(&T, "mp.startup_all_aps_status", MP.status_start);
    tb_kv(&T, "mp.nonblocking", (u64)MP.nonblocking);
    tb_kv(&T, "mp.slots", mp_nslots);
    all = mp_nslots >= 64 ? ~0ULL : (1ULL << mp_nslots) - 1;

}

/* The per-CPU facts, TSC offsets and memory-type timing (APs launched). */
void facts_run(void)
{
    /* Firmware services (AllocatePages) only below TPL_NOTIFY: tables first. */
    win = win_build(&M);
    EFI_TPL old = BS->RaiseTPL(TPL_HIGH_LEVEL);
    mp_run(job_percpu, NULL, all);
    for (u32 k = 1; k < mp_nslots; k++) {
        sk.req = 0; sk.resp = 0;
        mp_run(job_skew, (void *)(u64)k, 1ULL | 1ULL << k);
    }
    /* Memory types on the kit's tables (built above; every CPU switches; the BSP measures). */
    if (win) {
        mp_run(job_enter, NULL, all);
        measure_types();
        mp_run(job_leave, NULL, all);
    }
    /* HPET capabilities and two counter reads, through the firmware's mapping,
       only if that mapping is UC by MTRR and not WC by PAT. */
    if (ACPI.hpet_base && mtrr_type_of(&M, ACPI.hpet_base) == 0) {
        u64 e; unsigned pi;
        if (fw_leaf(ACPI.hpet_base, &e, &pi) && ((F.pat ? rdmsr(0x277) : 0x0007040600070406ULL) >> (8 * pi) & 0xFF) != 1) {
            hpet_cap = mmio_r64(ACPI.hpet_base);
            hpet_c1 = mmio_r64(ACPI.hpet_base + 0xF0);
            hpet_c2 = mmio_r64(ACPI.hpet_base + 0xF0);
            hpet_read = 1;
        }
    }
    BS->RestoreTPL(old);
    /* Per CPU. */
    n_atom = 0; n_core = 0; pat_same = 1; mtrr_same = 1; cr3_same = 1;
    for (u32 k = 0; k < mp_nslots; k++) {
        struct cpu_rec *r = &rec[k];
        if (!r->valid) continue;
        if (r->core_type == 0x20) n_atom++;
        if (r->core_type == 0x40) n_core++;
        if (r->pat != rec[0].pat) pat_same = 0;
        if (r->mtrr_crc != rec[0].mtrr_crc) mtrr_same = 0;
        if ((r->cr3 & ~0xFFFULL) != (rec[0].cr3 & ~0xFFFULL)) cr3_same = 0;
        tb_s(&T, "cpu["); tb_u(&T, k); tb_s(&T, "]: apic "); tb_u(&T, r->apic);
        tb_s(&T, " type "); tb_s(&T, core_name(r->core_type));
        tb_s(&T, " if "); tb_u(&T, (u64)r->if_on);
        tb_s(&T, " pat "); tb_x(&T, r->pat, 16);
        tb_s(&T, " cr0 "); tb_x(&T, r->cr0, 8); tb_s(&T, " cr3 "); tb_x(&T, r->cr3, 12); tb_s(&T, " cr4 "); tb_x(&T, r->cr4, 8);
        tb_s(&T, " mtrr_crc "); tb_x(&T, r->mtrr_crc, 8);
        tb_s(&T, " tsc_adjust "); if (r->have_adj == 1) tb_i(&T, (i64)r->tsc_adj); else tb_s(&T, r->have_adj ? "faulted" : "n/a");
        tb_s(&T, " core_caps "); if (r->have_cc == 1) tb_x(&T, r->core_caps, 8); else tb_s(&T, r->have_cc ? "faulted" : "n/a");
        tb_s(&T, " mem_ctrl "); if (r->have_mc == 1) tb_x(&T, r->mem_ctrl, 8); else tb_s(&T, r->have_mc ? "faulted" : "n/a");
        tb_s(&T, " stack "); tb_x(&T, r->rsp, 12);
        tb_c(&T, '\n');
    }
    /* MTRRs that differ from the BSP's, per CPU. */
    for (u32 k = 1; k < mp_nslots; k++) {
        const struct mtrr_state *a = &cpu_mtrr[0], *b = &cpu_mtrr[k];
        if (!rec[k].valid || rec[k].mtrr_crc == rec[0].mtrr_crc) continue;
        if (a->def_type != b->def_type) { tb_s(&T, "mtrr.diff["); tb_u(&T, k); tb_s(&T, "]: def_type "); tb_x(&T, b->def_type, 16); tb_c(&T, '\n'); }
        for (int i = 0; i < 11; i++)
            if (a->fixed[i] != b->fixed[i]) { tb_s(&T, "mtrr.diff["); tb_u(&T, k); tb_s(&T, "]: fixed["); tb_u(&T, (u64)i); tb_s(&T, "] "); tb_x(&T, b->fixed[i], 16); tb_c(&T, '\n'); }
        for (u32 n = 0; n < b->nvar; n++)
            if (a->var_base[n] != b->var_base[n] || a->var_mask[n] != b->var_mask[n]) {
                tb_s(&T, "mtrr.diff["); tb_u(&T, k); tb_s(&T, "]: var["); tb_u(&T, n); tb_s(&T, "] base ");
                tb_x(&T, b->var_base[n], 16); tb_s(&T, " mask "); tb_x(&T, b->var_mask[n], 16); tb_c(&T, '\n');
            }
    }
    tb_kv(&T, "cpus.same_pat", pat_same);
    tb_kv(&T, "cpus.same_mtrrs", mtrr_same);
    tb_kv(&T, "cpus.same_cr3", cr3_same);
    tb_kv(&T, "cpus.atom", n_atom);
    tb_kv(&T, "cpus.core", n_core);
    skew_max = 0; rtt_max = 0;
    for (u32 k = 1; k < mp_nslots; k++) {
        tb_s(&T, "tsc.offset["); tb_u(&T, k); tb_s(&T, "]: in ["); tb_i(&T, skew[k].lo); tb_s(&T, ", ");
        tb_i(&T, skew[k].hi); tb_s(&T, "] ticks, min round trip "); tb_u(&T, skew[k].rtt_min); tb_c(&T, '\n');
        i64 a = skew[k].lo > 0 ? skew[k].lo : (skew[k].hi < 0 ? -skew[k].hi : 0);
        if (a > skew_max) skew_max = a;
        if (skew[k].rtt_min > rtt_max) rtt_max = skew[k].rtt_min;
    }
    tb_kv(&T, "tsc.offset_outside_window_max", (u64)skew_max);
    tb_kv(&T, "split_lock_disable_supported", rec[0].have_cc == 1 ? (rec[0].core_caps >> 5 & 1) : 0);
    tb_kv(&T, "split_lock_disable_on", rec[0].have_mc == 1 ? (rec[0].mem_ctrl >> 29 & 1) : 0);
    tb_kv(&T, "uc_lock_disable_on", rec[0].have_mc == 1 ? (rec[0].mem_ctrl >> 28 & 1) : 0);
    tb_kv(&T, "window.ok", (u64)win);
    if (!win) tb_ks(&T, "window.refusal", WIN.refusal);
    else {
        tb_kx(&T, "window.phys", WIN.phys);
        tb_kx(&T, "window.alias", WIN.alias);
        tb_kx(&T, "window.pat_kit", BM_PAT_KRAKEN);
        /* The window must be WB by every CPU's MTRRs, not only the BSP's (Table 14-7). */
        for (u32 k = 0; k < mp_nslots; k++) {
            if (!rec[k].valid) continue;
            tb_s(&T, "window.mtrr_type["); tb_u(&T, k); tb_s(&T, "]: ");
            tb_s(&T, mtrr_type_name(mtrr_type_of(&cpu_mtrr[k], WIN.phys))); tb_c(&T, '\n');
        }
        for (int mt = 0; mt < MT_N; mt++) {
            tb_s(&T, "types."); tb_s(&T, mt_name[mt]); tb_s(&T, ": load "); tb_u(&T, tres[mt].ld);
            tb_s(&T, " store "); tb_u(&T, tres[mt].st); tb_s(&T, " load_same_line "); tb_u(&T, tres[mt].ld_same);
            tb_s(&T, " ticks\n");
        }
    }
    tb_kv(&T, "hpet.read", (u64)hpet_read);
    if (hpet_read) { tb_kx(&T, "hpet.gen_cap_id", hpet_cap); tb_kx(&T, "hpet.main_cntr_1", hpet_c1); tb_kx(&T, "hpet.main_cntr_2", hpet_c2); }

    /* The window is usable for tests only if it is WB by every CPU's MTRRs. */
    win_all_wb = win;
    for (u32 k = 0; k < mp_nslots && win; k++)
        if (rec[k].valid && mtrr_type_of(&cpu_mtrr[k], WIN.phys) != 6) win_all_wb = 0;
    tb_kv(&T, "window.wb_on_every_cpu", (u64)win_all_wb);
}

int facts_split_lock_on(void) { return rec[0].have_mc == 1 && (rec[0].mem_ctrl >> 29 & 1); }
int facts_uc_lock_on(void) { return rec[0].have_mc == 1 && (rec[0].mem_ctrl >> 28 & 1); }

int bm_under_hypervisor(void)
{
    u32 c[4];
    bm_cpuid(1, 0, c);
    return (int)(c[2] >> 31 & 1);
}

/* The digest's facts lines. */
void facts_digest(void)
{
    char line[64];
    struct tbuf L;
    tb_init(&L, line, sizeof line); tb_s(&L, "CPUS "); tb_u(&L, mp_nslots); tb_s(&L, "/"); tb_u(&L, MP.enabled);
    tb_s(&L, MP.present ? " MP OK" : " NO MP"); tb_s(&L, " ATOM "); tb_u(&L, n_atom); tb_s(&L, " CORE "); tb_u(&L, n_core); dg_line(line);
    tb_init(&L, line, sizeof line); tb_s(&L, "PAT "); tb_h(&L, rec[0].pat, 16); tb_s(&L, pat_same ? " SAME" : " DIFF"); dg_line(line);
    tb_init(&L, line, sizeof line); tb_s(&L, "MTRR DEF "); tb_s(&L, mtrr_type_name((int)(M.def_type & 0xFF))); tb_s(&L, " VAR ");
    tb_u(&L, M.nvar); tb_s(&L, mtrr_same ? " SAME" : " DIFF"); dg_line(line);
    tb_init(&L, line, sizeof line); tb_s(&L, "TSC INV "); tb_u(&L, (u64)F.invariant_tsc); tb_s(&L, " OFS "); tb_u(&L, (u64)skew_max);
    tb_s(&L, " RTT "); tb_u(&L, rtt_max); dg_line(line);
    tb_init(&L, line, sizeof line); tb_s(&L, "SPLITLOCK ");
    tb_s(&L, rec[0].have_cc == 0 ? "NOT ENUM" : rec[0].have_cc < 0 ? "MSR FAULT" : !(rec[0].core_caps >> 5 & 1) ? "NO" : (rec[0].mem_ctrl >> 29 & 1) ? "ON" : "OFF");
    tb_s(&L, " UCLOCK "); tb_s(&L, rec[0].have_mc != 1 ? "-" : (rec[0].mem_ctrl >> 28 & 1) ? "ON" : "OFF"); dg_line(line);
    if (win) {
        tb_init(&L, line, sizeof line); tb_s(&L, "LD WB "); tb_u(&L, tres[0].ld); tb_s(&L, " WT "); tb_u(&L, tres[1].ld);
        tb_s(&L, " UC "); tb_u(&L, tres[2].ld); tb_s(&L, " WC "); tb_u(&L, tres[3].ld); dg_line(line);
        tb_init(&L, line, sizeof line); tb_s(&L, "ST WB "); tb_u(&L, tres[0].st); tb_s(&L, " WT "); tb_u(&L, tres[1].st);
        tb_s(&L, " UC "); tb_u(&L, tres[2].st); tb_s(&L, " WC "); tb_u(&L, tres[3].st); dg_line(line);
    } else {
        tb_init(&L, line, sizeof line); tb_s(&L, "TYPES REFUSED"); dg_line(line);
    }
    tb_init(&L, line, sizeof line); tb_s(&L, "IOAPIC "); tb_u(&L, ACPI.n_ioapic); tb_s(&L, " HPET "); tb_s(&L, ACPI.hpet_base ? "Y" : "N");
    tb_s(&L, " MCFG "); tb_u(&L, ACPI.n_mcfg); dg_line(line);
}
