/*
 * Bare-metal kit, P3a: device-ordering tests on UC device registers.
 *
 * Kraken's rule (Promising/Thread.lean, Views.pcoh): every access of a thread
 * to one peripheral arrives there in program order. Its x86-64 device litmus
 * tests (Kraken/Promising/DevLitmusX64.lean at f676c1f2) give the shapes:
 *   D2x  UC write, then UC read of another register of the same peripheral:
 *        the read arriving first is Forbidden.        -> IOAPIC index window
 *   D17  P0: UC write 1, WB store; P1: sees it, UC write 2: 2 arriving
 *        before 1 is Forbidden.                       -> PCI Interrupt Line
 *   D16  P0: UC store, WB load; P1: WB store, mfence, UC load: the WB load
 *        passing the UC store is Allowed (weaker than the SDM's UC "Strong
 *        Ordering", 14.3).                            -> PCI Interrupt Line
 * plus two derived from the same rule with the HPET main counter, which is
 * monotonic (N-series datasheet vol. 1, 24.1.1): a thread's later read never
 * returns a smaller value; and a read ordered after another thread's read
 * (through a WB flag) never returns a smaller value. And the LFENCE wait
 * (Intel SDM Vol. 2A LFENCE, p. 3-552), as timing only.
 *
 * The addresses come from ACPI at run time (MADT I/O APIC, HPET table, MCFG)
 * and are the only device addresses touched; they are mapped strong UC (PAT
 * entry 3). Written registers: IOREGSEL (index selects only the read-only ID
 * and version registers) and one function's Interrupt Line byte (config 3Ch,
 * "The Function itself does not use this value", PCIe 6.0 7.5.1.1.12). Both
 * are restored and read back at the end. The HPET is only read (under a
 * hypervisor, for the QEMU smoke test, its counter is started and stopped).
 */
#include "devices.h"

struct dev_summary DEVSUM;
static struct {
    int ioapic_ok, il_ok, hpet_ok;
    const char *ioapic_why, *il_why, *hpet_why;
    u64 ioapic_pa, ioapic_va, ecam_pa, ecam_va, hpet_pa, hpet_va;
    u32 v0, v1, regsel_orig;
    u8 bus, dev, fn, il_orig, pin;
    u16 vid, did;
    u64 hpet_cap, hpet_cfg;
} D;

static int fw_mapped(u64 va)
{
    u64 *t = (u64 *)(rdcr3() & 0x000FFFFFFFFFF000ULL);
    for (int lvl = 3; lvl >= 0; lvl--) {
        u64 x = t[(va >> (12 + 9 * lvl)) & 511];
        if (!(x & 1)) return 0;
        if (lvl == 0 || (lvl <= 2 && (x & 0x80))) return 1;
        t = (u64 *)(x & 0x000FFFFFFFFFF000ULL);
    }
    return 0;
}

void dev_prepare(struct tbuf *t, const struct mtrr_state *m)
{
    memset(&D, 0, sizeof D);
    D.ioapic_why = D.il_why = D.hpet_why = "not prepared";
    if (!WIN.ok) { D.ioapic_why = D.il_why = D.hpet_why = "no kit page tables"; goto out; }
    /* IOAPIC */
    if (ACPI.n_ioapic == 0) D.ioapic_why = "no I/O APIC in the MADT";
    else if (ACPI.ioapic[0].addr & 0xFFF) D.ioapic_why = "I/O APIC address not page aligned";
    else if (mtrr_type_of(m, ACPI.ioapic[0].addr) != 0) D.ioapic_why = "I/O APIC page is not UC by MTRR";
    else {
        D.ioapic_pa = ACPI.ioapic[0].addr;
        D.ioapic_va = win_map_device(D.ioapic_pa);
        D.ioapic_ok = D.ioapic_va != 0;
        D.ioapic_why = D.ioapic_ok ? "" : "no device page left";
    }
    /* HPET */
    if (!ACPI.hpet_base) D.hpet_why = "no HPET table";
    else if (ACPI.hpet_base & 0xFFF) D.hpet_why = "HPET base not page aligned";
    else if (mtrr_type_of(m, ACPI.hpet_base) != 0) D.hpet_why = "HPET page is not UC by MTRR";
    else {
        D.hpet_pa = ACPI.hpet_base;
        D.hpet_va = win_map_device(D.hpet_pa);
        D.hpet_ok = D.hpet_va != 0;
        D.hpet_why = D.hpet_ok ? "" : "no device page left";
    }
    /* One PCI function with an interrupt pin, on the first MCFG segment's first
       bus: found by reading (only) vendor, header type and Interrupt Pin through
       the firmware's identity mapping. */
    D.il_why = "no MCFG table";
    if (ACPI.n_mcfg) {
        u64 base = ACPI.mcfg_ent[0].base;
        u8 bus = ACPI.mcfg_ent[0].bus0;
        D.il_why = "no function with an interrupt pin on the first bus";
        for (u32 dv = 0; dv < 32 && !D.il_ok; dv++)
            for (u32 fn = 0; fn < 8 && !D.il_ok; fn++) {
                u64 pa = base + ((u64)bus << 20) + ((u64)dv << 15) + ((u64)fn << 12);
                if (mtrr_type_of(m, pa) != 0 || !fw_mapped(pa)) { D.il_why = "ECAM is not UC by MTRR or not mapped"; dv = 32; break; }
                u32 id = mmio_r32(pa);
                if ((id & 0xFFFF) == 0xFFFF) { if (fn == 0) break; continue; }
                u8 hdr = mmio_r8(pa + 0x0E), pin = mmio_r8(pa + 0x3D);
                if ((hdr & 0x7F) == 0 && pin >= 1 && pin <= 4) {
                    D.ecam_pa = pa;
                    D.ecam_va = win_map_device(pa);
                    D.bus = bus; D.dev = (u8)dv; D.fn = (u8)fn; D.vid = (u16)id; D.did = (u16)(id >> 16); D.pin = pin;
                    D.il_ok = D.ecam_va != 0;
                    D.il_why = D.il_ok ? "" : "no device page left";
                }
                if (fn == 0 && !(hdr & 0x80)) break; /* not multi-function */
            }
    }
out:
    tb_s(t, "dev.ioapic: "); if (D.ioapic_ok) { tb_x(t, D.ioapic_pa, 8); tb_s(t, " (IOREGSEL +0 written: index 0 and 1 only; IOWIN +10h read)\n"); } else { tb_s(t, "not used: "); tb_s(t, D.ioapic_why); tb_c(t, '\n'); }
    tb_s(t, "dev.hpet: "); if (D.hpet_ok) { tb_x(t, D.hpet_pa, 8); tb_s(t, " (read only: capabilities, configuration, main counter)\n"); } else { tb_s(t, "not used: "); tb_s(t, D.hpet_why); tb_c(t, '\n'); }
    tb_s(t, "dev.pci: ");
    if (D.il_ok) {
        tb_h(t, D.bus, 2); tb_c(t, ':'); tb_h(t, D.dev, 2); tb_c(t, '.'); tb_h(t, D.fn, 1); tb_s(t, " ");
        tb_h(t, D.vid, 4); tb_c(t, ':'); tb_h(t, D.did, 4); tb_s(t, " ECAM "); tb_x(t, D.ecam_pa, 12);
        tb_s(t, " (Interrupt Line byte 3Ch written, restored)\n");
    } else { tb_s(t, "not used: "); tb_s(t, D.il_why); tb_c(t, '\n'); }
}

/* ---- two-party barrier with a deadline ---- */
static volatile u32 b_count __attribute__((aligned(64)));
static volatile u32 b_sense __attribute__((aligned(64)));
static volatile int dev_hung;
static u64 b_deadline;
static int bar2(u32 n, u32 *ls)
{
    u32 s = *ls ^ 1;
    *ls = s;
    if (__atomic_add_fetch(&b_count, 1, __ATOMIC_ACQ_REL) == n) {
        __atomic_store_n(&b_count, 0, __ATOMIC_RELAXED);
        __atomic_store_n(&b_sense, s, __ATOMIC_RELEASE);
        return 1;
    }
    while (__atomic_load_n(&b_sense, __ATOMIC_ACQUIRE) != s) {
        if (dev_hung || rdtsc() > b_deadline) { dev_hung = 1; return 0; }
        cpu_relax();
    }
    return 1;
}
static void bar_reset(u64 hz) { b_count = 0; b_sense = 0; b_deadline = rdtsc() + hz * 20; }
static u64 xs(u64 *s) { u64 x = *s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return *s = x; }

/* ---- D2x on the IOAPIC index window (one CPU at a time) ---- */
struct d2x_arg { u64 n, bad1, bad0, bad_fenced; };
static void job_d2x(int slot, void *a)
{
    (void)slot;
    struct d2x_arg *r = a;
    u64 sel = D.ioapic_va, win = D.ioapic_va + 0x10;
    for (u64 i = 0; i < r->n; i++) {
        u32 v;
        __asm__ volatile("movl $1, (%1)\n\tmovl (%2), %0" : "=&r"(v) : "r"(sel), "r"(win) : "memory");
        if (v != D.v1) r->bad1++;
        __asm__ volatile("movl $0, (%1)\n\tmovl (%2), %0" : "=&r"(v) : "r"(sel), "r"(win) : "memory");
        if (v != D.v0) r->bad0++;
    }
    for (u64 i = 0; i < r->n / 8; i++) { /* control: MFENCE between the write and the read */
        u32 v;
        __asm__ volatile("movl $1, (%1)\n\tmfence\n\tmovl (%2), %0" : "=&r"(v) : "r"(sel), "r"(win) : "memory");
        if (v != D.v1) r->bad_fenced++;
    }
}

/* ---- D17 and D16 on the Interrupt Line byte (slots 0 and 1) ---- */
static volatile u32 wbflag __attribute__((aligned(64)));
static volatile u64 go_tsc;
static volatile u32 d1x_last;
struct d1x_arg { int which; u64 n; u64 cnt[4]; u64 other; u32 sense[2]; u64 seed[2]; u32 res; };
static void job_d1x(int slot, void *a)
{
    struct d1x_arg *r = a;
    u64 il = D.ecam_va + 0x3C;
    u32 *ls = &r->sense[slot];
    for (u64 i = 0; i < r->n; i++) {
        if (slot == 0) {
            mmio_w8(il, 0);
            wbflag = 0;
            __asm__ volatile("mfence" ::: "memory");
            go_tsc = rdtsc() + 2048;
        }
        if (!bar2(2, ls)) return;
        u64 go = go_tsc + (xs(&r->seed[slot]) & 255);
        while (rdtsc() < go) cpu_relax();
        if (r->which == 17) {
            if (slot == 0) __asm__ volatile("movb $1, (%0)\n\tmovl $1, (%1)" : : "r"(il), "r"(&wbflag) : "memory");
            else { u32 e; __asm__ volatile("movl (%1), %0\n\tmovb $2, (%2)" : "=&r"(e) : "r"(&wbflag), "r"(il) : "memory"); r->res = e; }
        } else {
            if (slot == 0) { u32 e; __asm__ volatile("movb $1, (%1)\n\tmovl (%2), %0" : "=&r"(e) : "r"(il), "r"(&wbflag) : "memory"); r->res = e; }
            else { u32 d; __asm__ volatile("movl $1, (%1)\n\tmfence\n\tmovzbl (%2), %0" : "=&r"(d) : "r"(&wbflag), "r"(il) : "memory"); d1x_last = d; }
        }
        if (!bar2(2, ls)) return;
        if (slot == 0) {
            if (r->which == 17) {
                u8 v = mmio_r8(il);
                if (r->res <= 1 && v >= 1 && v <= 2) r->cnt[r->res * 2 + (v - 1)]++; else r->other++;
            } else {
                u32 e = r->res, d = d1x_last;
                if (e <= 1 && d <= 1) r->cnt[e * 2 + d]++; else r->other++;
            }
        }
    }
}

/* ---- HPET ---- */
struct mono_arg { u64 n; u64 dec[BM_MAXCPU], eq[BM_MAXCPU]; };
static void job_mono(int slot, void *a)
{
    struct mono_arg *r = a;
    u64 c = D.hpet_va + 0xF0, prev = mmio_r64(c);
    for (u64 i = 0; i < r->n; i++) {
        u64 v = mmio_r64(c);
        if (v < prev) r->dec[slot]++;
        else if (v == prev) r->eq[slot]++;
        prev = v;
    }
}
static volatile u64 x_a __attribute__((aligned(64)));
static volatile u32 x_ready __attribute__((aligned(64)));
struct cross_arg { u64 n, bad, eq, timeout; u32 sense[2]; };
static void job_cross(int slot, void *a)
{
    struct cross_arg *r = a;
    u64 c = D.hpet_va + 0xF0;
    u32 *ls = &r->sense[slot];
    for (u64 i = 0; i < r->n; i++) {
        if (slot == 0) x_ready = 0;
        if (!bar2(2, ls)) return;
        if (slot == 0) {
            x_a = mmio_r64(c);                                   /* UC read, then */
            __atomic_store_n(&x_ready, 1, __ATOMIC_RELEASE);     /* a WB store (TSO: not before the read) */
        } else {
            u64 lim = rdtsc() + 100000000ULL;
            while (!__atomic_load_n(&x_ready, __ATOMIC_ACQUIRE)) if (rdtsc() > lim) { r->timeout++; break; }
            u64 b = mmio_r64(c);                                 /* a UC read after seeing it */
            if (b < x_a) r->bad++;
            else if (b == x_a) r->eq++;
        }
        if (!bar2(2, ls)) return;
    }
}
#define NLF 4096
static u64 lf[3][NLF];
static void sort_u64(u64 *v, int n)
{
    for (int i = 1; i < n; i++) { u64 x = v[i]; int j = i - 1; while (j >= 0 && v[j] > x) { v[j + 1] = v[j]; j--; } v[j + 1] = x; }
}
static volatile u64 wb_word;
static void measure_lfence(void)
{
    u64 c = D.hpet_va + 0xF0;
    for (int i = 0; i < NLF; i++) {
        u64 t1, t2, v;
        __asm__ volatile("lfence\n\trdtsc\n\tshlq $32, %%rdx\n\torq %%rdx, %%rax\n\tmovq %%rax, %1\n\t"
                         "movq (%3), %2\n\tlfence\n\trdtsc\n\tshlq $32, %%rdx\n\torq %%rdx, %%rax\n\tmovq %%rax, %0"
                         : "=r"(t2), "=&r"(t1), "=&r"(v) : "r"(c) : "rax", "rdx", "memory");
        lf[0][i] = t2 - t1;
        __asm__ volatile("lfence\n\trdtsc\n\tshlq $32, %%rdx\n\torq %%rdx, %%rax\n\tmovq %%rax, %1\n\t"
                         "movq (%3), %2\n\trdtsc\n\tshlq $32, %%rdx\n\torq %%rdx, %%rax\n\tmovq %%rax, %0"
                         : "=r"(t2), "=&r"(t1), "=&r"(v) : "r"(c) : "rax", "rdx", "memory");
        lf[1][i] = t2 - t1;
        __asm__ volatile("lfence\n\trdtsc\n\tshlq $32, %%rdx\n\torq %%rdx, %%rax\n\tmovq %%rax, %1\n\t"
                         "movq (%3), %2\n\tlfence\n\trdtsc\n\tshlq $32, %%rdx\n\torq %%rdx, %%rax\n\tmovq %%rax, %0"
                         : "=r"(t2), "=&r"(t1), "=&r"(v) : "r"(&wb_word) : "rax", "rdx", "memory");
        lf[2][i] = t2 - t1;
    }
    for (int k = 0; k < 3; k++) sort_u64(lf[k], NLF);
}

/* ---- the run ---- */
static void devsum(struct tbuf *log, const char *test, const char *kraken, const char *cls, u64 seen, u64 iters)
{
    tb_s(log, "DEVSUM "); tb_s(log, test); tb_s(log, " kraken="); tb_s(log, kraken); tb_s(log, " class="); tb_s(log, cls);
    tb_s(log, " seen="); tb_u(log, seen); tb_s(log, " iterations="); tb_u(log, iters); tb_c(log, '\n');
    if (!memcmp(cls, "finding", 7) && seen) {
        if (DEVSUM.findings < 4) {
            u64 k = 0;
            for (; test[k] && k < 40; k++) DEVSUM.line[DEVSUM.findings][k] = test[k];
            DEVSUM.line[DEVSUM.findings][k] = 0;
        }
        DEVSUM.findings++;
    }
}
static void skip(struct tbuf *log, const char *test, const char *why)
{
    tb_s(log, "DEVSKIP "); tb_s(log, test); tb_s(log, ": "); tb_s(log, why); tb_c(log, '\n');
}

void dev_run(struct tbuf *log, u64 hz, int scale)
{
    memset(&DEVSUM, 0, sizeof DEVSUM);
    DEVSUM.ran = 1;
    dev_hung = 0;
    tb_s(log, "# Kraken bare-metal kit: device tests (P3a). Kraken: Kraken/Promising/DevLitmusX64.lean at f676c1f2.\n");
    tb_s(log, "# Conditions: strong UC mappings (PAT entry 3), one peripheral per test, each test thread on its own CPU,\n");
    tb_s(log, "# firmware quiet (BSP at TPL_HIGH, APs in the kit's loop). class=finding: a seen>0 contradicts Kraken's rule.\n");
    /* IOAPIC: D2x */
    if (D.ioapic_ok) {
        u64 sel = D.ioapic_va, win = D.ioapic_va + 0x10;
        D.regsel_orig = mmio_r32(sel);
        u32 a[4];
        for (int k = 0; k < 4; k++) { mmio_w32(sel, (u32)(k & 1)); __asm__ volatile("mfence" ::: "memory"); a[k] = mmio_r32(win); }
        D.v0 = a[0]; D.v1 = a[1];
        tb_s(log, "ioapic.regsel_orig: "); tb_x(log, D.regsel_orig, 8); tb_s(log, " id: "); tb_x(log, D.v0, 8); tb_s(log, " version: "); tb_x(log, D.v1, 8); tb_c(log, '\n');
        if (a[0] != a[2] || a[1] != a[3]) skip(log, "D2x-ioapic", "the ID and version reads are not stable");
        else if (D.v1 == 0xFFFFFFFFu || D.v1 == 0 || ((D.v1 >> 16) & 0xFF) == 0) skip(log, "D2x-ioapic", "unexpected version register");
        else if (D.v0 == D.v1) skip(log, "D2x-ioapic", "ID and version read the same, a reordering would not show");
        else {
            for (u32 k = 0; k < mp_nslots && !dev_hung; k++) {
                static struct d2x_arg r;
                memset(&r, 0, sizeof r);
                r.n = 50000ULL * (u64)scale;
                if (!mp_run_until(job_d2x, &r, 1ULL << k, rdtsc() + hz * 60)) { dev_hung = 1; break; }
                char name[32] = "D2x-ioapic-cpu";
                name[14] = (char)('0' + k % 10); name[15] = 0;
                tb_s(log, name); tb_s(log, ": iterations "); tb_u(log, r.n); tb_s(log, " read-after-select1 wrong "); tb_u(log, r.bad1);
                tb_s(log, " read-after-select0 wrong "); tb_u(log, r.bad0); tb_s(log, " fenced wrong "); tb_u(log, r.bad_fenced); tb_c(log, '\n');
                devsum(log, name, "Forbidden(D2x)", "finding", r.bad1 + r.bad0, 2 * r.n);
            }
        }
        mmio_w32(sel, D.regsel_orig);
        __asm__ volatile("mfence" ::: "memory");
        u32 back = mmio_r32(sel);
        tb_s(log, "ioapic.regsel_restored: "); tb_x(log, back, 8); tb_s(log, back == D.regsel_orig ? " ok\n" : " DIFFERS\n");
    } else skip(log, "D2x-ioapic", D.ioapic_why);
    /* PCI Interrupt Line: read-back check, then D17 and D16 */
    if (D.il_ok && mp_nslots >= 2 && !dev_hung) {
        u64 il = D.ecam_va + 0x3C;
        D.il_orig = mmio_r8(il);
        u32 id = mmio_r32(D.ecam_va);
        int ok = (id & 0xFFFF) == D.vid;
        mmio_w8(il, (u8)(D.il_orig ^ 0x5A)); __asm__ volatile("mfence" ::: "memory");
        ok = ok && mmio_r8(il) == (u8)(D.il_orig ^ 0x5A);
        mmio_w8(il, 2); __asm__ volatile("mfence" ::: "memory");
        ok = ok && mmio_r8(il) == 2;
        mmio_w8(il, D.il_orig); __asm__ volatile("mfence" ::: "memory");
        tb_s(log, "pci.interrupt_line_orig: "); tb_x(log, D.il_orig, 2); tb_s(log, ok ? " read-back ok\n" : " read-back FAILED\n");
        if (!ok) skip(log, "D17/D16-pci", "the Interrupt Line byte does not read back what was written");
        else {
            static struct d1x_arg r;
            static const char *const st17[4] = {"eax=0 il=1", "eax=0 il=2", "eax=1 il=1 (FORBIDDEN)", "eax=1 il=2"};
            static const char *const st16[4] = {"eax=0 dl=0 (WB load passed UC store)", "eax=0 dl=1", "eax=1 dl=0", "eax=1 dl=1"};
            for (int w = 0; w < 2 && !dev_hung; w++) {
                memset(&r, 0, sizeof r);
                r.which = w == 0 ? 17 : 16;
                r.n = 20000ULL * (u64)scale;
                r.seed[0] = rdtsc() | 1; r.seed[1] = r.seed[0] * 3 + 7;
                bar_reset(hz * (u64)scale);
                if (!mp_run_until(job_d1x, &r, 3, rdtsc() + hz * 30 * (u64)scale)) { dev_hung = 1; break; }
                tb_s(log, w == 0 ? "D17-pci: " : "D16-pci: "); tb_s(log, "iterations "); tb_u(log, r.n);
                for (int k = 0; k < 4; k++) { tb_s(log, " | "); tb_s(log, w == 0 ? st17[k] : st16[k]); tb_s(log, ": "); tb_u(log, r.cnt[k]); }
                tb_s(log, " | other "); tb_u(log, r.other); tb_c(log, '\n');
                if (w == 0) devsum(log, "D17-pci", "Forbidden(D17)", "finding", r.cnt[2], r.n);
                else devsum(log, "D16-pci", "Allowed(D16)", "information", r.cnt[0], r.n);
            }
        }
        mmio_w8(il, D.il_orig);
        __asm__ volatile("mfence" ::: "memory");
        u8 back = mmio_r8(il);
        tb_s(log, "pci.interrupt_line_restored: "); tb_x(log, back, 2); tb_s(log, back == D.il_orig ? " ok\n" : " DIFFERS\n");
    } else skip(log, "D17/D16-pci", !D.il_ok ? D.il_why : mp_nslots < 2 ? "needs 2 CPUs" : "an earlier test hung");
    /* HPET */
    if (D.hpet_ok && !dev_hung) {
        D.hpet_cap = mmio_r64(D.hpet_va);
        D.hpet_cfg = mmio_r64(D.hpet_va + 0x10);
        /* Under a hypervisor only (the QEMU smoke test: OVMF leaves the HPET
           off), start the counter, and stop it again at the end. On hardware
           the HPET is never written. */
        int started = 0;
        u32 c1r[4];
        bm_cpuid(1, 0, c1r);
        if (!(D.hpet_cfg & 1) && (c1r[2] >> 31 & 1)) {
            *(volatile u64 *)(D.hpet_va + 0x10) = D.hpet_cfg | 1;
            started = 1;
            tb_s(log, "hpet.started_under_hypervisor: 1\n");
            D.hpet_cfg = mmio_r64(D.hpet_va + 0x10);
        }
        u64 c1 = mmio_r64(D.hpet_va + 0xF0);
        u64 t = rdtsc(); while (rdtsc() - t < hz / 10000) cpu_relax();
        u64 c2 = mmio_r64(D.hpet_va + 0xF0);
        u32 period = (u32)(D.hpet_cap >> 32);
        tb_s(log, "hpet.cap: "); tb_x(log, D.hpet_cap, 16); tb_s(log, " cfg: "); tb_x(log, D.hpet_cfg, 16);
        tb_s(log, " counter: "); tb_u(log, c1); tb_s(log, " -> "); tb_u(log, c2); tb_c(log, '\n');
        if (period == 0 || period > 100000000u) skip(log, "HPET", "unexpected counter period");
        else if (!(D.hpet_cfg & 1) || c2 <= c1) skip(log, "HPET", "the counter is not running (the firmware left the HPET disabled)");
        else {
            static struct mono_arg m;
            memset(&m, 0, sizeof m);
            m.n = 200000ULL * (u64)scale;
            u64 allm = mp_nslots >= 64 ? ~0ULL : (1ULL << mp_nslots) - 1;
            if (!mp_run_until(job_mono, &m, allm, rdtsc() + hz * 60 * (u64)scale)) dev_hung = 1;
            u64 dec = 0, eq = 0;
            for (u32 k = 0; k < mp_nslots; k++) {
                tb_s(log, "HPET-mono cpu"); tb_u(log, k); tb_s(log, ": reads "); tb_u(log, m.n); tb_s(log, " decreasing "); tb_u(log, m.dec[k]);
                tb_s(log, " equal "); tb_u(log, m.eq[k]); tb_c(log, '\n');
                dec += m.dec[k]; eq += m.eq[k];
            }
            devsum(log, "HPET-mono", "Forbidden(derived: per-thread arrival order, monotonic counter)", "finding", dec, m.n * mp_nslots);
            devsum(log, "HPET-mono-equal", "none(timing)", "information", eq, m.n * mp_nslots);
            if (mp_nslots >= 2 && !dev_hung) {
                static struct cross_arg x;
                memset(&x, 0, sizeof x);
                x.n = 20000ULL * (u64)scale;
                bar_reset(hz * (u64)scale);
                if (!mp_run_until(job_cross, &x, 3, rdtsc() + hz * 30 * (u64)scale)) dev_hung = 1;
                tb_s(log, "HPET-cross: iterations "); tb_u(log, x.n); tb_s(log, " later read smaller "); tb_u(log, x.bad);
                tb_s(log, " equal "); tb_u(log, x.eq); tb_s(log, " flag timeouts "); tb_u(log, x.timeout); tb_c(log, '\n');
                devsum(log, "HPET-cross", "Forbidden(derived: UC read ->WB store ->WB load ->UC read)", "finding", x.bad, x.n);
            }
            measure_lfence();
            static const char *const nm[3] = {"HPET read + LFENCE", "HPET read, no LFENCE", "WB read + LFENCE"};
            for (int k = 0; k < 3; k++) {
                tb_s(log, "LFENCE-wait "); tb_s(log, nm[k]); tb_s(log, ": rdtsc delta min "); tb_u(log, lf[k][0]);
                tb_s(log, " median "); tb_u(log, lf[k][NLF / 2]); tb_s(log, " p99 "); tb_u(log, lf[k][NLF * 99 / 100]); tb_c(log, '\n');
            }
            devsum(log, "LFENCE-wait", "not modelled (lfence = fence .ld)", "information", 0, NLF);
        }
        if (started) {
            *(volatile u64 *)(D.hpet_va + 0x10) = D.hpet_cfg & ~1ULL;
            tb_s(log, "hpet.stopped_again: "); tb_x(log, mmio_r64(D.hpet_va + 0x10), 16); tb_c(log, '\n');
        }
    } else skip(log, "HPET", !D.hpet_ok ? D.hpet_why : "an earlier test hung");
    if (dev_hung) tb_s(log, "DEVHUNG: a device test did not finish; later tests were not run\n");
}
