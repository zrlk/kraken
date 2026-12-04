/*
 * Bare-metal kit, P3b: device-ordering tests on the GPU's GuC scratch
 * registers (SOFT_SCRATCH, BAR0 + C180h + 4 i). Opt-in: key G, after a warning
 * screen and a second G.
 *
 * Registers: only those the GuC kit (runtime/board/guc) already reads and
 * writes, with its preconditions (guc/efi.c look(), forcewake(), restore()):
 *   PCI 00:02.0 vendor, class, BAR0, command  read (ports CF8h/CFCh)
 *   GUC_STATUS C000h, GUC_WOPCM_SIZE C050h,
 *   DMA_GUC_WOPCM_OFFSET C340h                 read
 *   FORCEWAKE_GT A188h                         written: 00010001h, then 00010000h
 *   FORCEWAKE_ACK_GT 130044h                   read
 *   SOFT_SCRATCH(1), SOFT_SCRATCH(2)           written, restored, read back
 * Nothing else: no PCI config write, no GuC reset, no WOPCM, GGTT or display
 * register. The GuC kit writes SOFT_SCRATCH(0..14) with the GuC in reset
 * before its load (guc.c, Linux v6.1 uc/intel_guc.c:383-401); the GuC reads
 * them only when it boots, which this image never starts.
 *
 * Preconditions (each failing one stops the tests before any write):
 *   00:02.0 is an Intel display controller with BAR0 assigned and memory
 *   decode enabled by the firmware (the kit does not enable it);
 *   the WOPCM registers are not locked: no GuC was loaded since the last
 *   cold boot (the GuC kit's full power-off rule; a warm reboot need not
 *   clear the lock);
 *   GUC_STATUS shows no running GuC microkernel (bits 15:8 zero);
 *   the three BAR0 pages are UC or WC by MTRR (mapped strong UC by PAT);
 *   after forcewake the acknowledge is set, and SOFT_SCRATCH(1) reads back
 *   two written values.
 *
 * Tests (Kraken/Promising/DevLitmusX64.lean at f676c1f2; the GPU's register
 * file as one peripheral, every access of a thread arriving in program order):
 *   GPU-D17   D17 on SOFT_SCRATCH(1): P0 writes 1, then a WB flag; P1 sees the
 *             flag and writes 2; the final value 1 is Forbidden.
 *   GPU-MP    P0 writes SOFT_SCRATCH(1) = 1, then SOFT_SCRATCH(2) = 1; P1 reads
 *             SOFT_SCRATCH(2), then SOFT_SCRATCH(1): 1 then 0 is Forbidden
 *             (derived from the same rule: posted writes arrive in order).
 *   GPU-WR    one CPU writes SOFT_SCRATCH(1) and reads it back at once: an
 *             old value is Forbidden (D2x with the same register).
 */
#include "gpu.h"

#define R_FW_GT        0xA188u
#define R_GUC_STATUS   0xC000u
#define R_WOPCM_SIZE   0xC050u
#define R_SOFT_SCRATCH 0xC180u
#define R_WOPCM_OFFSET 0xC340u
#define R_FW_ACK_GT    0x130044u

struct dev_summary GPUSUM;
static struct {
    int ok;
    const char *why;
    u64 bar0, va_a000, va_c000, va_130000;
    u32 id, cls, cmd, status, wsize, woff, ack0;
    u32 s1_orig, s2_orig;
} G;

static inline void outl(u16 p, u32 v) { __asm__ volatile("outl %0, %1" : : "a"(v), "Nd"(p)); }
static inline u32 inl(u16 p) { u32 v; __asm__ volatile("inl %1, %0" : "=a"(v) : "Nd"(p)); return v; }
static u32 cfg_rd(u32 off) { outl(0xCF8, 0x80000000u | 2u << 11 | (off & 0xFC)); return inl(0xCFC); }

static u64 reg(u32 off)
{
    if (off >= 0x130000u && off < 0x131000u) return G.va_130000 + (off - 0x130000u);
    if (off >= 0xC000u && off < 0xD000u) return G.va_c000 + (off - 0xC000u);
    return G.va_a000 + (off - 0xA000u);
}
static u32 rd(u32 off) { return mmio_r32(reg(off)); }
static void wr(u32 off, u32 v) { mmio_w32(reg(off), v); }

const char *gpu_why(void) { return G.why; }

/* Whether the firmware's own page tables map va (the pre-write reads go
   through them, as in the GuC kit). */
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

int gpu_prepare(struct tbuf *t, const struct mtrr_state *m)
{
    memset(&G, 0, sizeof G);
    G.why = "";
    G.id = cfg_rd(0x00);
    G.cls = cfg_rd(0x08);
    tb_s(t, "gpu.pci_00_02_0: id "); tb_x(t, G.id, 8); tb_s(t, " class/rev "); tb_x(t, G.cls, 8); tb_c(t, '\n');
    if ((G.id & 0xFFFF) != 0x8086 || G.cls >> 24 != 0x03) { G.why = "00:02.0 is not an Intel display controller"; goto out; }
    u32 lo = cfg_rd(0x10), hi = (lo >> 1 & 3) == 2 ? cfg_rd(0x14) : 0;
    G.bar0 = (u64)hi << 32 | (lo & ~0xFu);
    G.cmd = cfg_rd(0x04) & 0xFFFF;
    tb_s(t, "gpu.bar0: "); tb_x(t, G.bar0, 12); tb_s(t, " command "); tb_x(t, G.cmd, 4); tb_c(t, '\n');
    if (G.bar0 == 0 || (G.bar0 & 0xFFFFF)) { G.why = "BAR0 is not assigned"; goto out; }
    if (!(G.cmd & 2)) { G.why = "memory decode is off (no firmware driver enabled the GPU; the kit does not enable it)"; goto out; }
    static const u32 pages[3] = {0xA000u, 0xC000u, 0x130000u};
    for (int k = 0; k < 3; k++) {
        int mt = mtrr_type_of(m, G.bar0 + pages[k]);
        if (mt != 0 && mt != 1) { G.why = "a BAR0 page is not UC or WC by MTRR"; goto out; }
        if (!fw_mapped(G.bar0 + pages[k])) { G.why = "a BAR0 page is not in the firmware's page tables"; goto out; }
    }
    if (!WIN.ok) { G.why = "no kit page tables"; goto out; }
    G.va_a000 = win_map_device(G.bar0 + 0xA000u);
    G.va_c000 = win_map_device(G.bar0 + 0xC000u);
    G.va_130000 = win_map_device(G.bar0 + 0x130000u);
    if (!G.va_a000 || !G.va_c000 || !G.va_130000) { G.why = "no device page left"; goto out; }
    /* Reads before any write, through the firmware's identity mapping as the
       GuC kit does (no forcewake held). */
    G.status = mmio_r32(G.bar0 + R_GUC_STATUS);
    G.wsize = mmio_r32(G.bar0 + R_WOPCM_SIZE);
    G.woff = mmio_r32(G.bar0 + R_WOPCM_OFFSET);
    G.ack0 = mmio_r32(G.bar0 + R_FW_ACK_GT);
    tb_s(t, "gpu.guc_status: "); tb_x(t, G.status, 8); tb_s(t, " wopcm_size: "); tb_x(t, G.wsize, 8);
    tb_s(t, " wopcm_offset: "); tb_x(t, G.woff, 8); tb_s(t, " forcewake_ack: "); tb_x(t, G.ack0, 8); tb_c(t, '\n');
    if ((G.wsize & 1) || (G.woff & 1)) { G.why = "WOPCM already locked (a GuC was loaded since the last cold boot): power off fully and boot the stick again"; goto out; }
    if (G.status == 0xFFFFFFFFu) { G.why = "GUC_STATUS reads all ones (GT not powered)"; goto out; }
    if (G.status >> 8 & 0xFF) { G.why = "GUC_STATUS shows a running GuC microkernel"; goto out; }
    G.ok = 1;
out:
    if (G.ok) {
        tb_s(t, "gpu.will_write: FORCEWAKE_GT (BAR0+A188h) on and off; SOFT_SCRATCH(1) and (2) (BAR0+C184h, C188h), restored\n");
    } else {
        tb_s(t, "gpu.not_used: "); tb_s(t, G.why); tb_c(t, '\n');
    }
    return G.ok;
}

/* ---- two-party barrier with a deadline (as devices.c) ---- */
static volatile u32 b_count __attribute__((aligned(64)));
static volatile u32 b_sense __attribute__((aligned(64)));
static volatile int g_hung;
static u64 b_deadline;
static int bar2(u32 *ls)
{
    u32 s = *ls ^ 1;
    *ls = s;
    if (__atomic_add_fetch(&b_count, 1, __ATOMIC_ACQ_REL) == 2) {
        __atomic_store_n(&b_count, 0, __ATOMIC_RELAXED);
        __atomic_store_n(&b_sense, s, __ATOMIC_RELEASE);
        return 1;
    }
    while (__atomic_load_n(&b_sense, __ATOMIC_ACQUIRE) != s) {
        if (g_hung || rdtsc() > b_deadline) { g_hung = 1; return 0; }
        cpu_relax();
    }
    return 1;
}
static void bar_reset(u64 hz, int scale) { b_count = 0; b_sense = 0; b_deadline = rdtsc() + hz * 20 * (u64)scale; }
static u64 xs(u64 *s) { u64 x = *s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return *s = x; }

static volatile u32 wbflag __attribute__((aligned(64)));
static volatile u64 go_tsc;
struct g_arg { int which; u64 n; u64 cnt[4]; u64 other; u32 sense[2]; u64 seed[2]; u32 r0, r1; };
static void job_g(int slot, void *a)
{
    struct g_arg *r = a;
    u64 s1 = reg(R_SOFT_SCRATCH + 4), s2 = reg(R_SOFT_SCRATCH + 8);
    u32 *ls = &r->sense[slot];
    for (u64 i = 0; i < r->n; i++) {
        if (slot == 0) {
            mmio_w32(s1, 0);
            mmio_w32(s2, 0);
            wbflag = 0;
            __asm__ volatile("mfence" ::: "memory");
            (void)mmio_r32(s2); /* the resets have arrived */
            go_tsc = rdtsc() + 2048;
        }
        if (!bar2(ls)) return;
        u64 go = go_tsc + (xs(&r->seed[slot]) & 255);
        while (rdtsc() < go) cpu_relax();
        if (r->which == 17) {
            if (slot == 0) __asm__ volatile("movl $1, (%0)\n\tmovl $1, (%1)" : : "r"(s1), "r"(&wbflag) : "memory");
            else { u32 e; __asm__ volatile("movl (%1), %0\n\tmovl $2, (%2)" : "=&r"(e) : "r"(&wbflag), "r"(s1) : "memory"); r->r1 = e; }
        } else {
            if (slot == 0) __asm__ volatile("movl $1, (%0)\n\tmovl $1, (%1)" : : "r"(s1), "r"(s2) : "memory");
            else { u32 e, d; __asm__ volatile("movl (%2), %0\n\tmovl (%3), %1" : "=&r"(e), "=&r"(d) : "r"(s2), "r"(s1) : "memory"); r->r0 = e; r->r1 = d; }
        }
        if (!bar2(ls)) return;
        if (slot == 0) {
            if (r->which == 17) {
                u32 v = mmio_r32(s1);
                if (r->r1 <= 1 && v >= 1 && v <= 2) r->cnt[r->r1 * 2 + (v - 1)]++; else r->other++;
            } else {
                if (r->r0 <= 1 && r->r1 <= 1) r->cnt[r->r0 * 2 + r->r1]++; else r->other++;
            }
        }
    }
}

static void gsum(struct tbuf *log, const char *test, const char *kraken, const char *cls, u64 seen, u64 iters)
{
    tb_s(log, "DEVSUM "); tb_s(log, test); tb_s(log, " kraken="); tb_s(log, kraken); tb_s(log, " class="); tb_s(log, cls);
    tb_s(log, " seen="); tb_u(log, seen); tb_s(log, " iterations="); tb_u(log, iters); tb_c(log, '\n');
    if (!memcmp(cls, "finding", 7) && seen) {
        if (GPUSUM.findings < 4) {
            u64 k = 0;
            for (; test[k] && k < 40; k++) GPUSUM.line[GPUSUM.findings][k] = test[k];
            GPUSUM.line[GPUSUM.findings][k] = 0;
        }
        GPUSUM.findings++;
    }
}
static void gskip(struct tbuf *log, const char *test, const char *why)
{
    tb_s(log, "DEVSKIP "); tb_s(log, test); tb_s(log, ": "); tb_s(log, why); tb_c(log, '\n');
}

static int forcewake(int on)
{
    u32 n;
    wr(R_FW_GT, on ? 0x00010001u : 0x00010000u);
    for (n = 0; n < 4000000u && (rd(R_FW_ACK_GT) & 1) != (u32)on; n++) { }
    return (rd(R_FW_ACK_GT) & 1) == (u32)on;
}

void gpu_run(struct tbuf *log, u64 hz, int scale)
{
    memset(&GPUSUM, 0, sizeof GPUSUM);
    g_hung = 0;
    tb_s(log, "# Kraken bare-metal kit: GPU register tests (P3b). Kraken: Kraken/Promising/DevLitmusX64.lean at f676c1f2.\n");
    tb_s(log, "# Conditions: SOFT_SCRATCH(1), (2) mapped strong UC (PAT entry 3), GuC in reset, forcewake held, each test\n");
    tb_s(log, "# thread on its own CPU, firmware quiet. class=finding: a seen>0 contradicts Kraken's arrival-order rule.\n");
    if (!G.ok) { gskip(log, "GPU", G.why); tb_s(log, "gpu.writes: none\n"); return; }
    GPUSUM.ran = 1;
    int fw_ok = forcewake(1);
    tb_s(log, "gpu.forcewake_on: ack "); tb_x(log, rd(R_FW_ACK_GT), 8); tb_s(log, fw_ok ? " ok\n" : " NOT SET\n");
    G.s1_orig = rd(R_SOFT_SCRATCH + 4);
    G.s2_orig = rd(R_SOFT_SCRATCH + 8);
    tb_s(log, "gpu.soft_scratch_orig: 1 "); tb_x(log, G.s1_orig, 8); tb_s(log, " 2 "); tb_x(log, G.s2_orig, 8);
    tb_s(log, " guc_status "); tb_x(log, rd(R_GUC_STATUS), 8); tb_c(log, '\n');
    int ok = fw_ok;
    if (ok) {
        wr(R_SOFT_SCRATCH + 4, 0x5A5A0001u); __asm__ volatile("mfence" ::: "memory");
        ok = rd(R_SOFT_SCRATCH + 4) == 0x5A5A0001u;
        wr(R_SOFT_SCRATCH + 4, 2); __asm__ volatile("mfence" ::: "memory");
        ok = ok && rd(R_SOFT_SCRATCH + 4) == 2;
        tb_s(log, ok ? "gpu.soft_scratch_readback: ok\n" : "gpu.soft_scratch_readback: FAILED\n");
    }
    if (!ok) gskip(log, "GPU", fw_ok ? "SOFT_SCRATCH(1) does not read back what was written" : "the forcewake acknowledge did not come");
    else {
        /* GPU-WR: on the BSP only. */
        u64 s1 = reg(R_SOFT_SCRATCH + 4), n = 50000ULL * (u64)scale, bad = 0;
        for (u64 i = 0; i < n; i++) {
            u32 v = (u32)i * 2654435761u, b;
            __asm__ volatile("movl %1, (%2)\n\tmovl (%2), %0" : "=&r"(b) : "r"(v), "r"(s1) : "memory");
            if (b != v) bad++;
        }
        tb_s(log, "GPU-WR: iterations "); tb_u(log, n); tb_s(log, " old value read "); tb_u(log, bad); tb_c(log, '\n');
        gsum(log, "GPU-WR", "Forbidden(D2x, same register)", "finding", bad, n);
        if (mp_nslots < 2) gskip(log, "GPU-D17/GPU-MP", "needs 2 CPUs");
        for (int w = 0; w < 2 && mp_nslots >= 2 && !g_hung; w++) {
            static struct g_arg r;
            memset(&r, 0, sizeof r);
            r.which = w == 0 ? 17 : 1;
            r.n = 20000ULL * (u64)scale;
            r.seed[0] = 0x9E3779B97F4A7C15ULL; r.seed[1] = 0xD1B54A32D192ED03ULL;
            bar_reset(hz, scale);
            if (!mp_run_until(job_g, &r, 3, rdtsc() + hz * 30 * (u64)scale)) { g_hung = 1; break; }
            static const char *const st17[4] = {"eax=0 s1=1", "eax=0 s1=2", "eax=1 s1=1 (FORBIDDEN)", "eax=1 s1=2"};
            static const char *const stmp[4] = {"s2=0 s1=0", "s2=0 s1=1", "s2=1 s1=0 (FORBIDDEN)", "s2=1 s1=1"};
            tb_s(log, w == 0 ? "GPU-D17: " : "GPU-MP: "); tb_s(log, "iterations "); tb_u(log, r.n);
            for (int k = 0; k < 4; k++) { tb_s(log, " | "); tb_s(log, w == 0 ? st17[k] : stmp[k]); tb_s(log, ": "); tb_u(log, r.cnt[k]); }
            tb_s(log, " | other "); tb_u(log, r.other); tb_c(log, '\n');
            if (w == 0) gsum(log, "GPU-D17", "Forbidden(D17)", "finding", r.cnt[2], r.n);
            else gsum(log, "GPU-MP", "Forbidden(derived: per-thread arrival order, MP on one peripheral)", "finding", r.cnt[2], r.n);
        }
    }
    wr(R_SOFT_SCRATCH + 4, G.s1_orig);
    wr(R_SOFT_SCRATCH + 8, G.s2_orig);
    __asm__ volatile("mfence" ::: "memory");
    u32 b1 = rd(R_SOFT_SCRATCH + 4), b2 = rd(R_SOFT_SCRATCH + 8);
    tb_s(log, "gpu.soft_scratch_restored: 1 "); tb_x(log, b1, 8); tb_s(log, " 2 "); tb_x(log, b2, 8);
    tb_s(log, b1 == G.s1_orig && b2 == G.s2_orig ? " ok\n" : " DIFFERS\n");
    int off_ok = forcewake(0);
    tb_s(log, "gpu.forcewake_off: ack "); tb_x(log, rd(R_FW_ACK_GT), 8); tb_s(log, off_ok ? " ok\n" : " still set\n");
    if (g_hung) tb_s(log, "DEVHUNG: a GPU test did not finish\n");
}
