/*
 * Bare-metal kit: the litmus harness.
 *
 * As litmus7 and litmus-extra's Linux harness do it: S iterations per run,
 * each on fresh locations (the test's block, inside the 512 KiB of the chosen
 * memory type), test thread k on MP slot k (slot 0 = the BSP). Every
 * iteration: a sense-reversing barrier, then a common TSC deadline set by
 * thread 0, plus 0-255 ticks of per-thread random delay. After a run, thread
 * 0 reads every iteration's final state and counts it, and checks it against
 * Kraken's allowed states embedded in the test.
 *
 * Watchdog: every barrier and the BSP's wait give up after hang_ticks; the
 * run is then marked hung, and no further test is started (an AP that does
 * not come back cannot be reused).
 */
#include "xrun.h"

#define S_MAX 1000
#define DELAY 2048
#define TYPE_BYTES (128 * 4096)

static unsigned char *io_mem[4];   /* per thread: S_MAX * 256 bytes */
static u64 *go_mem;
static volatile u32 bar_count __attribute__((aligned(64)));
static volatile u32 bar_sense __attribute__((aligned(64)));
static volatile u64 bar_deadline;
volatile int bm_hung;

int bm_harness_init(void)
{
    for (int t = 0; t < 4; t++) {
        io_mem[t] = (unsigned char *)bm_alloc_pages(S_MAX * 256 / 4096 + 1);
        if (!io_mem[t]) return 0;
    }
    go_mem = (u64 *)bm_alloc_pages(S_MAX * 8 / 4096 + 1);
    return go_mem != 0;
}

/* Returns 0 if the barrier timed out (then bm_hung is set). */
static int barrier(u32 n, u32 *ls)
{
    u32 s = *ls ^ 1;
    *ls = s;
    if (__atomic_add_fetch(&bar_count, 1, __ATOMIC_ACQ_REL) == n) {
        __atomic_store_n(&bar_count, 0, __ATOMIC_RELAXED);
        __atomic_store_n(&bar_sense, s, __ATOMIC_RELEASE);
        return 1;
    }
    while (__atomic_load_n(&bar_sense, __ATOMIC_ACQUIRE) != s) {
        if (bm_hung || rdtsc() > bar_deadline) { bm_hung = 1; return 0; }
        cpu_relax();
    }
    return 1;
}

static u64 xs(u64 *s)
{
    u64 x = *s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return *s = x;
}

struct job {
    const struct bm_xtest *t;
    unsigned char *base;
    int S;
    u32 sense[4];
    u64 seed[4];
};

static void job_litmus(int slot, void *arg)
{
    struct job *j = arg;
    const struct bm_xtest *t = j->t;
    u32 n = (u32)t->nthreads;
    u32 *ls = &j->sense[slot];
    u64 *seed = &j->seed[slot];
    unsigned char *io = io_mem[slot];
    if (!barrier(n, ls)) return;
    for (int i = 0; i < j->S; i++) {
        if (slot == 0) go_mem[i] = rdtsc() + DELAY;
        if (!barrier(n, ls)) return;
        u64 go = go_mem[i] + (xs(seed) & 255);
        while (rdtsc() < go) cpu_relax();
        t->run(slot, io + (u64)i * (u64)t->iosz, j->base + (u64)i * t->blk);
    }
    __asm__ volatile("sfence; mfence" ::: "memory"); /* WC buffers out before the counting */
    barrier(n, ls);
}

static int one_run(struct job *j, struct bm_result *r, u64 hang_ticks)
{
    const struct bm_xtest *t = j->t;
    for (int i = 0; i < j->S; i++) {
        t->locinit(j->base, i);
        for (int k = 0; k < t->nthreads; k++) t->init(k, io_mem[k] + (u64)i * (u64)t->iosz, j->base, i);
    }
    __asm__ volatile("sfence; mfence" ::: "memory");
    /* A fresh barrier for every run: count 0, global and local senses 0 (the
       number of barriers per run depends on S, so the parity differs). */
    __atomic_store_n(&bar_count, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&bar_sense, 0, __ATOMIC_RELEASE);
    for (int k = 0; k < 4; k++) j->sense[k] = 0;
    u64 t0 = rdtsc();
    bar_deadline = t0 + hang_ticks;
    if (!mp_run_until(job_litmus, j, (1ULL << t->nthreads) - 1, t0 + hang_ticks + hang_ticks / 4) || bm_hung) {
        bm_hung = 1;
        r->hung = 1;
        return 0;
    }
    r->ticks += rdtsc() - t0;
    for (int i = 0; i < j->S; i++) {
        u128 v[BM_MAXOBS];
        t->read(v, j->base, io_mem, i);
        if (t->cond(v)) r->pos++;
        u32 h = 0;
        for (; h < r->nhist; h++) {
            int same = 1;
            for (int o = 0; o < t->nobs; o++) if (r->hist[h].v[o] != v[o]) { same = 0; break; }
            if (same) break;
        }
        if (h == r->nhist) {
            if (r->nhist == BM_MAXHIST) { r->hist_overflow = 1; continue; }
            for (int o = 0; o < t->nobs; o++) r->hist[h].v[o] = v[o];
            r->hist[h].n = 0;
            r->hist[h].allowed = !t->have_kraken;
            for (int a = 0; a < t->nallowed && t->have_kraken; a++) {
                int same = 1;
                for (int o = 0; o < t->nobs; o++) if (t->allowed[a * t->nobs + o] != v[o]) { same = 0; break; }
                if (same) { r->hist[h].allowed = 1; break; }
            }
            r->nhist++;
        }
        r->hist[h].n++;
        if (!r->hist[h].allowed) r->outside++;
    }
    r->iters += (u64)j->S;
    r->runs++;
    return 1;
}

void bm_run_test(const struct bm_xtest *t, int mt, u64 budget_ticks, u64 hang_ticks, struct bm_result *r)
{
    static struct job j;
    memset(r, 0, sizeof *r);
    if (bm_hung) { r->why_not = "an earlier run hung"; return; }
    if ((u32)t->nthreads > mp_nslots) { r->why_not = "fewer CPUs than threads"; return; }
    if (t->nthreads > 4 || t->nobs > BM_MAXOBS || t->iosz > 256) { r->why_not = "too large for the harness"; return; }
    memset(&j, 0, sizeof j);
    j.t = t;
    j.base = (unsigned char *)win_type_base(mt);
    j.S = (int)(TYPE_BYTES / t->blk) - 1;
    if (j.S > S_MAX) j.S = S_MAX;
    if (t->size_cap && j.S > t->size_cap) j.S = t->size_cap;
    if (j.S < 1) { r->why_not = "block larger than the window"; return; }
    for (int k = 0; k < 4; k++) j.seed[k] = (0x9E3779B97F4A7C15ULL * (u64)(k + 1)) ^ rdtsc();
    r->size = (u64)j.S;
    u64 t0 = rdtsc();
    if (!one_run(&j, r, hang_ticks)) { r->ran = 1; return; }
    u64 per = rdtsc() - t0;
    while (rdtsc() - t0 + per <= budget_ticks && (!t->runs_cap || r->runs < (u64)t->runs_cap))
        if (!one_run(&j, r, hang_ticks)) break;
    r->ran = 1;
}

static void tb_u128(struct tbuf *o, u128 v)
{
    /* Decimal print without 128-bit division (no __udivti3 / __umodti3 libcall on any clang):
       divide the four 32-bit limbs by 10 with 64-bit arithmetic (remainder < 10). */
    u32 w[4] = { (u32)(v >> 96), (u32)(v >> 64), (u32)(v >> 32), (u32)v };
    char b[48];
    int n = 0;
    do {
        u64 r = 0;
        for (int i = 0; i < 4; i++) { u64 cur = (r << 32) | w[i]; w[i] = (u32)(cur / 10); r = cur % 10; }
        b[n++] = (char)('0' + (int)r);
    } while (w[0] | w[1] | w[2] | w[3]);
    while (n) tb_c(o, b[--n]);
}

void bm_log_prefix(struct tbuf *o, const struct bm_xtest *t, int mt)
{
    if (t->label[0]) { tb_s(o, "bm-"); tb_s(o, t->label); tb_c(o, '/'); }
    else if (mt != MT_WB) { tb_s(o, "bm-"); tb_s(o, mt_name[mt]); tb_c(o, '/'); }
}

void bm_log_result(struct tbuf *o, const struct bm_xtest *t, int mt, const struct bm_result *r)
{
    tb_s(o, "% Results for "); bm_log_prefix(o, t, mt); tb_s(o, t->path); tb_s(o, " %\n");
    if (!r->ran || r->hung) {
        tb_s(o, "KIT: not run: "); tb_s(o, r->hung ? "the run hung (watchdog)" : r->why_not ? r->why_not : "?"); tb_s(o, "\n\n");
        return;
    }
    tb_s(o, "Test "); tb_s(o, t->name); tb_s(o, " Allowed\n");
    tb_s(o, "Histogram ("); tb_u(o, r->nhist); tb_s(o, " states)\n");
    for (u32 h = 0; h < r->nhist; h++) {
        tb_u(o, r->hist[h].n);
        tb_s(o, t->cond(r->hist[h].v) ? " *>" : " :>");
        for (int k = 0; k < t->nobs; k++) {
            u128 v = r->hist[h].v[k];
            tb_s(o, t->obs_name[k]); tb_c(o, '=');
            if ((v >> 64) == (BM_SYM(0) >> 64) && (u64)v < (u64)t->nlocs) tb_s(o, t->loc_name[(u64)v]);
            else tb_u128(o, t->obs_bytes[k] == 4 ? (v & 0xffffffffu) : v);
            tb_s(o, "; ");
        }
        tb_c(o, '\n');
    }
    tb_s(o, r->pos ? "Ok\n" : "No\n");
    tb_s(o, "\nWitnesses\nPositive: "); tb_u(o, r->pos); tb_s(o, ", Negative: "); tb_u(o, r->iters - r->pos); tb_c(o, '\n');
    tb_s(o, "Condition "); tb_s(o, t->cond_text); tb_s(o, r->pos ? " is validated\n" : " is NOT validated\n");
    tb_s(o, "Harness=kraken-x86-bm type="); tb_s(o, mt_name[mt]); tb_s(o, " size="); tb_u(o, r->size);
    tb_s(o, " runs="); tb_u(o, r->runs); tb_s(o, " delay="); tb_u(o, DELAY); tb_s(o, " jitter=255 ticks=");
    tb_u(o, r->ticks); tb_s(o, " kraken_outside="); tb_u(o, r->outside);
    if (r->hist_overflow) tb_s(o, " HISTOGRAM-OVERFLOW");
    tb_c(o, '\n');
    tb_s(o, "Observation "); tb_s(o, t->name);
    tb_s(o, r->pos == 0 ? " Never " : r->pos == r->iters ? " Always " : " Sometimes ");
    tb_u(o, r->pos); tb_c(o, ' '); tb_u(o, r->iters - r->pos); tb_s(o, "\n\n");
}
