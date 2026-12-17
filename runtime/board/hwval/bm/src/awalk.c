/*
 * Bare-metal kit: A-WALK, hardware page walks against a concurrent writer of
 * the page tables (menu key W).
 *
 * The runtime assumes that a CPU which loads a slot's mark and then touches
 * the slot's memory makes a page walk that sees every paging-structure store,
 * and every zero fill of a new table page, that came before the mark store.
 * Intel SDM Vol. 3A (253668-090US) §11.2.2 orders a CPU's loads, not its page
 * walks. This test looks for a counterexample: writer A builds a new
 * translation with plain stores in the runtime's order (runtime/efi/stub/
 * x64_mmu.cc Map4kPage: a new table page is zeroed before the entry that
 * points to it, then the leaf), then stores the mark; reader B spins on the
 * mark and at once loads or stores through the new linear address. A #PF
 * there (the walk missed a store that the mark load saw), an error code other
 * than not-present, or a load that returns anything but the round's token (a
 * stale or wrong translation, a zero-filled page included) falsifies the
 * assumption on this part; the hook records where. Zero faults is evidence
 * only.
 *
 * Every cross-CPU access of the test (the token, the entries, the mark, the
 * acknowledgement, the barrier, the stop flag, the unexpected-fault record) is
 * a plain MOV or a LOCK-prefixed instruction in awalk_x64.asm; this file only
 * calls those functions. The BSP sets up each step before mp_run_until starts
 * it and reads the counters after mp_run_until returns (mp.c's job handshake).
 *
 * Variants (VA of iteration i in a PML4 slot of the kit's tables that the
 * firmware leaves free; j = k = 37*i mod 512):
 *   V1 cold  PT0[i] (data page)                      base + i*4K, i < 512
 *   V1 warm  the same, PT0[511] kept mapped and touched by B before each spin
 *            (B's PDE is cached; only the PTE read is fresh), i < 511
 *   V2       zero PT[i]; PD1[i] -> PT[i]; PT[i][j]   base + 1G + i*2M + j*4K
 *   V3       zero PD[i]; PDPT[2+i] -> PD[i]; zero PT[i]; PD[i][k] -> PT[i];
 *            PT[i][j]                                base + (2+i)G + k*2M + j*4K, i < 510
 * each as a load and as a store. Each iteration's stores begin with the
 * round's token into the data page. Fresh VAs every iteration, so no
 * invalidation per iteration; at a round's end A clears the entries it wrote,
 * both CPUs flush their TLBs and paging-structure caches, and the next round
 * maps the other of two data pages (WB, in the window). Pairs: the 12 ordered
 * pairs of CPUs 0-3, two at a time on disjoint CPUs, each pair in its own PML4
 * slot with its own tables and mark/ack lines.
 *
 * The #PF hook (awalk_x64.asm bm_pf_hook, vector 14 of a per-CPU IDT copy as
 * cpu.c msr_guard_on does for vector 13). A fault is expected only if RIP is
 * the reader's labelled access, the CPU is that lane's reader, the access kind
 * is the lane's, and CR2 is on the page of the iteration's address (VA+8 for
 * a store); the hook takes the iteration from the reader's descriptor, whose
 * address is in rcx at the access. An expected fault is counted and recorded
 * (iteration, CR2, error code, RIP, TSC, and a software walk: the first level
 * whose entry reads not-present), then retried with iretq; after 1000 faults
 * in one iteration the access is skipped. Any other #PF is recorded and stops
 * the run: an AP spins (the BSP's deadline reports it), the BSP leaves the
 * run.
 *
 * Test knob (make AWALK_NEG=N; never in a board image):
 *   1  A stores the mark before the new entries, 200000 or more TSC ticks
 *      earlier: the hook must count faults in most iterations, retried until
 *      the entries land (error code 0 for a load, 2 for a store; the software
 *      walk names the missing level: PTE for V1, PDE for V2, PDPTE for V3).
 *   2  The BSP, as a reader, touches an unmapped address of its slot outside
 *      the access labels: the BSP leaves the run, which stops.
 *   3  A reader's first access goes to an unmapped address of its own slot
 *      other than the iteration's: an unexpected #PF, the run hung.
 *   4  An AP reader touches an unmapped address of its slot outside the
 *      access labels: the AP spins, and the BSP's step deadline (the step's
 *      length plus 30 s) reports the run as hung.
 *   5  Every leaf maps a zero-filled page instead of the data page: every
 *      load returns 0, a wrong token in every iteration.
 */
#include "awalk.h"
#include "facts.h"

#ifndef AWALK_NEG
#define AWALK_NEG 0
#endif

#define PTE_ADDR 0x000FFFFFFFFFF000ULL
#define PAGE_MASK 0xFFFFFFFFFFFFF000ULL
#define CR4_PGE 0x80ULL
#define NREC 4
#define CAP 1000
#define MAXLANE 2
#define NCOMBO 8

struct awop { u64 kind, addr, val; };
struct awrec { u64 seq, cr2, err, rip, tsc; u32 walk, iter; };
/* The reader's descriptor (awalk_x64.asm reads the first six fields; the hook
   reads lane, iter and faults through the rcx of the faulting access). */
struct awrd { u64 mark, want, va, warm, deadline, out, lane, iter, faults; };
struct awbar { u64 count __attribute__((aligned(64))); u64 sense __attribute__((aligned(64))); };

extern u64 awalk_rd_ld(struct awrd *rd);
extern u64 awalk_rd_st(struct awrd *rd);
extern void awalk_publish(const struct awop *ops, u64 n, u64 *mark, u64 val);
extern u64 awalk_ld(const u64 *p);
extern void awalk_st(u64 *p, u64 v);
extern u64 awalk_xchg(u64 *p, u64 v);
extern u64 awalk_wait(const u64 *p, u64 want, u64 *hung, u64 deadline);
extern u64 awalk_barrier(struct awbar *b, u64 *my_sense, u64 *hung, u64 deadline);
extern void awalk_copy(u64 *dst, const u64 *src, u64 n);
extern void awalk_copy_flag(u64 *dst, const u64 *src, u64 n, u64 *flag, u64 v);
extern u64 awalk_guarded(void (*fn)(void *), void *arg, u64 *save_rsp);
extern char awalk_ld_at[], awalk_ld_end[], awalk_st_at[], awalk_st_end[], awalk_bail[];
extern void bm_pf_hook(void);
void awalk_pf(u64 *fr);

struct lane {
    u64 mark __attribute__((aligned(64)));
    u64 ack __attribute__((aligned(64)));
    u64 dummy_mark __attribute__((aligned(64)));
    struct awbar bar;
    u64 hung __attribute__((aligned(64)));
    u64 go;
    u64 sense[2];
    /* set by the BSP for a step */
    int a, b, var, kind, active;
    u64 base;                 /* slot << 39 */
    u64 *pdpt, *pd0, *pt0, *pd1, *pt, *pd;   /* pt, pd: 512 and 510 pages */
    u64 data_va[2], data_pa[2], zero_pa;
    u64 step_end, hang, seq0;
    /* the reader's CPU writes these (the hook included) */
    u64 iters, pf, multi, capskip, wrong, bad_err, timeouts, rounds, ticks;
    u64 nrec;
    struct awrec rec[NREC];
    u64 nwrong;
    u64 wrong_va[4], wrong_val[4];
    /* the writer's CPU */
    u64 seed;
};

static struct lane L[MAXLANE];
static int nlanes, slot_idx[MAXLANE];
static u64 *kit_pml4;
static int stuck, bsp_bailed;
static u64 guard_rsp;
static u64 unexp_claim __attribute__((aligned(64)));
static u64 unexp_valid __attribute__((aligned(64)));
static u64 unexp_rec[6];          /* slot, cr2, err, rip, tsc, walk */
static u64 unexp_seen[6];
static int unexp_set;
static const u64 zeros[512];

static const char *const var_name[4] = {"V1cold", "V1warm", "V2", "V3"};
static const u32 var_iters[4] = {512, 511, 512, 510};
static const char *const kind_name[2] = {"ld", "st"};
static const char *const walk_name[5] = {"all present", "PTE not present", "PDE not present", "PDPTE not present", "PML4E not present"};

/* schedule: steps of up to 2 ordered pairs on disjoint CPUs */
static int nsteps;
static int step_pair[12][MAXLANE][2];
static int step_npairs[12];

static struct { u64 iters, pf, wrong, capskip, multi, bad_err, ticks; int ran; } tot[NCOMBO];

static u64 xs(u64 *s) { u64 x = *s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return *s = x; }

static void flush_all(void)
{
    u64 c4 = rdcr4();
    if (c4 & CR4_PGE) { wrcr4(c4 & ~CR4_PGE); wrcr4(c4); }
    else wrcr3(rdcr3());
}

/* ---- the #PF hook: a per-CPU IDT copy with vector 14 replaced ---- */
struct idtr { u16 limit; u64 base; } __attribute__((packed));
static struct idtr pf_saved[BM_MAXCPU];
static u8 pf_idt[BM_MAXCPU][4096] __attribute__((aligned(16)));

static void hook_on(int slot, void *arg)
{
    (void)arg;
    struct idtr cur, mine;
    u16 cs;
    __asm__ volatile("sidt %0" : "=m"(cur));
    __asm__ volatile("mov %%cs,%0" : "=r"(cs));
    pf_saved[slot] = cur;
    u64 n = (u64)cur.limit + 1;
    if (n > 4096) n = 4096;
    memset(pf_idt[slot], 0, 4096);
    memcpy(pf_idt[slot], (void *)cur.base, n);
    u64 h = (u64)&bm_pf_hook;
    u8 *e = pf_idt[slot] + 14 * 16;
    e[0] = (u8)h; e[1] = (u8)(h >> 8);
    e[2] = (u8)cs; e[3] = (u8)(cs >> 8);
    e[4] = 0; e[5] = 0x8E;
    e[6] = (u8)(h >> 16); e[7] = (u8)(h >> 24);
    e[8] = (u8)(h >> 32); e[9] = (u8)(h >> 40); e[10] = (u8)(h >> 48); e[11] = (u8)(h >> 56);
    e[12] = e[13] = e[14] = e[15] = 0;
    mine.limit = 4095;
    mine.base = (u64)pf_idt[slot];
    __asm__ volatile("lidt %0" ::"m"(mine) : "memory");
}

static void hook_off(int slot, void *arg)
{
    (void)arg;
    __asm__ volatile("lidt %0" ::"m"(pf_saved[slot]) : "memory");
}

/* The first level whose entry reads not-present for va in this CPU's tables
   (4 = PML4E ... 1 = PTE), 0 if all are present. Plain loads through the
   firmware's identity map, which the kit's tables keep for the table pages.
   Information only: it runs after the fault, so the writer may have stored
   the missing entry by then ("all present"). */
static u32 soft_walk(u64 va)
{
    u64 *t = (u64 *)(rdcr3() & PTE_ADDR);
    for (int lvl = 4; lvl >= 1; lvl--) {
        u64 e = t[(va >> (12 + 9 * (lvl - 1))) & 511];
        if (!(e & 1)) return (u32)lvl;
        if (lvl > 1 && (e & 0x80)) return 0;
        t = (u64 *)(e & PTE_ADDR);
    }
    return 0;
}

static int slot_of_this_cpu(void)
{
    u32 id = cpu_apic_id();
    for (u32 k = 0; k < mp_nslots && k < BM_MAXCPU; k++)
        if (mp_slot_apic[k] == id) return (int)k;
    return -1;
}

static u32 jk(u32 i) { return (37u * i) & 511u; }

static u64 va_of(const struct lane *ln, u32 i)
{
    switch (ln->var) {
    case 0: case 1: return ln->base + (u64)i * 4096;
    case 2: return ln->base + (1ULL << 30) + ((u64)i << 21) + (u64)jk(i) * 4096;
    default: return ln->base + ((u64)(2 + i) << 30) + ((u64)jk(i) << 21) + (u64)jk(i) * 4096;
    }
}

/* fr: the saved r11, r10, r9, r8, rdx, rcx, rax, then the error code, RIP,
   CS, RFLAGS, RSP, SS (awalk_x64.asm bm_pf_hook). */
void awalk_pf(u64 *fr)
{
    u64 cr2;
    __asm__ volatile("mov %%cr2,%0" : "=r"(cr2));
    u64 err = fr[7], rip = fr[8];
    int at_ld = rip == (u64)awalk_ld_at, at_st = rip == (u64)awalk_st_at;
    int slot = slot_of_this_cpu();
    if (at_ld || at_st) {
        struct awrd *rd = (struct awrd *)fr[5];   /* rcx at the labelled access */
        if (rd->lane < (u64)nlanes) {
            struct lane *ln = &L[rd->lane];
            /* the iteration's address from the lane's own layout, not from rd->va */
            u64 page = (va_of(ln, (u32)rd->iter) + (at_st ? 8 : 0)) & PAGE_MASK;
            if (ln->active && ln->b == slot && ln->kind == at_st && (cr2 & PAGE_MASK) == page) {
                ln->pf++;
                rd->faults++;
                if (rd->faults == 2) ln->multi++;
                if (err != (at_st ? 2u : 0u)) ln->bad_err++;
                if (ln->nrec < NREC) {
                    struct awrec *r = &ln->rec[ln->nrec];
                    r->seq = rd->want; r->iter = (u32)rd->iter; r->cr2 = cr2; r->err = err; r->rip = rip;
                    r->tsc = rdtsc(); r->walk = soft_walk(cr2);
                }
                ln->nrec++;
                if (rd->faults >= CAP) {
                    ln->capskip++;
                    fr[8] = at_ld ? (u64)awalk_ld_end : (u64)awalk_st_end;
                    fr[2] = 1;   /* r9: the access was skipped */
                }
                return;      /* iretq: retry the access (or continue after it) */
            }
        }
    }
    if (awalk_xchg(&unexp_claim, 1) == 0) {
        u64 r[6] = {(u64)(long long)slot, cr2, err, rip, rdtsc(), soft_walk(cr2)};
        awalk_copy_flag(unexp_rec, r, 6, &unexp_valid, 1);
    }
    for (int l = 0; l < nlanes; l++) awalk_st(&L[l].hung, 1);
    if (slot == 0 && guard_rsp) {
        bsp_bailed = 1;
        fr[8] = (u64)awalk_bail;
        fr[11] = guard_rsp;
        return;
    }
    for (;;) cpu_relax();
}

static int lane_barrier(struct lane *ln, int who)
{
    return (int)awalk_barrier(&ln->bar, &ln->sense[who], &ln->hung, rdtsc() + ln->hang);
}

/* The page-table stores of iteration i, in Map4kPage's order. -> their number. */
static u64 ops_of(const struct lane *ln, u32 i, u64 data_pa, struct awop *o)
{
    u64 pt = (u64)ln->pt + (u64)i * 4096, pd = (u64)ln->pd + (u64)i * 4096;
    switch (ln->var) {
    case 0: case 1:
        o[0] = (struct awop){0, (u64)&ln->pt0[i], data_pa | 3};
        return 1;
    case 2:
        o[0] = (struct awop){1, pt, 0};
        o[1] = (struct awop){0, (u64)&ln->pd1[i], pt | 3};
        o[2] = (struct awop){0, pt + 8 * jk(i), data_pa | 3};
        return 3;
    default:
        o[0] = (struct awop){1, pd, 0};
        o[1] = (struct awop){0, (u64)&ln->pdpt[2 + i], pd | 3};
        o[2] = (struct awop){1, pt, 0};
        o[3] = (struct awop){0, pd + 8 * jk(i), pt | 3};
        o[4] = (struct awop){0, pt + 8 * jk(i), data_pa | 3};
        return 5;
    }
}

/* The entries a round wrote, cleared with MOV stores. */
static void clear_round(struct lane *ln, u32 n)
{
    u64 *e = ln->var <= 1 ? ln->pt0 : ln->var == 2 ? ln->pd1 : ln->pdpt + 2;
    awalk_copy(e, zeros, n);
}

static u64 token_of(const struct lane *ln, u64 round)
{
    return 0xA3A1000000000000ULL | (u64)(ln - L) << 44 | ((ln->seq0 >> 32) & 0xFFF) << 32 | (round & 0xFFFFFFFFULL);
}

static void writer(struct lane *ln)
{
    u32 n = var_iters[ln->var];
    struct awop ops[6];
    u64 seq = ln->seq0, round = 0;
    flush_all();
    for (;;) {
        u64 go = !awalk_ld(&ln->hung) && rdtsc() < ln->step_end;
        awalk_st(&ln->go, go);
        if (!lane_barrier(ln, 0) || !go) break;
        u64 tok = token_of(ln, round);
        int pg = (int)(round & 1);
        u64 leaf_pa = AWALK_NEG == 5 ? ln->zero_pa : ln->data_pa[pg];
        for (u32 i = 0; i < n && !awalk_ld(&ln->hung); i++) {
            seq++;
            ops[0] = (struct awop){0, ln->data_va[pg], tok};
            u64 k = 1 + ops_of(ln, i, leaf_pa, ops + 1);
#if AWALK_NEG == 1
            awalk_st(&ln->mark, seq);
            u64 t = rdtsc() + 200000 + (xs(&ln->seed) & 255);
            while (rdtsc() < t) cpu_relax();
            awalk_publish(ops, k, &ln->dummy_mark, seq);
#else
            u64 t = rdtsc() + (xs(&ln->seed) & 255);
            while (rdtsc() < t) cpu_relax();
            awalk_publish(ops, k, &ln->mark, seq);
#endif
            if (awalk_wait(&ln->ack, seq, &ln->hung, rdtsc() + ln->hang)) break;
        }
        if (!lane_barrier(ln, 0)) break;
        clear_round(ln, n);
        if (!lane_barrier(ln, 0)) break;
        flush_all();
        if (!lane_barrier(ln, 0)) break;
        round++;
    }
}

static void reader(struct lane *ln, int slot)
{
    u32 n = var_iters[ln->var];
    u64 seq = ln->seq0, round = 0;
    struct awrd rd;
    memset(&rd, 0, sizeof rd);
    rd.mark = (u64)&ln->mark;
    rd.warm = ln->var == 1 ? ln->base + 511 * 4096ULL : 0;
    rd.lane = (u64)(ln - L);
    flush_all();
    (void)slot;
#if AWALK_NEG == 2
    if (slot == 0) (void)awalk_ld((const u64 *)(ln->base + (1ULL << 30) - 4096));
#elif AWALK_NEG == 4
    if (slot != 0) (void)awalk_ld((const u64 *)(ln->base + (1ULL << 30) - 4096));
#endif
    u64 t0 = rdtsc();
    for (;;) {
        if (!lane_barrier(ln, 1) || !awalk_ld(&ln->go)) break;
        u64 tok = token_of(ln, round);
        for (u32 i = 0; i < n && !awalk_ld(&ln->hung); i++) {
            seq++;
            rd.want = seq; rd.va = va_of(ln, i); rd.iter = i; rd.faults = 0;
#if AWALK_NEG == 3
            if (i == 0 && round == 0) rd.va = ln->base + (256ULL << 30);
#endif
            rd.deadline = rdtsc() + ln->hang;
            u64 st = ln->kind ? awalk_rd_st(&rd) : awalk_rd_ld(&rd);
            if (st == 2) { ln->timeouts++; awalk_st(&ln->hung, 1); break; }
            if (st == 0 && rd.out != tok) {
                if (ln->nwrong < 4) { ln->wrong_va[ln->nwrong] = rd.va; ln->wrong_val[ln->nwrong] = rd.out; }
                ln->nwrong++;
                ln->wrong++;
            }
            ln->iters++;
            awalk_st(&ln->ack, seq);
        }
        if (!lane_barrier(ln, 1)) break;
        if (!lane_barrier(ln, 1)) break;
        flush_all();
        if (!lane_barrier(ln, 1)) break;
        round++;
    }
    ln->ticks = rdtsc() - t0;
    ln->rounds = round;
}

static void role(void *arg)
{
    int slot = (int)(u64)arg;
    for (int l = 0; l < nlanes; l++) {
        if (!L[l].active) continue;
        if (L[l].a == slot) writer(&L[l]);
        else if (L[l].b == slot) reader(&L[l], slot);
    }
}

static void job_step(int slot, void *arg)
{
    (void)arg;
    if (slot == 0) {
        if (awalk_guarded(role, (void *)0, &guard_rsp)) bsp_bailed = 1;
        guard_rsp = 0;
    } else {
        role((void *)(u64)slot);
    }
}

/* ---- prepare, run, results ---- */
int awalk_prepare(struct tbuf *log)
{
    nlanes = 0;
    tb_s(log, "awalk.test: A-WALK, page walks against a concurrent page-table writer (see README)\n");
    tb_kv(log, "awalk.neg", AWALK_NEG);
    if (!WIN.ok) { tb_ks(log, "awalk.refused", WIN.refusal); return 0; }
    if (mp_nslots < 2) { tb_ks(log, "awalk.refused", "fewer than 2 CPUs in the kit's loop"); return 0; }
    kit_pml4 = (u64 *)(WIN.cr3_kit & PTE_ADDR);
    int ia = (int)(WIN.alias >> 39);
    int want = mp_nslots >= 4 ? 2 : 1;
    for (int k = ia - 1; k > 0 && nlanes < want; k--)
        if (!(kit_pml4[k] & 1)) slot_idx[nlanes++] = k;
    if (!nlanes) { tb_ks(log, "awalk.refused", "no free lower-half PML4 slot below the window's alias"); return 0; }
    if (nlanes < want) tb_s(log, "awalk.note: one free PML4 slot only: one pair at a time\n");
    for (int l = 0; l < nlanes; l++) {
        struct lane *ln = &L[l];
        memset(ln, 0, sizeof *ln);
        u64 p = bm_alloc_pages(4 + 512 + 510 + 1);
        if (!p) { tb_ks(log, "awalk.refused", "no memory for the test's tables (4.1 MiB per pair)"); nlanes = 0; return 0; }
        ln->pdpt = (u64 *)p; ln->pd0 = (u64 *)(p + 4096); ln->pt0 = (u64 *)(p + 8192); ln->pd1 = (u64 *)(p + 12288);
        ln->pt = (u64 *)(p + 16384); ln->pd = (u64 *)(p + 16384 + 512 * 4096ULL);
        ln->zero_pa = p + (4 + 512 + 510) * 4096ULL;   /* zero-filled (NEG 5's leaf) */
        ln->base = (u64)slot_idx[l] << 39;
        for (int d = 0; d < 2; d++) {
            u64 off = (u64)(120 + 2 * l + d) * 4096;   /* the last WB pages of the window */
            ln->data_va[d] = win_type_base(MT_WB) + off;
            ln->data_pa[d] = WIN.phys + off;
        }
        ln->seed = rdtsc() * (u64)(2 * l + 3) | 1;
        kit_pml4[slot_idx[l]] = (u64)ln->pdpt | 3;
        tb_s(log, "awalk.pair_slot["); tb_u(log, (u64)l); tb_s(log, "]: PML4 "); tb_u(log, (u64)slot_idx[l]);
        tb_s(log, " va "); tb_x(log, ln->base, 16); tb_s(log, " tables "); tb_x(log, p, 16); tb_c(log, '\n');
    }
    u32 c = mp_nslots >= 4 ? 4 : mp_nslots;
    nsteps = 0;
    if (nlanes == 2 && c == 4) {
        static const int S[6][2][2] = {{{0, 1}, {2, 3}}, {{1, 0}, {3, 2}}, {{0, 2}, {1, 3}},
                                       {{2, 0}, {3, 1}}, {{0, 3}, {1, 2}}, {{3, 0}, {2, 1}}};
        for (int s = 0; s < 6; s++) {
            step_npairs[s] = 2;
            for (int q = 0; q < 2; q++) { step_pair[s][q][0] = S[s][q][0]; step_pair[s][q][1] = S[s][q][1]; }
        }
        nsteps = 6;
    } else {
        for (u32 a = 0; a < c; a++)
            for (u32 b = 0; b < c; b++)
                if (a != b) { step_npairs[nsteps] = 1; step_pair[nsteps][0][0] = (int)a; step_pair[nsteps][0][1] = (int)b; nsteps++; }
    }
    tb_kv(log, "awalk.cpus_used", c);
    tb_kv(log, "awalk.pairs_at_once", (u64)nlanes);
    tb_kv(log, "awalk.steps", (u64)nsteps);
    return 1;
}

static void set_tables(struct lane *ln)
{
    memset(ln->pdpt, 0, 4096); memset(ln->pd0, 0, 4096); memset(ln->pt0, 0, 4096); memset(ln->pd1, 0, 4096);
    if (ln->var <= 1) { ln->pdpt[0] = (u64)ln->pd0 | 3; ln->pd0[0] = (u64)ln->pt0 | 3; }
    if (ln->var == 1) ln->pt0[511] = ln->data_pa[0] | 3;
    if (ln->var == 2) ln->pdpt[1] = (u64)ln->pd1 | 3;
}

static void log_step(struct tbuf *log, struct lane *ln, u64 hz)
{
    tb_s(log, "AWSUM "); tb_s(log, var_name[ln->var]); tb_c(log, ' '); tb_s(log, kind_name[ln->kind]);
    tb_s(log, " A="); tb_u(log, (u64)ln->a); tb_s(log, " B="); tb_u(log, (u64)ln->b);
    tb_s(log, " iters="); tb_u(log, ln->iters); tb_s(log, " pf="); tb_u(log, ln->pf);
    tb_s(log, " multi="); tb_u(log, ln->multi); tb_s(log, " capskip="); tb_u(log, ln->capskip);
    tb_s(log, " wrong_token="); tb_u(log, ln->wrong); tb_s(log, " bad_err="); tb_u(log, ln->bad_err);
    tb_s(log, " timeouts="); tb_u(log, ln->timeouts); tb_s(log, " rounds="); tb_u(log, ln->rounds);
    tb_s(log, " per_s="); tb_u(log, ln->ticks ? ln->iters * (hz / 1000) / (ln->ticks / 1000 + 1) : 0);
    tb_s(log, ln->hung ? " hung=1\n" : " hung=0\n");
    for (u64 r = 0; r < ln->nrec && r < NREC; r++) {
        const struct awrec *x = &ln->rec[r];
        tb_s(log, "AWREC "); tb_s(log, var_name[ln->var]); tb_c(log, ' '); tb_s(log, kind_name[ln->kind]);
        tb_s(log, " B="); tb_u(log, (u64)ln->b); tb_s(log, " iter="); tb_u(log, x->iter);
        tb_s(log, " seq="); tb_u(log, x->seq); tb_s(log, " cr2="); tb_x(log, x->cr2, 16);
        tb_s(log, " err="); tb_x(log, x->err, 2); tb_s(log, " rip="); tb_x(log, x->rip, 16);
        tb_s(log, " tsc="); tb_u(log, x->tsc); tb_s(log, " walk="); tb_s(log, walk_name[x->walk > 4 ? 0 : x->walk]);
        tb_c(log, '\n');
    }
    for (u64 w = 0; w < ln->nwrong && w < 4; w++) {
        tb_s(log, "AWWRONG "); tb_s(log, var_name[ln->var]); tb_c(log, ' '); tb_s(log, kind_name[ln->kind]);
        tb_s(log, " va="); tb_x(log, ln->wrong_va[w], 16); tb_s(log, " value="); tb_x(log, ln->wrong_val[w], 16); tb_c(log, '\n');
    }
}

void awalk_run(struct tbuf *log, u64 hz, const char *len, u64 combo_ms)
{
    u64 step_ms = combo_ms ? combo_ms / (u64)nsteps : 50;
    if (step_ms < 50) step_ms = 50;
    tb_ks(log, "awalk.length", len);
    tb_kv(log, "awalk.ms_per_step", step_ms);
    tb_kv(log, "awalk.tsc_hz", hz);
    u64 hang = hz * 10;
    mp_run_until(hook_on, NULL, all, rdtsc() + hang);
    for (int combo = 0; combo < NCOMBO && !stuck && !bsp_bailed; combo++) {
        int var = combo / 2, kind = combo % 2;
        for (int s = 0; s < nsteps && !stuck && !bsp_bailed; s++) {
            u64 mask = 0;
            for (int l = 0; l < nlanes; l++) {
                struct lane *ln = &L[l];
                u64 seq0 = ln->seq0;
                u64 *pdpt = ln->pdpt, *pd0 = ln->pd0, *pt0 = ln->pt0, *pd1 = ln->pd1, *pt = ln->pt, *pd = ln->pd;
                u64 b = ln->base, dv0 = ln->data_va[0], dv1 = ln->data_va[1], dp0 = ln->data_pa[0], dp1 = ln->data_pa[1], seed = ln->seed;
                u64 zp = ln->zero_pa;
                memset(ln, 0, sizeof *ln);
                ln->pdpt = pdpt; ln->pd0 = pd0; ln->pt0 = pt0; ln->pd1 = pd1; ln->pt = pt; ln->pd = pd; ln->base = b;
                ln->data_va[0] = dv0; ln->data_va[1] = dv1; ln->data_pa[0] = dp0; ln->data_pa[1] = dp1; ln->seed = seed;
                ln->zero_pa = zp;
                ln->seq0 = seq0 + 0x100000;
                if (l >= step_npairs[s]) continue;
                ln->a = step_pair[s][l][0]; ln->b = step_pair[s][l][1];
                ln->var = var; ln->kind = kind; ln->hang = hang;
                set_tables(ln);
                ln->mark = ln->ack = ln->seq0;
                ln->active = 1;
                mask |= 1ULL << ln->a | 1ULL << ln->b;
            }
            u64 now = rdtsc();
            for (int l = 0; l < step_npairs[s]; l++) L[l].step_end = now + hz / 1000 * step_ms;
            /* The BSP wrote the lanes before this call and reads them after it
               returns: mp.c's job handshake. */
            if (!mp_run_until(job_step, NULL, mask, now + hz / 1000 * step_ms + 3 * hang)) stuck = 1;
            if (awalk_ld(&unexp_valid) && !unexp_set) { awalk_copy(unexp_seen, unexp_rec, 6); unexp_set = 1; }
            for (int l = 0; l < step_npairs[s]; l++) {
                struct lane *ln = &L[l];
                ln->active = 0;
                log_step(log, ln, hz);
                tot[combo].iters += ln->iters; tot[combo].pf += ln->pf; tot[combo].wrong += ln->wrong;
                tot[combo].capskip += ln->capskip; tot[combo].multi += ln->multi; tot[combo].bad_err += ln->bad_err;
                tot[combo].ran = 1;
            }
            for (int l = 0; l < nlanes; l++) { memset(L[l].pdpt, 0, 4096); }
        }
    }
    if (stuck || bsp_bailed || unexp_set) {
        tb_s(log, "AWHUNG");
        if (unexp_set) {
            tb_s(log, " unexpected_pf slot="); tb_u(log, unexp_seen[0]); tb_s(log, " cr2="); tb_x(log, unexp_seen[1], 16);
            tb_s(log, " err="); tb_x(log, unexp_seen[2], 2); tb_s(log, " rip="); tb_x(log, unexp_seen[3], 16);
            tb_s(log, " walk="); tb_s(log, walk_name[unexp_seen[5] > 4 ? 0 : unexp_seen[5]]);
        }
        tb_s(log, stuck ? " a CPU did not come back by the deadline" : " the run stopped");
        tb_c(log, '\n');
    }
    if (!stuck) mp_run_until(hook_off, NULL, all, rdtsc() + hang);
    else hook_off(0, NULL);
    u64 ti = 0, tp = 0, tw = 0, tb = 0;
    for (int c = 0; c < NCOMBO; c++) {
        if (!tot[c].ran) continue;
        tb_s(log, "AWTOTAL "); tb_s(log, var_name[c / 2]); tb_c(log, ' '); tb_s(log, kind_name[c % 2]);
        tb_s(log, " iters="); tb_u(log, tot[c].iters); tb_s(log, " pf="); tb_u(log, tot[c].pf);
        tb_s(log, " multi="); tb_u(log, tot[c].multi); tb_s(log, " capskip="); tb_u(log, tot[c].capskip);
        tb_s(log, " wrong_token="); tb_u(log, tot[c].wrong); tb_s(log, " bad_err="); tb_u(log, tot[c].bad_err); tb_c(log, '\n');
        ti += tot[c].iters; tp += tot[c].pf; tw += tot[c].wrong; tb += tot[c].bad_err;
    }
    tb_kv(log, "awalk.total_iterations", ti);
    tb_kv(log, "awalk.total_faults", tp);
    tb_kv(log, "awalk.total_wrong_token", tw);
    tb_kv(log, "awalk.total_bad_err", tb);
    tb_kv(log, "awalk.hung", (u64)(stuck || bsp_bailed || unexp_set));
    tb_ks(log, "awalk.reading", stuck || bsp_bailed || unexp_set ? "INCOMPLETE: the run stopped (AWHUNG above); not evidence"
                                : tp || tw || tb ? "FINDING: a fault, a bad error code or a wrong token falsifies the assumption on this part (records above)"
                                         : "no fault and no wrong token: evidence only (the README keeps the assumption)");
}

int awalk_stuck(void) { return stuck; }

void awalk_finish(void)
{
    for (int l = 0; l < nlanes; l++) kit_pml4[slot_idx[l]] = 0;
}

static void count5(struct tbuf *o, u64 v)
{
    if (v < 100000) tb_u(o, v);
    else if (v < 100000000) { tb_u(o, v / 1000); tb_c(o, 'K'); }
    else { tb_u(o, v / 1000000); tb_c(o, 'M'); }
}

void awalk_digest(const char *len, int ran, EFI_STATUS s_log)
{
    char line[64];
    struct tbuf T;
    tb_init(&T, line, sizeof line);
    tb_s(&T, "AWALK "); tb_s(&T, len);
    if (!ran) { tb_s(&T, " NOT RUN"); dg_line(line); return; }
    if (AWALK_NEG) { tb_s(&T, " NEG"); tb_u(&T, AWALK_NEG); }
    if (stuck || bsp_bailed || unexp_set) tb_s(&T, " HUNG");
    tb_s(&T, EFI_ERROR(s_log) ? " LOG FAILED" : " LOG OK");
    dg_line(line);
    dg_line("VAR    KIND  ITERS   FAULTS  WRONG-TOKEN");
    for (int c = 0; c < NCOMBO; c++) {
        if (!tot[c].ran) continue;
        tb_init(&T, line, sizeof line);
        tb_s(&T, var_name[c / 2]); for (u64 k = T.n; k < 7; k++) tb_c(&T, ' ');
        tb_s(&T, kind_name[c % 2]); tb_s(&T, "    ");
        u64 m = T.n; count5(&T, tot[c].iters); for (u64 k = T.n; k < m + 8; k++) tb_c(&T, ' ');
        m = T.n; count5(&T, tot[c].pf); for (u64 k = T.n; k < m + 8; k++) tb_c(&T, ' ');
        count5(&T, tot[c].wrong);
        dg_line(line);
    }
    dg_line("(FAULTS OR WRONG-TOKEN > 0: FINDING)");
}
