/* Bare-metal kit: running a generated test (xrun.c). */
#ifndef BM_XRUN_H
#define BM_XRUN_H
#include "xtest.h"

#define BM_MAXHIST 128
struct bm_result {
    int ran, hung;
    const char *why_not;     /* when !ran */
    u64 iters, pos, ticks, runs, size;
    u64 outside;             /* iterations whose final state Kraken does not allow */
    u32 nhist;
    int hist_overflow;
    struct { u128 v[BM_MAXOBS]; u64 n; int allowed; } hist[BM_MAXHIST];
};
int bm_harness_init(void);   /* before TPL_HIGH: register, deadline arrays */
/* Runs t on memory type mt for about budget_ticks (at least one run). Caller:
   TPL_HIGH, every CPU on the kit's tables. A run that does not finish within
   hang_ticks stops: r->hung, and the harness refuses everything after. */
void bm_run_test(const struct bm_xtest *t, int mt, u64 budget_ticks, u64 hang_ticks, struct bm_result *r);
extern volatile int bm_hung;
/* The log name prefix: "" for a WB test without a label, else "bm-<type>/" or
   "bm-<label>/". */
void bm_log_prefix(struct tbuf *o, const struct bm_xtest *t, int mt);
void bm_log_result(struct tbuf *o, const struct bm_xtest *t, int mt, const struct bm_result *r);
#endif
