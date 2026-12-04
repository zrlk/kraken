/*
 * Bare-metal kit: copied by make to build/gen/x/harness.h, so that the
 * generated tests' `#include "harness.h"` (litmus-extra's Linux harness)
 * gets this instead: the types and prototypes the test's code uses.
 */
#ifndef BM_XSHIM_H
#define BM_XSHIM_H
#include <stddef.h>
#include <stdint.h>
#include "xtest.h"
#ifndef LOCSTRIDE
#define LOCSTRIDE 128
#endif
#ifndef BLKALIGN
#define BLKALIGN 64
#endif
#define SYM(l) BM_SYM(l)
typedef struct {
    int size;
    unsigned char *mem;
    unsigned char *io[NTHREADS];
} ctx_t;
static void run_thread(int t, unsigned char *io, unsigned char *blk);
static void init_regs(int t, u128 *io, uint64_t (*addr)(ctx_t *, int, int), ctx_t *c, int i);
static void read_obs(u128 *v, ctx_t *c, int i);
static int cond_holds(const u128 *v);
#endif
