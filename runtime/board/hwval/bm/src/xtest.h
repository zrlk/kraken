/*
 * Bare-metal kit: a test as the generator (gen/gen_bm.py) emits it. The test's
 * code and tables come from litmus-extra/gen/gen_extra.py's gen_test, the
 * same C the Linux extra kit compiles; xshim.h stands in for that kit's
 * harness.h, and xdesc.h wraps the test into this descriptor.
 */
#ifndef BM_XTEST_H
#define BM_XTEST_H
#include "bm.h"

typedef unsigned __int128 u128;
#define BM_SYM(l) ((((u128)0xfeedfacecafe0000ull) << 64) | (u128)(l))
#define BM_MAXOBS 16

enum {
    XF_LOCKED = 1,      /* a lock-prefixed instruction or xchg with memory */
    XF_SPLITLOCK = 2,   /* ... on a location that straddles a cache line */
    XF_NT = 4,          /* movnti */
    XF_MIXED = 8,       /* locations of different memory types (loctype: in the list) */
    XF_M1 = 16,         /* in the M1 set (menu 1 and 2) */
};

struct bm_xtest {
    const char *path;        /* the litmus file, as the Linux kits name it */
    const char *label;       /* "" or a variant label (bm-<label>/ in the logs) */
    const char *name, *cond_text;
    int nthreads, nlocs, nobs, iosz;
    u32 blk, stride, blkalign;
    int size_cap, runs_cap;  /* 0: none */
    u32 flags;
    u32 types;               /* bit mt: runs on memory type mt (the base type for XF_MIXED) */
    const char *const *loc_name;
    const char *const *obs_name;
    const int *obs_bytes;
    void (*run)(int t, unsigned char *io, unsigned char *blk);
    void (*init)(int t, unsigned char *io, unsigned char *mem, int i);
    void (*locinit)(unsigned char *mem, int i);
    void (*read)(u128 *v, unsigned char *mem, unsigned char *const *io, int i);
    int (*cond)(const u128 *v);
    int have_kraken, nallowed;
    const u128 *allowed;     /* nallowed x nobs */
};
extern const struct bm_xtest *const bm_xtests[];
extern const int bm_nxtests;
extern const char bm_states_source[];  /* the embedded states files (md5s) and the Kraken revisions and binaries they name */
#endif
