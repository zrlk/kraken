/* Cache-maintenance modes of the gfxdev test guest for tools/cohcheck (see coh.c). */
#ifndef GFXTEST_COH_H
#define GFXTEST_COH_H

#include <stdint.h>

enum coh_flush { COH_NONE, COH_CLFLUSH, COH_CLFLUSHOPT, COH_CLWB };

struct coh_mode {
    int paging;             /* PAE paging with the surface at COH_SURF_VA */
    uint64_t flags_4k;      /* extra PTE bits for the first 2 MiB of the surface */
    uint64_t flags_2m;      /* extra PDE bits for the rest */
    uint64_t pat;           /* IA32_PAT to load, 0 = leave it */
    int nt;                 /* write the surface with MOVNTI */
    enum coh_flush flush;   /* flush the surface after writing it */
    int skip_last;          /* ... except its last line */
};

/* Linear address of the surface with paging (an alias, not identity). */
#define COH_SURF_VA 0x40000000u

/* Parse "coh=NAME" from the multiboot command line (no coh= -> all zero). */
void coh_parse(const char *cmd, struct coh_mode *m);
/* Turn on paging if the mode asks for it; returns the CPU view of the surface. */
volatile uint32_t *coh_map(const struct coh_mode *m, uint32_t surf_pa);
void coh_store(const struct coh_mode *m, volatile uint32_t *p, uint32_t v);
/* Flush [p, p + bytes) as the mode says, then fence. */
void coh_flush(const struct coh_mode *m, volatile uint32_t *p, uint32_t bytes);

#endif
