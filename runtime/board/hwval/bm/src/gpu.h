/* Bare-metal kit: the GPU register tests (P3b, gpu.c). Opt-in, key G. */
#ifndef BM_GPU_H
#define BM_GPU_H
#include "bm.h"
#include "devices.h"
/* Reads only: PCI 00:02.0 (config space through ports CF8h/CFCh), BAR0, and
   through the kit's strong-UC mapping of three BAR0 pages the GuC status, the
   WOPCM registers, the forcewake acknowledge and SOFT_SCRATCH(0..15). Maps the
   pages. TPL_APPLICATION, before any CPU enters the kit's tables. Writes what
   it found to t. -> 1 if the tests may run, 0 (and the reason in t) if not. */
int gpu_prepare(struct tbuf *t, const struct mtrr_state *m);
const char *gpu_why(void);
/* Runs the tests, restores SOFT_SCRATCH(1), SOFT_SCRATCH(2) and the forcewake
   request, and reads them back. TPL_HIGH, every CPU on the kit's tables. */
void gpu_run(struct tbuf *log, u64 hz, int scale);
extern struct dev_summary GPUSUM;
#endif
