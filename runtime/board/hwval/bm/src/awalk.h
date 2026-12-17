/* Bare-metal kit: A-WALK, page walks against a concurrent page-table writer (awalk.c). */
#ifndef BM_AWALK_H
#define BM_AWALK_H
#include "bm.h"

/* Before TPL_HIGH, with the window built and no CPU on the kit's tables: picks
   the PML4 slots, allocates and links the test's tables, writes the plan to
   `log`. 0 = refused (the reason is in `log`). */
int awalk_prepare(struct tbuf *log);
/* TPL_HIGH, every CPU on the kit's tables: installs the #PF hook on every CPU,
   runs every variant and access kind on every pair for about combo_ms each
   (0: 50 ms per step, the smoke run), removes the hook. `len` names the run
   length in the log. */
void awalk_run(struct tbuf *log, u64 hz, const char *len, u64 combo_ms);
int awalk_stuck(void);           /* a CPU did not come back (an unexpected #PF spins) */
void awalk_finish(void);         /* after the CPUs left the kit's tables: unlinks the slots */
void awalk_digest(const char *len, int ran, EFI_STATUS s_log);
#endif
