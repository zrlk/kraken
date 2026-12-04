/* Bare-metal kit: the board facts (facts.c), shared by bm_facts.efi and bm.efi. */
#ifndef BM_FACTS_H
#define BM_FACTS_H
#include "bm.h"
extern struct cpu_feat F;
extern struct mtrr_state M;
extern int win, hpet_read, win_all_wb;
extern u64 all, rtt_max;
extern u32 n_atom, n_core, pat_same, mtrr_same, cr3_same;
extern i64 skew_max;
struct tbuf *facts_tb(void);
void facts_begin(void);   /* CPUID, MTRRs, ACPI of the BSP */
void facts_mp(void);      /* MP services list; APs into the job loop */
void facts_run(void);     /* per CPU facts, TSC offsets, memory-type timing; builds the window */
void facts_digest(void);  /* the digest lines about the facts */
int bm_under_hypervisor(void);
int facts_split_lock_on(void);   /* MSR_MEMORY_CTRL[29], where enumerated */
int facts_uc_lock_on(void);      /* MSR_MEMORY_CTRL[28], where enumerated */
void job_enter(int slot, void *arg);  /* mp_run job: this CPU onto the kit tables and PAT */
void job_leave(int slot, void *arg);  /* and back */
void facts_status(const char *k, EFI_STATUS s); /* "k: ok|FAILED 0x..." */
#endif
