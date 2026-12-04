/* Bare-metal kit: the device tests (P3a, devices.c). */
#ifndef BM_DEVICES_H
#define BM_DEVICES_H
#include "bm.h"
/* Finds the IOAPIC, the HPET and one PCI function through ACPI and maps their
   register pages strong UC in the kit's tables. TPL_APPLICATION, before any
   CPU enters the tables. Writes what it found and what it will touch to t. */
void dev_prepare(struct tbuf *t, const struct mtrr_state *m);
/* Runs the device tests and restores every register it wrote. TPL_HIGH,
   every CPU on the kit's tables. Results to log (bm-dev.log). */
void dev_run(struct tbuf *log, u64 hz, int scale);
/* For the digest. */
struct dev_summary { int ran, findings; char line[4][41]; };
extern struct dev_summary DEVSUM;
#endif
