/*
 * GuC message trace of the gfxdev test guest (guc.c) and of the board image
 * (test/board): every MMIO message, H2G and G2H message is recorded as one
 * text line; at the end the trace is compared with the trace the gfxdev model
 * produces (guc_trace.exp, embedded by the Makefile), and only a summary and
 * the lines that differ are printed.
 */
#ifndef GFXTEST_GUCTRACE_H
#define GFXTEST_GUCTRACE_H

#include <stdint.h>

/* Forget the recorded lines. */
void gt_clear(void);
/*
 * Record one line: TAG, the n dwords of a in hex, then, if r is not null,
 * " =" and the m dwords of r (a request and its reply).
 */
void gt_rec(const char *tag, const uint32_t *a, uint32_t n, const uint32_t *r, uint32_t m);
/*
 * Compare the recorded lines with exp (one line per message, '\n' after each).
 * Prints "GUCTRACE expected E got G differ D", then each differing stretch as
 * "@ exp line I, got line J" followed by "- " (expected) and "+ " (recorded)
 * lines, at most maxp lines in all. Returns D: per stretch, the larger of its
 * expected and recorded line counts, plus 1 if the trace buffer overflowed.
 */
uint32_t gt_compare(const char *exp, uint32_t maxp);
/* Print every recorded line as "T <line>" (to regenerate guc_trace.exp). */
void gt_dump(void);
/* Print v in decimal, or as 0x and eight hex digits. */
void gt_putd(uint32_t v);
void gt_putx(uint32_t v);

/* The expected trace, generated from guc_trace.exp by the Makefile. */
extern const char guc_trace_exp[];

#endif
