/*
 * Kraken EFI stub, x86-64: restartable sequences: the loaded unit's
 * window table and its loader (rseq_load_x64.cc), read by the interrupt
 * entries' rewind (entry.asm, RSEQ_REWIND).
 *
 * The table. scc_gc_rseq (the descriptor's word 6, SccGcDesc::rseq) is
 * [Q, then Q entries of five 8-byte words (start, commit, restart, fail,
 * kind)]; start, commit, restart and fail are `label - scc_text_start`,
 * like the maps' keys; kind 0 is a window, 1 an allocation block (from
 * RS-1). Descriptor version 3 iff Q >= 1, version 2 iff Q = 0 (so tables
 * without windows stay version 2, byte for byte). A window is
 * `R: load W; S: ...; C:`, its fail target F, with R < S < C and F outside
 * [R, C]; an interrupt whose rip is in [S, C) resumes at R. An allocation
 * block has R == S and no fail target (its fail word is C).
 *
 * What the runtime keeps. One unit, one table, read in place: gRseqWords
 * points at entry 0 of the checked table (the descriptor's read-only
 * segment, or a self-test's array), gRseqBase is the text start the offsets
 * are from, gRseqN the count; gRseqLo = restart_0 and gRseqHi = commit_last
 * as addresses (both 0 when N = 0), the fast path's span. No copy and no
 * bound on N: the loader checks the entries where they lie (sorted, in the
 * text, the shape rules) and the interrupt entries' bisect reads them there
 * (entry.asm, RSEQ_SLOW: entry i at gRseqWords + 40 i, its fields at
 * RSEQ_E_*). Written on the BSP by the loader before any unit thread exists
 * and before the APs start (MapRuntimeStartImage), and read-only after; the
 * APs are ordered after it by the SMP barrier (smp_x64.cc, gSmpGo). The
 * table's memory stays mapped and unchanged while the unit runs (the unit's
 * read-only segment; a self-test's array, which it does not write while it
 * is installed).
 *
 * The kinds. Kind 0, a window: an interrupt whose rip is in [S, C) resumes at
 * R. Kind 1, an allocation block (the inline allocation sequence, LvbCoverX64's
 * class): the same rewind at every interrupt entry, with R == S (a rip
 * at S is at the restart point and is not rewound) and its fail word equal
 * to C (it has no fail target), the compiler's format (Scc/Cert/Maps.lean,
 * Rseq.orderOk).
 */
#ifndef KRAKEN_EFI_RSEQ_X64_H_
#define KRAKEN_EFI_RSEQ_X64_H_

#include <stdint.h>  // clang's own header

constexpr uint64_t kRseqKindWindow = 0;
constexpr uint64_t kRseqKindAlloc = 1;
constexpr uint64_t kRseqEntryWords = 5;  // start, commit, restart, fail, kind
/* An entry's fields, in words (entry.asm's RSEQ_E_* are these times 8). */
constexpr uint64_t kRseqEStart = 0, kRseqECommit = 1, kRseqERestart = 2, kRseqEFail = 3, kRseqEKind = 4;
/* The descriptor version of a unit with windows (gctab_x64.h has 2). */
constexpr uint64_t kSccGcDescVersionRseq = 3;
/* The fallback pass's timer vector (entry.asm, RSEQ_FB_VECTOR), class 15,
   above every device vector (irq_x64.h); its IDT entry (stub_x64.cc). */
constexpr uint32_t kRseqFbVector = 0xF0;
extern "C" uint64_t RseqFbEntry;  // entry.asm

extern "C" const uint64_t* gRseqWords;
extern "C" uint64_t gRseqBase, gRseqLo, gRseqHi, gRseqN;
/* Entry i's addresses and kind (i < gRseqN). */
inline uint64_t RseqStart(uint64_t i) { return gRseqBase + gRseqWords[i * kRseqEntryWords + kRseqEStart]; }
inline uint64_t RseqCommit(uint64_t i) { return gRseqBase + gRseqWords[i * kRseqEntryWords + kRseqECommit]; }
inline uint64_t RseqRestart(uint64_t i) { return gRseqBase + gRseqWords[i * kRseqEntryWords + kRseqERestart]; }
inline uint64_t RseqFail(uint64_t i) { return gRseqBase + gRseqWords[i * kRseqEntryWords + kRseqEFail]; }
inline uint64_t RseqKind(uint64_t i) { return gRseqWords[i * kRseqEntryWords + kRseqEKind]; }

/* Whether the loader and the GC reader accept descriptor version v. */
inline bool RseqDescVersionOk(uint64_t v) { return v == 2 || v == kSccGcDescVersionRseq; }

/* Checks the q entries at words (kRseqEntryWords each, offsets from base)
   against the shape rules: kind 0 (a window) with restart < start < commit
   and fail not in [restart, commit]; kind 1 (an allocation block) with
   restart == start < commit and fail == commit (it has no fail target: the
   compiler's format, Rseq.orderOk); no other kind; every address in
   [text_lo, text_hi); sorted with commit_i <= restart_{i+1}. Returns nullptr,
   or why not. */
const char* RseqCheck(const uint64_t* words, uint64_t q, uint64_t base, uint64_t text_lo, uint64_t text_hi);

/* Installs checked entries in place (or none: words null, q 0), each store an
   OrdStore64: gRseqHi := 0 first, which empties the fast path's span
   [gRseqLo, gRseqHi) for every rip, then gRseqLo := 0, gRseqWords, gRseqBase,
   gRseqN, gRseqLo, and gRseqHi last, so that an entry that tests the span
   after the first store and before the last goes to no table. The product
   loader installs on the BSP before the APs start (single-threaded); the
   self-test installs while the APs run, where an entry already past the span
   test when the first store lands may still read the words mid-change (the
   self-test's windows are not running then). A later unload stores the empty
   table (this, words null) before any of the unit's pages is released or
   reused. */
void RseqInstall(const uint64_t* words, uint64_t q, uint64_t base);

/* The loader's step (LoadRawUnit): the table of the descriptor at desc
   (version 2 or 3, already checked for its magic), which must lie whole in
   the descriptor's read-only segment [ro_lo, ro_hi), with the version Q
   asks for. Installs it and returns nullptr, or returns why the unit is
   refused (the table is left empty). */
const char* RseqLoad(const void* desc, uint64_t text_start, uint64_t text_end, uint64_t ro_lo, uint64_t ro_hi);

/* RSEQ_SELFTEST's main thread and hooks (KRAKEN_RSEQ_MAIN_ENTRY,
   KRAKEN_RSEQ_TEST_IRQ, KRAKEN_RSEQ_TEST_PREEMPTED); empty in every other
   build. Here, so that the files that use them gain no line. */
#include "rseq_selftest_x64.h"

#endif  // KRAKEN_EFI_RSEQ_X64_H_
