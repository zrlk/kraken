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
 * [R, C]; an interrupt whose rip is in [S, C) resumes at R.
 *
 * What the runtime keeps. One unit, one table (gRseqTab), absolute
 * addresses, sorted, at most kMaxRseq entries; gRseqLo = restart_0 and
 * gRseqHi = commit_last (both 0 when N = 0), the fast path's span. It is
 * written on the BSP by the loader before any unit thread exists and before
 * the APs start (MapRuntimeStartImage), and is read-only after; the APs are
 * ordered after it by the SMP barrier (smp_x64.cc, gSmpGo). Struct of
 * arrays, so that the assembler's bisect reads restart[i] with one scaled
 * index: RSEQ_T_* in entry.asm are these offsets (RSEQ_SELFTEST's layout
 * line checks them).
 *
 * Until the table format is approved, a version 3 descriptor (a non-empty table) is
 * accepted only in RSEQ_SELFTEST images (build.sh); every other image
 * refuses it, as before.
 */
#ifndef KRAKEN_EFI_RSEQ_X64_H_
#define KRAKEN_EFI_RSEQ_X64_H_

#include <stdint.h>  // clang's own header

constexpr uint64_t kMaxRseq = 256;
constexpr uint64_t kRseqKindWindow = 0;
constexpr uint64_t kRseqKindAlloc = 1;
constexpr uint64_t kRseqEntryWords = 5;  // start, commit, restart, fail, kind
/* The descriptor version of a unit with windows (gctab_x64.h has 2). */
constexpr uint64_t kSccGcDescVersionRseq = 3;
/* The fallback pass's timer vector (entry.asm, RSEQ_FB_VECTOR), class 15,
   above every device vector (irq_x64.h); its IDT entry (stub_x64.cc). */
constexpr uint32_t kRseqFbVector = 0xF0;
extern "C" uint64_t RseqFbEntry;  // entry.asm
#if defined(KRAKEN_RSEQ_SELFTEST) && KRAKEN_RSEQ_SELFTEST
constexpr bool kRseqAcceptV3 = true;
#else
constexpr bool kRseqAcceptV3 = false;
#endif

struct RseqTable {
  uint64_t restart[kMaxRseq];
  uint64_t start[kMaxRseq];
  uint64_t commit[kMaxRseq];
  uint64_t fail[kMaxRseq];
  uint64_t kind[kMaxRseq];
};
extern "C" RseqTable gRseqTab;
extern "C" uint64_t gRseqLo, gRseqHi, gRseqN;

/* Whether the loader and the GC reader accept descriptor version v. */
inline bool RseqDescVersionOk(uint64_t v) { return v == 2 || (kRseqAcceptV3 && v == kSccGcDescVersionRseq); }

/* Checks the q entries at words (kRseqEntryWords each, offsets from base)
   against the shape rules: restart < start < commit, fail not in
   [restart, commit], every address in [text_lo, text_hi), kind 0 (kind 1,
   an allocation block, is refused until RS-1), sorted with
   commit_i <= restart_{i+1}, q <= kMaxRseq. Returns nullptr, or why not. */
const char* RseqCheck(const uint64_t* words, uint64_t q, uint64_t base, uint64_t text_lo, uint64_t text_hi);

/* Copies checked entries into gRseqTab and sets gRseqN, gRseqHi, gRseqLo,
   in that order, each with OrdStore64 (the self-test installs a table while
   the APs run; their entries read gRseqLo first). */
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
