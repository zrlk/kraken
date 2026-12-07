// The cycle probes' report (TSC=1 for build.sh; untrusted, a timing build).
//
// `scc-be-x64 --be-tsc F` (Scc/Be/Tsc.lean) puts rdtsc probes around every
// call of F in a raw unit and writes the data symbol scc_tsc_data in the
// unit's .data: the magic "KRKNTSC1" as a little-endian word, the version 1,
// two records (fn: the calls of F; cal: an empty probe pair, the probes' own
// cost), then F's name in 32 bytes. A record is the start word, the count,
// the sum, the least, the largest and 64 log2 buckets (bucket b counts the
// differences d with bsr(d | 1) = b), all 64-bit words.
//
// LoadRawUnit records the unit's writable segment (TscNoteUnit, from the
// unit's program headers); at the unit's exit (scc_rt_exit_process)
// TscReport looks for the magic there, at
// 8-byte steps, and prints both records, the median from the buckets (as a
// range [2^b, 2^(b+1))), fn less the least of cal, and the TSC rate. Nothing
// is printed when the unit has no such symbol. Without TSC=1 none of this
// is compiled: build.sh defines the hooks' macro KRAKEN_TSC_HOOK empty, and
// with TSC=1 includes this header in every file (-include).
#pragma once
#include <stdint.h>

// b: the unit's ELF file; base: where its vaddr 0 is mapped.
void TscNoteUnit(const uint8_t* b, uint64_t base);
void TscReport();
