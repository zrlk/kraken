/*
 * Kraken EFI stub, x86-64: the restartable sequences' table and its loader
 * (rseq_x64.h). Trusted: the interrupt entries rewind by what it
 * installs.
 */
#include "rseq_x64.h"

#include "gctab_x64.h"  // SccGcDesc
#include "ord_x64.h"    // OrdStore64

RseqTable gRseqTab;
uint64_t gRseqLo = 0, gRseqHi = 0, gRseqN = 0;

const char* RseqCheck(const uint64_t* w, uint64_t q, uint64_t base, uint64_t text_lo, uint64_t text_hi) {
  if (q > kMaxRseq) return "its window table has more entries than the runtime holds (kMaxRseq)";
  const uint64_t span = text_hi - text_lo;
  uint64_t prev_commit = 0;
  for (uint64_t i = 0; i < q; ++i) {
    const uint64_t* e = w + i * kRseqEntryWords;
    // Offsets first, so that no sum below wraps.
    for (int k = 0; k < 4; ++k) {
      if (e[k] >= ~uint64_t{0} - base || base + e[k] < text_lo || base + e[k] - text_lo >= span) {
        return "a window table entry lies outside its text";
      }
    }
    const uint64_t start = e[0], commit = e[1], restart = e[2], fail = e[3], kind = e[4];
    if (kind == kRseqKindAlloc) return "an allocation block entry in its window table (not before RS-1)";
    if (kind != kRseqKindWindow) return "a window table entry of an unknown kind";
    if (!(restart < start && start < commit)) return "a window table entry without restart < start < commit";
    if (fail >= restart && fail <= commit) return "a window table entry whose fail target is in [restart, commit]";
    if (i > 0 && prev_commit > restart) return "its window table is not sorted, or two windows overlap (commit > next restart)";
    prev_commit = commit;
  }
  return nullptr;
}

void RseqInstall(const uint64_t* w, uint64_t q, uint64_t base) {
  for (uint64_t i = 0; i < q; ++i) {
    const uint64_t* e = w + i * kRseqEntryWords;
    gRseqTab.start[i] = base + e[0];
    gRseqTab.commit[i] = base + e[1];
    gRseqTab.restart[i] = base + e[2];
    gRseqTab.fail[i] = base + e[3];
    gRseqTab.kind[i] = e[4];
  }
  OrdStore64(&gRseqN, q);
  OrdStore64(&gRseqHi, q == 0 ? 0 : gRseqTab.commit[q - 1]);
  OrdStore64(&gRseqLo, q == 0 ? 0 : gRseqTab.restart[0]);
}

const char* RseqLoad(const void* desc_v, uint64_t text_start, uint64_t text_end, uint64_t ro_lo, uint64_t ro_hi) {
  // Empty first, so that a refused load leaves no table (rseq_x64.h), not
  // an earlier unit's.
  RseqInstall(nullptr, 0, 0);
  const SccGcDesc* desc = static_cast<const SccGcDesc*>(desc_v);
  const uint64_t t = reinterpret_cast<uint64_t>(&desc->rseq) + static_cast<uint64_t>(desc->rseq);
  if (t % 8 != 0 || t < ro_lo || t >= ro_hi || ro_hi - t < 8) {
    return "its window table is not in its GC descriptor's read-only segment";
  }
  const uint64_t* words = reinterpret_cast<const uint64_t*>(t);
  const uint64_t q = words[0];
  if (q > kMaxRseq) return "its window table has more entries than the runtime holds (kMaxRseq)";
  if ((ro_hi - t - 8) / (8 * kRseqEntryWords) < q) {
    return "its window table is not in its GC descriptor's read-only segment";
  }
  if ((desc->version == kSccGcDescVersionRseq) != (q != 0)) {
    return "its GC descriptor's version does not match its window table (3 iff it has windows)";
  }
  if (const char* why = RseqCheck(words + 1, q, text_start, text_start, text_end)) return why;
  RseqInstall(words + 1, q, text_start);
  return nullptr;
}
