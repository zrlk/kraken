/*
 * Kraken EFI stub, x86-64: the restartable sequences' table and its loader
 * (rseq_x64.h). Trusted: the interrupt entries rewind by what it
 * installs.
 */
#include "rseq_x64.h"

#include "gctab_x64.h"  // SccGcDesc
#include "ord_x64.h"    // OrdStore64

const uint64_t* gRseqWords = nullptr;
uint64_t gRseqBase = 0, gRseqLo = 0, gRseqHi = 0, gRseqN = 0;

const char* RseqCheck(const uint64_t* w, uint64_t q, uint64_t base, uint64_t text_lo, uint64_t text_hi) {
  const uint64_t span = text_hi - text_lo;
  uint64_t prev_commit = 0;
  for (uint64_t i = 0; i < q; ++i) {
    const uint64_t* e = w + i * kRseqEntryWords;
    // Offsets first, so that no sum below wraps. Every address is below text_hi, commit included: the compiler
    // places code after every commit (Scc/Emit/X64Func.lean, .Lscc_rc "after the commit store": a window's
    // publish, an allocation's header store and the rest of its class), so an emitted table never has a commit
    // at the text's end.
    for (int k = 0; k < 4; ++k) {
      if (e[k] >= ~uint64_t{0} - base || base + e[k] < text_lo || base + e[k] - text_lo >= span) {
        return "a window table entry lies outside its text";
      }
    }
    const uint64_t start = e[0], commit = e[1], restart = e[2], fail = e[3], kind = e[4];
    if (kind != kRseqKindWindow && kind != kRseqKindAlloc) return "a window table entry of an unknown kind";
    if (kind == kRseqKindWindow && !(restart < start && start < commit)) {
      return "a window table entry without restart < start < commit";
    }
    // An allocation block restarts at its start (Rseq.orderOk: restart == start), the one shape the compiler
    // emits and the one its maps are checked against (keysOutside: a block entry's map at the start only).
    if (kind == kRseqKindAlloc && !(restart == start && start < commit)) {
      return "an allocation block entry without restart == start < commit";
    }
    // A window's fail target lies outside [restart, commit]. An allocation block has none: its fail word is its
    // commit, as the compiler's format writes it (Scc/Cert/Maps.lean, Rseq.orderOk: fail == commit).
    if (kind == kRseqKindWindow && fail >= restart && fail <= commit) {
      return "a window table entry whose fail target is in [restart, commit]";
    }
    if (kind == kRseqKindAlloc && fail != commit) return "an allocation block entry whose fail word is not its commit";
    if (i > 0 && prev_commit > restart) return "its window table is not sorted, or two windows overlap (commit > next restart)";
    prev_commit = commit;
  }
  return nullptr;
}

void RseqInstall(const uint64_t* w, uint64_t q, uint64_t base) {
  OrdStore64(&gRseqHi, 0);
  OrdStore64(&gRseqLo, 0);
  OrdStore64(reinterpret_cast<uint64_t*>(&gRseqWords), reinterpret_cast<uint64_t>(w));
  OrdStore64(&gRseqBase, base);
  OrdStore64(&gRseqN, q);
  OrdStore64(&gRseqLo, q == 0 ? 0 : base + w[kRseqERestart]);
  OrdStore64(&gRseqHi, q == 0 ? 0 : base + w[(q - 1) * kRseqEntryWords + kRseqECommit]);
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
