// Kraken EFI stub, x86-64: the domain pairs' routines (dom_ord_x64.asm,
// NASM; each one's instructions and their SDM cites are there). DOMAINS
// images only. Each pair side is one routine: its locked write and the
// reads the pair needs after it.
#pragma once
#include <stdint.h>  // clang's own header

#include "domain_x64.h"   // DomRecord, kDomAlive
#include "runtime_x64.h"  // KRAKEN_SCC_ABI

extern "C" {
// Pushes name on the list at head, sibling := the old head.
KRAKEN_SCC_ABI void DomPushChild(uint64_t* head, uint64_t name, uint64_t* sibling);
// DomPushChild, then the quadword at hdr (newDomain's side, against a kill).
KRAKEN_SCC_ABI uint64_t DomPushChildTest(uint64_t* head, uint64_t name, uint64_t* sibling, const uint64_t* hdr);
// reserved(p): *r -> *r + n, then the re-test: 0 lost (*r := reserved(p)),
// 1 done, 2 done but over budget (the carve side of the K4 pair).
KRAKEN_SCC_ABI uint32_t DomReserveCommit(DomRecord* p, uint64_t* r, uint64_t n);
// *w += delta, then the re-test of r: 1 if over budget (the refill side).
// Both re-tests are DomOverBudget's, called after the locked write.
KRAKEN_SCC_ABI uint32_t DomAdmitAdd(const DomRecord* r, uint64_t* w, uint64_t delta);
// parent := name, then the chain from name: 0 all ALIVE, 1 one is not,
// 2 longer than bound + 1 (give 3b).
KRAKEN_SCC_ABI uint32_t DomGiveRetest(uint64_t* parent, uint64_t name, uint64_t bound);
// *starts += 1; the count after this add.
KRAKEN_SCC_ABI uint64_t DomCycleBeginStart(uint64_t* starts);
// LOCK CMPXCHG: 1 if *p was *expected and is now `now`, else 0 with
// *expected := *p.
KRAKEN_SCC_ABI uint32_t DomCas64(uint64_t* p, uint64_t* expected, uint64_t now);
// LOCK XADD: *p += delta; the old value.
KRAKEN_SCC_ABI uint64_t DomXadd64(uint64_t* p, uint64_t delta);
// One MOV store.
KRAKEN_SCC_ABI void DomStore64(uint64_t* p, uint64_t v);
// LOCK CMPXCHG on a doubleword, as DomCas64.
KRAKEN_SCC_ABI uint32_t DomCas32(uint32_t* p, uint32_t* expected, uint32_t now);
// *p |= bits by LOCK CMPXCHG; the old value.
KRAKEN_SCC_ABI uint64_t DomFetchOr64(uint64_t* p, uint64_t bits);
// *p &= mask by LOCK CMPXCHG; the old value.
KRAKEN_SCC_ABI uint64_t DomFetchAnd64(uint64_t* p, uint64_t mask);
// n quadwords from p := 0, one MOV store each, in address order.
KRAKEN_SCC_ABI void DomZero(void* p, uint64_t n);
// XCHG: *p := v; the old value.
KRAKEN_SCC_ABI uint64_t DomXchg64(uint64_t* p, uint64_t v);
// One 16-bit MOVZX load; one 16-bit MOV store.
KRAKEN_SCC_ABI uint64_t DomLoad16(const uint16_t* p);
KRAKEN_SCC_ABI void DomStore16(uint16_t* p, uint16_t v);
// 1 if r's brake sum + reserved > budget, else 0 (dom_alloc_x64.cc: DomBrakeSum, the one brake sum);
// DomReserveCommit and DomAdmitAdd call it after their locked write.
KRAKEN_SCC_ABI uint32_t DomOverBudget(const DomRecord* r);
#if (defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 6) || (defined(KRAKEN_K7B) && KRAKEN_K7B)
// LOCK CMPXCHG16B at p (16-aligned): 1 if the 16 bytes were (lo, hi) and are
// now (nlo, nhi), else 0. Only in DOM_SELFTEST=6 and K7B images.
KRAKEN_SCC_ABI uint32_t DomCas128(void* p, uint64_t lo, uint64_t hi, uint64_t nlo, uint64_t nhi);
#endif
}  // extern "C"

// The words dom_ord_x64.asm reads by offset, and the state it compares.
static_assert(__builtin_offsetof(DomRecord, hdr) == 0 && __builtin_offsetof(DomRecord, parent) == 16 &&
                  __builtin_offsetof(DomRecord, reserved) == 144,
              "dom_ord_x64.asm's REC_* offsets");
static_assert(sizeof(DomRecord::alloc) == 16 && alignof(DomRecord) >= 8, "alloc[0], alloc[1]: aligned quadwords");
static_assert(kDomAlive == 1, "dom_ord_x64.asm's DOM_ALIVE");
static_assert(sizeof(uint64_t) == 8 && sizeof(void*) == 8, "a name is a record's address");
