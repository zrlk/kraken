/*
 * Kraken EFI stub, x86-64: HEAP_SELFTEST=1 (build.sh), the heap's self-test
 * (heap_x64.h), for qemu_smoke.py --heap-test.
 * A test build only; not trusted.
 *
 * - Entries: before S is mapped, S's PDPT entries (all of S's slots) must be 0
 *   (so Map2MPage never meets a 1 GiB leaf there); then
 *   a hash H of S's PD leaves (the 2 MiB entries of the mapped part, and the
 *   zero entries after them in S's last slot), S's PDPT entries and the PML4
 *   entry of S's slot in all 8 colour copies, taken at setup, again after
 *   WakeupAPs and again at the unit's end: all three equal (the accessed and
 *   dirty bits, which the processor sets, masked).
 * - Region row: every space classified (S used = allocating, the rest of the
 *   mapped part free-zeroed, the unmapped tail unmapped, L unbound, outside
 *   both unmapped); IsHeap true exactly on the used part; a coloured address
 *   classified as its uncoloured one; L and S each whole slots; the next bump
 *   address past L.
 * - Refusal row: HeapMapArgsOk refuses a misaligned VA, a misaligned PA, a VA
 *   below S, and a VA past the mapped part, before any Map2MPage call.
 * - HEAP_NEG=heap_remap: after the setup hash, remap S's first 2 MiB page to
 *   another frame (a second Map2MPage site, as an errant writer would be):
 *   the entries check must FAIL (and the writer-site gate must refuse the tree).
 */
#include "heap_x64.h"

#include "debug.h"
#include "windows_x64.h"  // kColourShift
#include "x64.h"          // readcr3
#include "x64_mmu.h"      // pt4e, pt3e, pt2e, GetRootPageTable, AllocateVirtualAddress
#if defined(KRAKEN_HEAP_NEG_heap_remap)
#include "x64_mmu.h"  // Map2MPage, AllocatePages (the errant remap)
#endif

namespace {

uint64_t gPdptNonZeroBefore = ~uint64_t{0};
uint64_t gHashSetup = 0, gHashWake = 0;
bool gWakeTaken = false;

// The accessed (5) and dirty (6) bits are the processor's to set on any use
// (SDM 4.8); a remap changes the address or the flags, never only these.
constexpr uint64_t kHwBits = (uint64_t{1} << 5) | (uint64_t{1} << 6);
constexpr uint64_t kFnvOffset = 0xcbf29ce484222325ULL, kFnvPrime = 0x100000001b3ULL;
uint64_t Mix(uint64_t h, uint64_t v) {
  v &= ~kHwBits;
  for (int i = 0; i < 8; ++i) h = (h ^ ((v >> (8 * i)) & 0xff)) * kFnvPrime;
  return h;
}

// The tables walked from CR3 through the identity map (InitMMU), without
// allocating anything.
pt3e* PdptOf(uint64_t va) {
  pt4e* pt4 = GetRootPageTable();
  uint64_t e = pt4[(va >> 39) & 0x1ff].raw;
  return (e & 1) ? reinterpret_cast<pt3e*>(pt4[(va >> 39) & 0x1ff].ptr_shr_12 << 12) : nullptr;
}

uint64_t HashS() {
  uint64_t h = kFnvOffset;
  const uint64_t base = HeapSBase(), bytes = HeapSBytes();
  pt4e* pt4 = GetRootPageTable();
  for (uint64_t c = 0; c < kColours; ++c) h = Mix(h, pt4[((base >> 39) & 0x1f) + 32 * c].raw);
  pt3e* pt3 = PdptOf(base);
  if (pt3 == nullptr) return Mix(h, 0xdead);
  for (uint64_t va = base; va < base + bytes; va += kHeapSlotBytes) {
    uint64_t e3 = pt3[(va >> 30) & 0x1ff].raw;
    h = Mix(h, e3);
    if ((e3 & 1) == 0 || (e3 & (1ULL << 7)) != 0) continue;
    const uint64_t* pd = reinterpret_cast<const uint64_t*>(pt3[(va >> 30) & 0x1ff].ptr_shr_12 << 12);
    for (uint64_t i = 0; i < 512; ++i) h = Mix(h, pd[i]);
  }
  return h;
}

void Line(const char* what, bool ok) {
  DisplayString("heap test: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
}

}  // namespace

void HeapSelfTestPreMap(uint64_t s_base, uint64_t s_bytes) {
  gPdptNonZeroBefore = 0;
  pt3e* pt3 = PdptOf(s_base);
  if (pt3 == nullptr) return;  // no PDPT yet: every entry is (implicitly) 0
  for (uint64_t va = s_base; va < s_base + s_bytes; va += kHeapSlotBytes) {
    if (pt3[(va >> 30) & 0x1ff].raw != 0) ++gPdptNonZeroBefore;
  }
}

void HeapSelfTestSetupDone() {
  gHashSetup = HashS();
#if defined(KRAKEN_HEAP_NEG_heap_remap)
  // The errant writer: S's first page to a fresh frame, after the hash.
  uint64_t pa = (AllocatePages(1023) + (kHeapPageBytes - 1)) & ~(kHeapPageBytes - 1);
  Map2MPage(HeapSBase(), pa, PageType::kWriteBack, /*remap_ok=*/true);
#endif
}

void HeapSelfTestAfterWakeup() {
  gHashWake = HashS();
  gWakeTaken = true;
}

void HeapSelfTestEnd() {
  const uint64_t hash_end = HashS();
  const uint64_t s = HeapSBase(), sb = HeapSBytes(), m = HeapMappedBytes(), l = HeapLBase(), lb = HeapLBytes();
  const uint64_t used = uint64_t{KRAKEN_HEAP_MB} << 20;
  DisplayString("heap test: S ");
  DisplayUint64(s);
  DisplayString(" + ");
  DisplayUint64(sb);
  DisplayString(", mapped ");
  DisplayUint64(m);
  DisplayString(", L ");
  DisplayUint64(l);
  DisplayString(" + ");
  DisplayUint64(lb);
  DisplayString(", hashes ");
  DisplayUint64(gHashSetup);
  DisplayString(" ");
  DisplayUint64(gHashWake);
  DisplayString(" ");
  DisplayUint64(hash_end);
  DisplayString("\n");
  Line("S's PDPT entries 0 before setup", gPdptNonZeroBefore == 0);
  Line("no page refused at setup", HeapMapRefused() == 0);
  Line("S's entries unchanged after WakeupAPs", gWakeTaken && gHashWake == gHashSetup);
  Line("S's entries unchanged at the unit's end", hash_end == gHashSetup);
  Line("S and L whole 1 GiB slots, adjacent",
       s % kHeapSlotBytes == 0 && sb % kHeapSlotBytes == 0 && lb == sb && l == s + sb && m <= sb && m >= used &&
           m - used < kHeapPageBytes);
  Line("the next bump address past L", AllocateVirtualAddress(0) >= l + lb);
  bool cls = HeapRegionState(s) == kRegAllocating && HeapRegionState(s + used - 1) == kRegAllocating &&
             (m == used || (HeapRegionState(s + used) == kRegFreeZeroed && HeapRegionState(s + m - 1) == kRegFreeZeroed)) &&
             HeapRegionState(s + m) == kRegUnmapped && HeapRegionState(s + sb - 1) == kRegUnmapped &&
             HeapRegionState(l) == kRegLosUnbound && HeapRegionState(l + lb - 1) == kRegLosUnbound &&
             HeapRegionState(s - 1) == kRegUnmapped && HeapRegionState(l + lb) == kRegUnmapped;
  Line("every space classified", cls);
  Line("IsHeap exactly on the used part",
       IsHeap(s) && IsHeap(s + used - 1) && !IsHeap(s + used) && !IsHeap(s - 1) && !IsHeap(l) && !IsHeap(l + lb - 1));
  Line("a coloured address classified as its uncoloured one",
       HeapRegionState(s | (uint64_t{5} << kColourShift)) == kRegAllocating &&
           HeapRegionState(l | (uint64_t{7} << kColourShift)) == kRegLosUnbound);
  Line("map checks refuse misaligned, below S and past the mapped part",
       HeapMapArgsOk(s, kHeapPageBytes) && !HeapMapArgsOk(s + 4096, kHeapPageBytes) &&
           !HeapMapArgsOk(s, kHeapPageBytes + 4096) && !HeapMapArgsOk(s - kHeapPageBytes, kHeapPageBytes) &&
           !HeapMapArgsOk(s + m, kHeapPageBytes));
}
