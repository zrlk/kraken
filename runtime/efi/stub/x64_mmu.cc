/*
 * x86-64 paging for the Kraken EFI stub (see x64_mmu.h).
 */
#include "x64_mmu.h"

#include <efi.h>

#include "debug.h"
#include "stub.h"  // memset
#include "windows_x64.h"  // AllocateStackWindow
#include "ord_x64.h"  // CasTry64, OrdLoad64, SpinRelease64, IrqSaveCli, IrqRestore: the MMU lock; PteStore, ZeroPages, PteFillLink
#include "smp_ord_x64.h"  // Cas64, Xadd64: the bump cursor and the busy count
#include "page_alloc_x64.h"  // PageAllocForUnit, PagesAvailableForUnit, PageFree: the unit windows' tables

namespace {
uint64_t gFreeVirtualAddress = 0;
uint64_t gAllocBase = 0;
// The first byte of that block (InitMMU): gAllocBase only grows from it.
uint64_t gAllocStart = 0;
// One past the last byte of the block AllocatePages takes pages from.
uint64_t gAllocLimit = 0;
// One past the highest physical address in the EFI memory map (InitMMU).
uint64_t gPhysicalTop = 0;
// Set by MirrorLowerHalf; no mapping is made before.
bool gLowerHalfMirrored = false;
// The upper half's bump allocator (AllocateUpperVirtualAddress), from the
// first canonical address with bit 47 set (PML4 entry 256).
constexpr uint64_t kUpperHalfStart = 0xFFFF800000000000ULL;
uint64_t gFreeUpperVirtualAddress = kUpperHalfStart;
// The memory map InitMMU last saw (the one ExitBootServices accepted), for
// CheckMtrrs. The buffer is loader data, which the stub never reuses.
EFI_MEMORY_DESCRIPTOR* gMemoryMap = nullptr;
UINTN gMemoryMapSize = 0;
UINTN gDescriptorSize = 0;
}  // anonymous namespace

uint64_t gApBootstrapAddress = 0;

EFI_STATUS InitMMU(EFI_MEMORY_DESCRIPTOR* map, UINTN memory_map_size, UINTN descriptor_size, uint64_t bootstrap_length) {
  // We can reclaim more of this later, but just find the biggest block for now.
  uint64_t total_size = 0;
  uint64_t largest_block_start = 0;
  uint64_t largest_block_size = 0;
  uint64_t largest_low_block_start = 0;
  uint64_t largest_low_block_size = 0;
  gPhysicalTop = 0;
  gMemoryMap = map;
  gMemoryMapSize = memory_map_size;
  gDescriptorSize = descriptor_size;

  // PrintString("EFI memory map\n");
  // PrintString("Type PhysicalStart VirtualStart NumberOfPages Attribute\n");
  char* memory_descriptor_raw = (char*)map;
  char* memory_descriptor_limit = memory_descriptor_raw + memory_map_size;
  for (; memory_descriptor_raw < memory_descriptor_limit;
       memory_descriptor_raw += descriptor_size) {
    EFI_MEMORY_DESCRIPTOR* md = (EFI_MEMORY_DESCRIPTOR*)memory_descriptor_raw;
#if 0
    PrintUint64(md->Type);
    PrintString(" ");
    PrintUint64(md->PhysicalStart);
    PrintString(" ");
    PrintUint64(md->VirtualStart);
    PrintString(" ");
    PrintUint64(md->NumberOfPages);
    PrintString(" ");
    PrintUint64(md->Attribute);
    PrintString("\n");
#endif
    if (md->PhysicalStart == 0) {
      if (md->Type != EfiConventionalMemory &&
          md->Type != EfiBootServicesCode) {
        PANIC("Physical memory block starting at 0 was not type 7 or 3 (EfiConventionalMemory/EfiBootServicesCode)");
        return EFI_INVALID_PARAMETER;
      }
      if (md->NumberOfPages < bootstrap_length / 4096 + 1) {
        PANIC("Physical memory block starting at 0 was not large enough to copy AP bootstrap");
        return EFI_INVALID_PARAMETER;
      }
    }
    total_size += md->NumberOfPages * 4096;
    if (md->NumberOfPages > largest_block_size &&
        md->Type == EfiConventionalMemory) {
      largest_block_size = md->NumberOfPages;
      largest_block_start = md->PhysicalStart;
    }
    if (md->NumberOfPages > largest_low_block_size &&
        md->Type == EfiConventionalMemory &&
        md->PhysicalStart < 0x100000000UL) {
      largest_low_block_size = md->NumberOfPages;
      largest_low_block_start = md->PhysicalStart;
    }
    if (md->Type == EfiConventionalMemory && md->PhysicalStart <= 0x8000 &&
        md->PhysicalStart + md->NumberOfPages * 4096 >=
            bootstrap_length + 0x8000) {
      gApBootstrapAddress = 0x8000;
    }
    gFreeVirtualAddress = md->PhysicalStart + md->NumberOfPages * 0x1000;
    if (gFreeVirtualAddress > gPhysicalTop) gPhysicalTop = gFreeVirtualAddress;
  }

  if (gApBootstrapAddress == 0) {
    PANIC("Could not find a conventional block around 0x8000 long enough to fit the AP bootstrap.");
    return EFI_INVALID_PARAMETER;
  }

  DisplayString("Total memory size ");
  DisplayUint64(total_size);
  DisplayString(" largest block start ");
  DisplayUint64(largest_block_start);
  DisplayString(" largest block size ");
  DisplayUint64(largest_block_size);
  DisplayString(" largest low block start ");
  DisplayUint64(largest_low_block_start);
  DisplayString(" largest low block size ");
  DisplayUint64(largest_low_block_size);

  DisplayString("\n");

  // With frames (frame_alloc_x64.h): AllocatePages keeps a computed part of the
  // largest LOW (< 4 GiB) conventional block; the rest of RAM is 2 MiB frames.
  // Before frames it took the largest block overall, whole (a behaviour change,
  // printed below). What the bump still holds is what must exist before the
  // frames, or be low, and none of it grows with the CPU count: the heap's S and
  // each CPU's stacks and tables come from frames (heap_x64.h, HeapSetup;
  // stub_x64.cc, BootCarvePages), and so do the collector's side maps in an image
  // that has them (sidemap_x64.h). The need: the device-memory pool (DEVMEM_POOL_MB;
  // below 2^39, so low memory serves), HEAP_MB / 32 in an image without side maps
  // (KRAKEN_BUMP_HEAP_TERM; none with them), and kBumpFixedBytes for page tables,
  // descriptor tables, DMAR tables, the frame and page allocators' bitmaps, the
  // heap's region table, the raw unit's writable pages and the start block (measured:
  // 4.1 MiB used in all at 4 and at 16 CPUs with 256 MiB of RAM, HEAP_MB 64 and
  // DEVMEM_POOL_MB 4; 8.1 MiB in the HEAP_SELFTEST image). The cap is the need plus
  // kBumpFixedBytes again; a low block smaller than the cap but at least the need is
  // used whole (said); one smaller than the need refuses to boot with the numbers.
  constexpr uint64_t kMiB = uint64_t{1} << 20;
  constexpr uint64_t kBumpFixedBytes = 8 * kMiB;
  KRAKEN_BUMP_CONST uint64_t kBumpNeedBytes = uint64_t{KRAKEN_DEVMEM_POOL_MB} * kMiB +  // the heap term: sidemap_x64.h
                                      KRAKEN_BUMP_HEAP_TERM(kMiB) + kBumpFixedBytes KRAKEN_BUMP_COLLECTOR_ADD;
  KRAKEN_BUMP_CONST uint64_t kBumpCapBytes = kBumpNeedBytes + kBumpFixedBytes;
  uint64_t low_bytes = largest_low_block_size * 4096;
  if (largest_low_block_start + low_bytes > 0x100000000ULL) {
    low_bytes = 0x100000000ULL - largest_low_block_start;
  }
  if (low_bytes < kBumpNeedBytes) {
    DisplayString("bump: largest low block ");
    DisplayUint64(largest_low_block_start);
    DisplayString(" has ");
    DisplayUint64(low_bytes);
    DisplayString(" bytes; the bump needs ");
    DisplayUint64(kBumpNeedBytes);
    DisplayString("\n");
    PANIC("the largest conventional block below 4 GiB is smaller than the bump's need");
  }
  uint64_t bump_bytes = low_bytes < kBumpCapBytes ? low_bytes : kBumpCapBytes;
  gAllocBase = largest_low_block_start;
  gAllocStart = largest_low_block_start;
  gAllocLimit = largest_low_block_start + bump_bytes;
  DisplayString("bump: low block ");
  DisplayUint64(largest_low_block_start);
  DisplayString(", cap ");
  DisplayUint64(kBumpCapBytes);
  DisplayString(bump_bytes < kBumpCapBytes ? " (clipped to the block)" : "");
  DisplayString(", taken ");
  DisplayUint64(gAllocStart);
  DisplayString("-");
  DisplayUint64(gAllocLimit);
  DisplayString(" (was: the largest block, ");
  DisplayUint64(largest_block_start);
  DisplayString(")\n");
  gFreeVirtualAddress = kLowerBumpStart;
  // The firmware identity-maps physical memory, so the unit window
  // (windows_x64.h) must lie above all of it.
  if (gPhysicalTop > kUnitWindowBase) PANIC("physical memory reaches the unit window");

  return EFI_SUCCESS;
}

namespace {
// No busy count: AllocatePages, Map4kPage, Unmap4kPage and the bump's
// table takes once raised one word every CPU wrote (two locked adds per
// call) for PageAllocatorBusy, which nothing read. None of them is
// reentrant: no fault handler maps pages, since stacks are committed by
// the check (stack_x64.h). The mutual exclusion of page-table changes is
// gMmuLock (below); the bump's takes are a Cas64.
// These lines stand in for the count's, so that no PANIC line below moves.
//
//

// The page-table lock. Every change to the page tables (a new table at
// any level, a split large page, a leaf written or cleared) is made under
// it, with interrupts masked on the CPU that holds it, so that two CPUs
// never both find an entry empty and each install their own table (one of
// the two tables, and the mappings made through it, would be lost), and so
// that a thread of kernel code preempted at an interrupt's end never holds
// it. It is a leaf lock: nothing done under it takes another lock
// (AllocatePages moves its cursor by compare-and-swap), so it may be taken
// under gSlotLock or the stack pool's lock, never the other way round.
// It is not reentrant; only the public mapping functions take it, and the
// internal helpers (Pdpt, SplitLargePage, Leaf4kEntry) check that it is
// held. The walks that only read (IsMapped4k, PhysicalAddressForVirtual-
// Address) do not take it: an entry is one aligned 64-bit store and a new
// table is filled before its entry is written, so a reader sees the old or
// the new translation, and the trap path may read while a mapping is made.
// PAGE_SELFTEST=3 is the negative control of the page self-test's mapping
// step: the lock only masks interrupts and excludes nothing.
#if defined(KRAKEN_PAGE_SELFTEST) && KRAKEN_PAGE_SELFTEST == 3
constexpr bool kMmuNoLock = true;
#else
constexpr bool kMmuNoLock = false;
#endif
// The lock word: 0 when free, else its holder's token, MmuOwner(). The
// token is the CPU's GS base plus one: each CPU's own record once
// CpuEntryPoint has set it, and before that (boot, when only the BSP runs)
// the firmware's value, so it is nonzero and unique among the CPUs that
// can be running. Read with RDMSR, not through %gs, which is not set up
// yet at boot; cheap next to the CR0 writes of every change.
uint64_t gMmuLock = 0;
uint64_t MmuOwner() { return rdmsr(kGsBaseMSR) + 1; }
struct MmuLock {
  // The instructions are ord_x64.asm's: CLI; LOCK CMPXCHG 0 -> token; MOV 0.
  MmuLock() : rflags(IrqSaveCli()) {
    if (kMmuNoLock) return;
    const uint64_t me = MmuOwner();
    for (;;) {
      uint64_t was = CasTry64(&gMmuLock, me);
      if (was == 0) break;
      if (was == me) PANIC("MmuLock: taken again by its holder (not reentrant)");
      while (OrdLoad64(&gMmuLock) != 0) __builtin_ia32_pause();
    }
  }
  ~MmuLock() {
    if (!kMmuNoLock) SpinRelease64(&gMmuLock);
    IrqRestore(rflags);
  }
  MmuLock(const MmuLock&) = delete;
  MmuLock& operator=(const MmuLock&) = delete;
  uint64_t rflags;
};
// For the helpers' check: this CPU holds the lock. (PANIC takes a string
// literal, so a macro.)
#define ASSERT_MMU_LOCKED(who)                                                      \
  do {                                                                              \
    if (!kMmuNoLock && OrdLoad64(&gMmuLock) != MmuOwner()) {                       \
      PANIC(who);                                                                   \
    }                                                                               \
  } while (0)
}  // anonymous namespace

void PageBlockBounds(uint64_t* lo, uint64_t* hi) {
  *lo = gAllocStart;
  *hi = gAllocLimit;
}

uint64_t BumpPagesLeft() {
  return (gAllocLimit - OrdLoad64(&gAllocBase)) / 0x1000;
}

void BumpReport() {
  uint64_t base = OrdLoad64(&gAllocBase);
  DisplayString("bump: block ");
  DisplayUint64(gAllocStart);
  DisplayString("-");
  DisplayUint64(gAllocLimit);
  DisplayString(", used ");
  DisplayUint64((base - gAllocStart) / 0x1000);
  DisplayString(" pages, left ");
  DisplayUint64((gAllocLimit - base) / 0x1000);
  DisplayString(" pages\n");
}

uint64_t RamBytes() {
  uint64_t pages = 0;
  for (UINTN off = 0; gMemoryMap != nullptr && off + gDescriptorSize <= gMemoryMapSize;
       off += gDescriptorSize) {
    auto* md = reinterpret_cast<EFI_MEMORY_DESCRIPTOR*>(reinterpret_cast<uint8_t*>(gMemoryMap) + off);
    switch (md->Type) {
      case EfiLoaderCode: case EfiLoaderData: case EfiBootServicesCode: case EfiBootServicesData:
      case EfiRuntimeServicesCode: case EfiRuntimeServicesData: case EfiConventionalMemory:
      case EfiACPIReclaimMemory: case EfiACPIMemoryNVS:
        pages += md->NumberOfPages;
        break;
      default:
        break;
    }
  }
  return pages * 0x1000;
}

// (PageAllocatorBusy, removed with the count: it had no caller.)

uint64_t AllocatePages(uint64_t pages) {
  // (no busy count: removed, above)
  // The block InitMMU chose is all there is: past it lies memory the
  // firmware or someone else owns.
  // The cursor moves by compare-and-swap: PageAlloc (page_alloc_x64.cc)
  // calls this outside any lock, on any CPU.
  uint64_t allocated_base = OrdLoad64(&gAllocBase);
  for (;;) {
    if (pages > (gAllocLimit - allocated_base) / 0x1000) {
      PANIC("AllocatePages: the block of free memory is exhausted");
    }
    uint64_t seen = Cas64(&gAllocBase, allocated_base, allocated_base + pages * 0x1000);
    if (seen == allocated_base) break;
    allocated_base = seen;
  }
  char* bp = (char*)allocated_base;
  ZeroPages(bp, pages);  // plain stores (ord_x64.asm), before any entry names it
  // LOAD_BEARING_PRINT(SV(allocated_base));
  return allocated_base;
}

// The end of what AllocateVirtualAddress may hand out: shared memory stays
// below 2^44 - 4096, clear of the colour aliases and of the page below their
// boundary (start.h, "Placement").
constexpr uint64_t kLowerBumpEnd = (1ULL << 44) - 0x1000;  // 44: kColourShift, below

bool LowerBumpFits(uint64_t from, uint64_t bytes) {
  return from <= kLowerBumpEnd && bytes <= kLowerBumpEnd - from;
}

uint64_t AllocateVirtualAddress(uint64_t pages) {
  auto base = gFreeVirtualAddress;
  if (pages > (1ULL << 52) / 0x1000 || !LowerBumpFits(base, pages * 0x1000)) {
    PANIC("AllocateVirtualAddress: past 2^44 - 4096, where shared memory must end");
  }
  gFreeVirtualAddress += pages * 0x1000;
  return base;
}

uint64_t AllocateUpperVirtualAddress(uint64_t pages) {
  auto base = gFreeUpperVirtualAddress;
  gFreeUpperVirtualAddress += pages * 0x1000;
  // Stays within the first upper-half PML4 entry's 512 GiB.
  if (gFreeUpperVirtualAddress - kUpperHalfStart > (1ULL << 39)) {
    PANIC("AllocateUpperVirtualAddress: out of upper-half addresses");
  }
  return base;
}

namespace {
// The lower-half bump allocator only grows up from here, so it never hands
// out an address of the unit window.
static_assert(kUnitWindowBase + kUnitWindowBytes <= kLowerBumpStart);
uint64_t gFreeStackWindow = 0;  // bytes of the stack window handed out
// The upper-half bump allocator's range (PML4 entry 256) must not reach
// the windows.
static_assert(kUpperHalfStart + (1ULL << 39) <= kPoolWindowBase);
}  // anonymous namespace

uint64_t gStackWindowBase = 0, gStackWindowBytes = 0;  // windows_x64.h

void SetStackWindow(uint64_t base, uint64_t bytes) {
  if (gStackWindowBase != 0) PANIC("SetStackWindow: twice");
  gStackWindowBase = base;
  gStackWindowBytes = bytes;
}

uint64_t AllocateStackWindow(uint64_t pages) {
  if (gStackWindowBase == 0 || pages > (gStackWindowBytes - gFreeStackWindow) / 0x1000) {
    PANIC("AllocateStackWindow: the stack window is full");
  }
  const uint64_t base = gStackWindowBase + gFreeStackWindow;
  gFreeStackWindow += pages * 0x1000;
  return base;
}

uint64_t Allocate2MVirtualAddress(uint64_t pages) {
  if ((gFreeVirtualAddress % 0x200000) != 0) {
    gFreeVirtualAddress += (0x200000 - (gFreeVirtualAddress % 0x200000));
  }
  auto base = gFreeVirtualAddress;
  if (pages > (1ULL << 52) / 0x200000 || !LowerBumpFits(base, pages * 0x200000)) {
    PANIC("Allocate2MVirtualAddress: past 2^44 - 4096, where shared memory must end");
  }
  gFreeVirtualAddress += pages * 0x200000;
  return base;
}

void LowerBumpSelfTest() {
  // The bound's edges, without moving the allocator.
  bool ok = LowerBumpFits(kLowerBumpStart, 0x1000) &&
            LowerBumpFits(kLowerBumpEnd - 0x1000, 0x1000) &&
            !LowerBumpFits(kLowerBumpEnd - 0x1000, 0x2000) &&
            !LowerBumpFits(kLowerBumpEnd, 0x1000) &&
            !LowerBumpFits(1ULL << 44, 0) &&
            LowerBumpFits(gFreeVirtualAddress, 0);
  DisplayString("lower half: bump allocator at ");
  DisplayUint64(gFreeVirtualAddress);
  DisplayString(", bounded by ");
  DisplayUint64(kLowerBumpEnd);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
}

// k2M, k1G, kPageSizeBit, kLargePagePat and kAddressMask: x64_mmu.h
// (shared with mtrr_ram_x64.cc).
//
//
//
//
//
//

/* ----------------------------------------------------------------------
 * The mirrored lower half
 *
 * Heap references carry a colour in bits 46:44. The lower half of the
 * address space (bit 47 clear) is mirrored with period 2^44, so that the
 * 8 colourings a | c << 44 (c = 0..7) of a lower-half address a < 2^44
 * are the same memory. The PML4 index is VA[47:39], so bits 46:44 are its
 * bits 7:5, and the period is 32 entries: entry i + 32c equals entry i for
 * every i < 32 and c = 0..7. All eight copies point at the same PDPT, so
 * the levels below are shared and need nothing more. The upper half (bit
 * 47 set) is not mirrored and never carries colour; start.h says what
 * lives in which half.
 *
 * The invariant: after MirrorLowerHalf, PML4 entries 0..255 are written
 * only through SetLowerPml4e (from Pdpt: Map2MPage, Map4kPage, PrebuildLowerTables), and
 * nothing maps a lower-half address at or above 2^44 (Pdpt refuses one).
 *
 * TLBs: the processor caches translations per page number of the linear
 * address (Intel SDM vol. 3A, 5.10.2.3), and INVLPG invalidates only the
 * TLB entries for its operand's page number (and every paging-structure
 * cache entry; 5.10.4.1). So when a present lower-half entry changes,
 * FlushPage invalidates the page in all 8 aliases. A new mapping (P from
 * 0 to 1) needs no invalidation: no TLB or paging-structure cache entry
 * is created from an entry whose P flag is 0 (5.10.4.3).
 * -------------------------------------------------------------------- */
constexpr uint64_t kMirrorPeriod = 32;       // PML4 entries per 2^44 bytes
constexpr uint64_t kLowerPml4Entries = 256;  // bit 47 clear
constexpr uint64_t kPresentBit = 1;
// The accessed flag, which the processor sets in each entry it walks
// through (SDM vol. 3A, 5.8): the 8 copies of an entry may differ in it.
constexpr uint64_t kAccessedBit = 1ULL << 5;

// Whether two PML4 entries are copies, the accessed flag aside.
static bool SameEntry(uint64_t a, uint64_t b) {
  return (a & ~kAccessedBit) == (b & ~kAccessedBit);
}

static uint64_t Pml4Index(uint64_t virtual_address) {
  return (virtual_address >> (uint64_t)(12 + 9 * 3)) & 0x1FFULL;
}

static bool IsLowerHalf(uint64_t virtual_address) {
  return (virtual_address >> 47) == 0;
}

bool Pml4EntryEmpty(uint64_t virtual_address) {
  return GetRootPageTable()[Pml4Index(virtual_address)].raw == 0;
}

// The one writer of lower-half PML4 entries: entry i (i < 32) and its 7
// copies i + 32c. Only the PML4 needs the fan-out: the 8 copies point at
// one PDPT, so the PDPTs, page directories and page tables below are shared
// by all 8 aliases and are written once.
static void SetLowerPml4e(pt4e* pt4, uint64_t i, uint64_t e) {
  if (i >= kMirrorPeriod) PANIC("SetLowerPml4e: not an entry below 2^44");
  for (uint64_t c = 0; c < kColours; ++c) PteStore(&pt4[i + kMirrorPeriod * c].raw, e);
}

// The PDPT that maps virtual_address, from its PML4 entry; a missing one
// gets a fresh zeroed page (or a PANIC if no_alloc). The caller has
// disabled write protection.
static pt3e* Pdpt(pt4e* pt4, uint64_t virtual_address, bool no_alloc) {
  ASSERT_MMU_LOCKED("Pdpt: without the page-table lock");
  if (!gLowerHalfMirrored) PANIC("a mapping before the lower half is mirrored");
  uint64_t i = Pml4Index(virtual_address);
  if (i >= kMirrorPeriod && i < kLowerPml4Entries) {
    PANIC("a lower-half mapping at or above 2^44: that range is the colour aliases");
  }
  if (pt4[i].raw == 0) {
    if (no_alloc) {
      PANIC("would allocate");
    }
    uint64_t e = AllocatePages(1) | 3;
    // The only place a PML4 entry is created after MirrorLowerHalf.
    if (i < kMirrorPeriod) {
      SetLowerPml4e(pt4, i, e);
    } else {
      PteStore(&pt4[i].raw, e);
    }
  }
  return (pt3e*)(pt4[i].ptr_shr_12 << 12);
}

// Invalidates the TLB entries for the page holding virtual_address: in all
// 8 colour aliases for a lower-half address (see above), else just there.
static void FlushPage(uint64_t virtual_address) {
  if (!IsLowerHalf(virtual_address)) {
    invlpg(reinterpret_cast<void*>(virtual_address));
    return;
  }
  uint64_t a = virtual_address & ~kColourMask;
  for (uint64_t c = 0; c < kColours; ++c) {
    invlpg(reinterpret_cast<void*>(a | (c << kColourShift)));
  }
}

void MirrorLowerHalf() {
  DisplayString("lower half: highest physical address in the memory map ");
  DisplayUint64(gPhysicalTop - 1);
  DisplayString("\n");
  // The firmware identity-maps physical memory; at or above 2^44 it would
  // sit in the alias slots.
  if (gPhysicalTop > (1ULL << kColourShift)) {
    DisplayString("lower half not mirrored: physical memory at or above 2^44\n");
    halt_forever();
  }
  auto pt4 = GetRootPageTable();
  for (uint64_t i = kMirrorPeriod; i < kLowerPml4Entries; ++i) {
    if (pt4[i].raw != 0 && !SameEntry(pt4[i].raw, pt4[i % kMirrorPeriod].raw)) {
      DisplayString("lower half not mirrored: the firmware's PML4 entry ");
      DisplayUint64(i);
      DisplayString(" is neither zero nor equal to entry ");
      DisplayUint64(i % kMirrorPeriod);
      DisplayString("\n");
      halt_forever();
    }
  }
  // The unit and slot windows (windows_x64.h) get every table below their
  // PML4 entries from Map4kPage, some after the other CPUs have started; a
  // firmware translation there would be split and then refused by Map4kPage
  // with those CPUs running. So the firmware must leave the windows' PML4
  // entries empty: then no large page and no stale entry for a window can
  // exist on any CPU. (The stack pool's and the stack window's entries are
  // sized at boot and checked by StackPoolInit.)
  static_assert(kUnitWindowBase >> 39 == (kUnitWindowBase + kUnitWindowBytes - 1) >> 39);
  static_assert(kSlotWindowBase >> 39 == (kSlotWindowBase + kSlotWindowBytes - 1) >> 39);
  const uint64_t windows[] = {kUnitWindowBase, kSlotWindowBase};
  for (uint64_t w : windows) {
    uint64_t e = pt4[Pml4Index(w)].raw;
#if defined(KRAKEN_WINDOW_NEG) && KRAKEN_WINDOW_NEG
    if (w == kSlotWindowBase) e = 1;  // WINDOW_NEG=1: read as if the firmware mapped it
#endif
    if (e != 0) {
      DisplayString("runtime windows: the firmware's PML4 entry ");
      DisplayUint64(Pml4Index(w));
      DisplayString(" is not zero\n");
      halt_forever();
    }
  }
  {
    MmuLock lock;
    DisableWriteProtection dwp;
    for (uint64_t i = 0; i < kMirrorPeriod; ++i) {
      SetLowerPml4e(pt4, i, pt4[i].raw);
    }
  }
  // Each copied entry was zero or already equal: no invalidation (5.10.4.3).
  gLowerHalfMirrored = true;
  DisplayString("lower half: mirrored with period 2^44 (PML4 entries 0-1f copied to 20-ff)\n");
}

bool MirrorSelfTest(uint64_t heap_page) {
  if (!IsLowerHalf(heap_page) || heap_page >= (1ULL << kColourShift) ||
      heap_page % 0x1000 != 0) {
    PANIC("MirrorSelfTest: not a lower-half page below 2^44");
  }
  uint64_t not_periodic = 0, wrong_reads = 0;
  auto pt4 = GetRootPageTable();
  for (uint64_t i = 0; i < kLowerPml4Entries; ++i) {
    if (!SameEntry(pt4[i].raw, pt4[i % kMirrorPeriod].raw)) ++not_periodic;
  }
  auto word = [&](uint64_t c) {
    return reinterpret_cast<volatile uint64_t*>(heap_page | (c << kColourShift));
  };
  uint64_t saved = *word(0);
  for (uint64_t c = 1; c < kColours; ++c) {
    uint64_t pattern = 0xC0105EED00000000ULL | c;
    *word(c) = pattern;
    uint64_t other = c % (kColours - 1) + 1;  // another colour, not 0
    if (*word(0) != pattern || *word(other) != pattern) ++wrong_reads;
  }
  *word(0) = saved;
  DisplayString("lower-half mirror self-test: PML4 entries not periodic ");
  DisplayUint64(not_periodic);
  DisplayString(", heap word written via colours 1-7 misread via 0 or another ");
  DisplayUint64(wrong_reads);
  DisplayString(", failures ");
  DisplayUint64(not_periodic + wrong_reads);
  DisplayString("\n");
  return not_periodic + wrong_reads == 0;
}

// Firmware identity-maps memory with large pages: 1 GB in a PDPT entry, 2 MB
// in a PD entry (PS set). To map something inside one, replace it with a
// table of the 512 next-smaller pages that maps the same range with the same
// attributes; the translations do not change, so the walk can go on below.
static void SplitLargePage(uint64_t* entry, bool one_gb,
                           uint64_t virtual_address) {
  ASSERT_MMU_LOCKED("SplitLargePage: without the page-table lock");
  uint64_t e = *entry;
  uint64_t size = one_gb ? k1G : k2M;
  uint64_t child_size = size >> 9;
  uint64_t address_bits = kAddressMask & ~(size - 1);
  uint64_t base = e & address_bits;
  uint64_t flags = e & ~address_bits;  // with PS, PAT (bit 12) and NX
  if (!one_gb) {
    // 4 KB entries have no PS, and their PAT bit is bit 7, not bit 12.
    bool pat = (flags & kLargePagePat) != 0;
    flags &= ~(kPageSizeBit | kLargePagePat);
    if (pat) flags |= kPageSizeBit;
  }
  auto* table = reinterpret_cast<uint64_t*>(AllocatePages(1));
  // The 512 entries, then the table's own entry (present and writable, user
  // if the page was; the pages below keep their own permissions), in one
  // NASM routine that stores every entry before the link.
  PteFillLink(table, flags | base, child_size, entry,
              reinterpret_cast<uint64_t>(table) | 3 | (e & 4));
  // Same translations at a new page size: drop the large page from the TLB
  // in every alias (INVLPG also clears the paging-structure caches).
  FlushPage(virtual_address);
}

// MTRRs (SDM 14.11.2): capabilities, default type, the fixed ranges below
// 1 MB and the variable ranges (base and mask MSR pairs).
// kMtrrCapMsr, kMtrrDefTypeMsr and kMtrrPhysBase0Msr: x64_mmu.h (shared
// with mtrr_ram_x64.cc).
//
constexpr uint64_t kMtrrTypeWc = 1;

// Whether [base, end) overlaps a range of the memory map (RAM, used write-
// back through the firmware's tables, and the firmware's MMIO ranges) or the
// local APIC's page.
static bool OverlapsUsedMemory(uint64_t base, uint64_t end) {
  char* p = reinterpret_cast<char*>(gMemoryMap);
  for (char* limit = p + gMemoryMapSize; p < limit; p += gDescriptorSize) {
    auto* md = reinterpret_cast<EFI_MEMORY_DESCRIPTOR*>(p);
    uint64_t s = md->PhysicalStart, e = s + md->NumberOfPages * 4096;
    if (base < e && s < end) return true;
  }
  uint64_t lapic = rdmsr(kApicBaseMsr) & kAddressMask;
  return base < lapic + 4096 && lapic < end;
}

bool MemoryMapMayHandOut(uint64_t lo, uint64_t hi, uint32_t* type, uint64_t* at) {
  if (gMemoryMap == nullptr) {
    *type = 0;
    *at = lo;
    return true;
  }
  char* p = reinterpret_cast<char*>(gMemoryMap);
  for (char* limit = p + gMemoryMapSize; p < limit; p += gDescriptorSize) {
    auto* md = reinterpret_cast<EFI_MEMORY_DESCRIPTOR*>(p);
    if (md->Type != EfiConventionalMemory && md->Type != EfiBootServicesCode &&
        md->Type != EfiBootServicesData && md->Type != EfiLoaderCode &&
        md->Type != EfiLoaderData) {
      continue;
    }
    uint64_t s = md->PhysicalStart, e = s + md->NumberOfPages * 4096;
    if (lo < e && s < hi) {
      *type = md->Type;
      *at = s > lo ? s : lo;
      return true;
    }
  }
  return false;
}

uint32_t MemoryMapTypeOf(uint64_t a) {
  char* p = reinterpret_cast<char*>(gMemoryMap);
  for (char* limit = p + gMemoryMapSize; p != nullptr && p < limit; p += gDescriptorSize) {
    auto* md = reinterpret_cast<EFI_MEMORY_DESCRIPTOR*>(p);
    if (md->PhysicalStart <= a && a < md->PhysicalStart + md->NumberOfPages * 4096) return md->Type;
  }
  return 0xFFFFFFFF;
}

bool MemoryMapEntry(uint64_t i, uint32_t* type, uint64_t* start, uint64_t* pages) {
  if (gMemoryMap == nullptr || gDescriptorSize == 0) return false;
  if (i >= gMemoryMapSize / gDescriptorSize) return false;
  auto* md = reinterpret_cast<EFI_MEMORY_DESCRIPTOR*>(reinterpret_cast<char*>(gMemoryMap) +
                                                      i * gDescriptorSize);
  *type = md->Type;
  *start = md->PhysicalStart;
  *pages = md->NumberOfPages;
  return true;
}

static void RefuseWcRange(uint64_t base, uint64_t end) {
  if (!OverlapsUsedMemory(base, end)) return;
  DisplayString("write-combining MTRR range ");
  DisplayUint64(base);
  DisplayString("-");
  DisplayUint64(end);
  DisplayString("\n");
  PANIC("a WC MTRR covers memory the stub uses as WB or UC");
}

void CheckMtrrs() {
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  if ((edx & (1u << 12)) == 0) return;  // no MTRRs: the PAT decides alone
  uint64_t def_type = rdmsr(kMtrrDefTypeMsr);
  if ((def_type & (1ULL << 11)) == 0) return;  // MTRRs disabled: all UC
  if ((def_type & 0xFF) == kMtrrTypeWc) PANIC("the default MTRR type is WC");
  uint64_t cap = rdmsr(kMtrrCapMsr);
  if ((def_type & (1ULL << 10)) && (cap & (1ULL << 8))) {
    // The fixed-range MSRs: eight ranges each, one type byte per range.
    static const struct {
      uint32_t msr;
      uint64_t base, size;
    } kFixed[] = {{0x250, 0x00000, 0x10000}, {0x258, 0x80000, 0x4000},
                  {0x259, 0xA0000, 0x4000},  {0x268, 0xC0000, 0x1000},
                  {0x269, 0xC8000, 0x1000},  {0x26A, 0xD0000, 0x1000},
                  {0x26B, 0xD8000, 0x1000},  {0x26C, 0xE0000, 0x1000},
                  {0x26D, 0xE8000, 0x1000},  {0x26E, 0xF0000, 0x1000},
                  {0x26F, 0xF8000, 0x1000}};
    for (const auto& f : kFixed) {
      uint64_t types = rdmsr(f.msr);
      for (uint64_t i = 0; i < 8; ++i) {
        if (((types >> (8 * i)) & 0xFF) == kMtrrTypeWc) {
          RefuseWcRange(f.base + i * f.size, f.base + (i + 1) * f.size);
        }
      }
    }
  }
  // Physical address width (CPUID.80000008H:EAX[7:0]; 36 without the leaf).
  uint64_t max_phys_bits = 36;
  __cpuid(0x80000000, eax, ebx, ecx, edx);
  if (eax >= 0x80000008) {
    __cpuid(0x80000008, eax, ebx, ecx, edx);
    max_phys_bits = eax & 0xFF;
  }
  uint64_t phys_mask = ((1ULL << max_phys_bits) - 1) & ~0xFFFULL;
  for (uint32_t n = 0; n < (cap & 0xFF); ++n) {
    uint64_t base = rdmsr(kMtrrPhysBase0Msr + 2 * n);
    uint64_t mask = rdmsr(kMtrrPhysBase0Msr + 2 * n + 1);
    if ((mask & (1ULL << 11)) == 0 || (base & 0xFF) != kMtrrTypeWc) continue;
    // A range is the addresses a with a & mask == base & mask (SDM
    // 14.11.2.3): base bits below the mask do not take part. It is
    // contiguous, and size-aligned, when the mask's set bits are contiguous.
    uint64_t size = (~mask & phys_mask) + 0x1000;
    uint64_t start = base & mask & phys_mask;
    if ((size & (size - 1)) != 0) {
      PANIC("a WC MTRR with a non-contiguous mask");
    }
    RefuseWcRange(start, start + size);
  }
}

// PatIndex, the PAT entry a leaf entry selects: x64_mmu.h (shared with
// mtrr_ram_x64.cc).
//
//
//
//

bool FindPatIndexUser(uint8_t index_mask, uint64_t* virtual_address,
                      uint64_t* entry, unsigned* index) {
  auto* pt4 = reinterpret_cast<uint64_t*>(GetRootPageTable());
  auto selected = [&](uint64_t e, bool large_page) {
    return ((index_mask >> PatIndex(e, large_page)) & 1) != 0;
  };
  auto found = [&](uint64_t va, uint64_t e, bool large_page) {
    // Canonical form: bits 63:48 copy bit 47.
    if (va & (1ULL << 47)) va |= 0xFFFF000000000000ULL;
    *virtual_address = va;
    *entry = e;
    *index = PatIndex(e, large_page);
    return true;
  };
  for (uint64_t i4 = 0; i4 < 512; ++i4) {
    if ((pt4[i4] & 1) == 0) continue;
    auto* pt3 = reinterpret_cast<uint64_t*>(pt4[i4] & kAddressMask);
    for (uint64_t i3 = 0; i3 < 512; ++i3) {
      uint64_t e3 = pt3[i3];
      uint64_t va3 = (i4 << 39) | (i3 << 30);
      if ((e3 & 1) == 0) continue;
      if (e3 & kPageSizeBit) {
        if (selected(e3, true)) return found(va3, e3, true);
        continue;
      }
      auto* pt2 = reinterpret_cast<uint64_t*>(e3 & kAddressMask);
      for (uint64_t i2 = 0; i2 < 512; ++i2) {
        uint64_t e2 = pt2[i2];
        uint64_t va2 = va3 | (i2 << 21);
        if ((e2 & 1) == 0) continue;
        if (e2 & kPageSizeBit) {
          if (selected(e2, true)) return found(va2, e2, true);
          continue;
        }
        auto* pt1 = reinterpret_cast<uint64_t*>(e2 & kAddressMask);
        for (uint64_t i1 = 0; i1 < 512; ++i1) {
          uint64_t e1 = pt1[i1];
          if ((e1 & 1) != 0 && selected(e1, false)) {
            return found(va2 | (i1 << 12), e1, false);
          }
        }
      }
    }
  }
  return false;
}

bool IdentityMappedWriteBack(uint64_t lo, uint64_t hi) {
  auto* pt4 = reinterpret_cast<uint64_t*>(GetRootPageTable());
  for (uint64_t va = lo; va < hi; va += 4096) {
    uint64_t e = pt4[(va >> 39) & 0x1FF];
    if ((e & 1) == 0) return false;
    e = reinterpret_cast<uint64_t*>(e & kAddressMask)[(va >> 30) & 0x1FF];
    if ((e & 1) == 0) return false;
    uint64_t pa;
    bool large = true;
    if (e & kPageSizeBit) {  // a 1 GB page
      pa = (e & kAddressMask & ~(k1G - 1)) | (va & (k1G - 1));
    } else {
      e = reinterpret_cast<uint64_t*>(e & kAddressMask)[(va >> 21) & 0x1FF];
      if ((e & 1) == 0) return false;
      if (e & kPageSizeBit) {  // a 2 MB page
        pa = (e & kAddressMask & ~(k2M - 1)) | (va & (k2M - 1));
      } else {
        e = reinterpret_cast<uint64_t*>(e & kAddressMask)[(va >> 12) & 0x1FF];
        if ((e & 1) == 0) return false;
        large = false;
        pa = (e & kAddressMask) | (va & 0xFFF);
      }
    }
    if (pa != va || (e & 2) == 0 || PatIndex(e, large) != 0) return false;
  }
  return true;
}

uint64_t PhysicalAddressForVirtualAddress(uint64_t virtual_address) {
  auto pt4 = GetRootPageTable();
  auto pt4_ofs = (virtual_address >> (uint64_t)(12 + 9 * 3)) & 0x1FFULL;
  auto pt3 = (pt3e*)(pt4[pt4_ofs].ptr_shr_12 << 12);
  auto pt3_ofs = (virtual_address >> (uint64_t)(12 + 9 * 2)) & 0x1FFULL;
  if (pt3[pt3_ofs].raw & kPageSizeBit) {  // a 1 GB page
    return (pt3[pt3_ofs].raw & kAddressMask & ~(k1G - 1)) |
           (virtual_address & (k1G - 1));
  }
  auto pt2 = (pt2e*)(pt3[pt3_ofs].ptr_shr_12 << 12);
  // auto pt2_2mb = (pt2e_2mb_s*)pt2;
  auto pt2_ofs = (virtual_address >> (uint64_t)(12 + 9 * 1)) & 0x1FFULL;
  if (pt2[pt2_ofs].is_2mb_pt2e) {  // a 2 MB page
    return (pt2[pt2_ofs].raw & kAddressMask & ~(k2M - 1)) |
           (virtual_address & (k2M - 1));
  }
  auto pt1 = (pt1e*)(pt2[pt2_ofs].ptr_shr_12 << 12);
  auto pt1_ofs = (virtual_address >> (12 + 9 * 0)) & 0x1FFULL;
  return pt1[pt1_ofs].ptr_shr_12 << 12 | (virtual_address & ~(~0ULL << 12));
}

void* Map2MPage(uint64_t virtual_address, uint64_t physical_address,
                PageType type, bool remap_ok, bool no_alloc) {
  if (virtual_address % 0x200000 != 0 || physical_address % 0x200000 != 0) {
    // PrintString("unaligned Map2MPage");
    for (;;);
  }
  MmuLock lock;
  auto pt4 = GetRootPageTable();
  DisableWriteProtection dwp;
  auto pt3 = Pdpt(pt4, virtual_address, no_alloc);
  auto pt3_ofs = (virtual_address >> (uint64_t)(12 + 9 * 2)) & 0x1FFULL;
  if (pt3[pt3_ofs].raw == 0) {
    if (no_alloc) {
      // A missing page directory: refused, as Pdpt refuses a missing PDPT.
      PANIC("would allocate");
    }
    PteStore(&pt3[pt3_ofs].raw, AllocatePages(1) | 3);
  }
  if (pt3[pt3_ofs].raw & kPageSizeBit) {  // a 1 GB page: split it
    SplitLargePage(&pt3[pt3_ofs].raw, true, virtual_address);
  }
  auto pt2 = (pt2e*)(pt3[pt3_ofs].ptr_shr_12 << 12);
  auto pt2_2mb = (pt2e_2mb_s*)pt2;
  auto pt2_ofs = (virtual_address >> (uint64_t)(12 + 9 * 1)) & 0x1FFULL;
  if (!remap_ok && pt2[pt2_ofs].raw != 0) {
    // PrintString("overwriting existing mapping ");
    // SV(pt2_2mb[pt2_ofs].raw);
    for (;;) {
    }
  }
  // A whole new entry, as Map4kPage writes one: present, writable, PAT 0 and
  // no NX. Setting fields of the old entry would keep its other bits, and
  // when it pointed to a table of 4 KB pages, the table's address bits 20:12
  // would land in this entry's PAT bit and reserved bits. That table, if
  // any, is dropped (not freed).
  bool was_present = (pt2_2mb[pt2_ofs].raw & kPresentBit) != 0;
  // PAT entry 0 or 3: PCD and PWT both clear or both set (PageType). One
  // whole-entry store, then WP back (StoreAndRestore: the scope's last table
  // write): a CPU sees the final cache type, never the entry without PCD/PWT.
  const uint64_t uc = type == PageType::kUncacheable ? (1ULL << 4 | 1ULL << 3) : 0;  // PCD | PWT
  dwp.StoreAndRestore(&pt2_2mb[pt2_ofs].raw, physical_address | kPageSizeBit | 3 | uc);

  // LOAD_BEARING_PRINT(PrintString("mapped 2M page "));
  // LOAD_BEARING_PRINT(PrintUint64(virtual_address));
  // LOAD_BEARING_PRINT(PrintString(" to "));
  // LOAD_BEARING_PRINT(PrintUint64(physical_address));
  // LOAD_BEARING_PRINT(PrintString("\n"));
  // A changed entry (a remap) in every alias; a new one needs nothing.
  if (was_present) FlushPage(virtual_address);
  return (void*)(virtual_address);
}

void* Map4kPage(uint64_t virtual_address, uint64_t physical_address,
                PageType type, bool remap_ok, bool no_alloc) {
  // (no busy count: removed, above)
  MmuLock lock;
  auto pt4 = GetRootPageTable();
  DisableWriteProtection dwp;
  auto pt3 = Pdpt(pt4, virtual_address, no_alloc);
  auto pt3_ofs = (virtual_address >> (uint64_t)(12 + 9 * 2)) & 0x1FFULL;
  if (pt3[pt3_ofs].raw == 0) {
    if (no_alloc) {
      PANIC("would allocate");
    }
    PteStore(&pt3[pt3_ofs].raw, AllocatePages(1) | 3);
  }
  if (pt3[pt3_ofs].raw & kPageSizeBit) {  // a 1 GB page: split it
    SplitLargePage(&pt3[pt3_ofs].raw, true, virtual_address);
  }
  auto pt2 = (pt2e*)(pt3[pt3_ofs].ptr_shr_12 << 12);
  // For the commented-out SV below.
  [[maybe_unused]] auto pt2_2mb = (pt2e_2mb_s*)pt2;
  auto pt2_ofs = (virtual_address >> (uint64_t)(12 + 9 * 1)) & 0x1FFULL;
  if (pt2[pt2_ofs].raw == 0) {
    if (no_alloc) {
      PANIC("would allocate");
    }
    PteStore(&pt2[pt2_ofs].raw, AllocatePages(1) | 3);
  } else if (pt2[pt2_ofs].is_2mb_pt2e) {  // a 2 MB page: split it
    SplitLargePage(&pt2[pt2_ofs].raw, false, virtual_address);
  }
  auto pt1 = (pt1e*)(pt2[pt2_ofs].ptr_shr_12 << 12);
  auto pt1_ofs = (virtual_address >> (12 + 9 * 0)) & 0x1FFULL;
  if (!remap_ok && pt1[pt1_ofs].raw != 0) {
    PANIC("overwriting existing 4K mapping ");
    // SV(pt1[pt1_ofs].raw);
    // for (;;) {
    // }
  }
  bool was_present = (pt1[pt1_ofs].raw & kPresentBit) != 0;
  // PAT entry 0 or 3: PCD and PWT both clear or both set (PageType). One
  // whole-entry store, then WP back (StoreAndRestore: the scope's last table
  // write): a CPU sees the final cache type, never the entry without PCD/PWT.
  const uint64_t uc = type == PageType::kUncacheable ? (1ULL << 4 | 1ULL << 3) : 0;  // PCD | PWT
  dwp.StoreAndRestore(&pt1[pt1_ofs].raw, physical_address | 3 | uc);
  // LOAD_BEARING_PRINT(PrintString("mapped "));
  // LOAD_BEARING_PRINT(PrintUint64(virtual_address));
  // LOAD_BEARING_PRINT(PrintString(" to "));
  // LOAD_BEARING_PRINT(PrintUint64(physical_address));
  // LOAD_BEARING_PRINT(PrintString("\n"));
  // A changed entry (a remap) in every alias; a new one needs nothing.
  if (was_present) FlushPage(virtual_address);
  return (void*)(virtual_address);
}

// The present 4 KB leaf entry for virtual_address, or nullptr if a level
// on the way is not present or is a large page. Never allocates or splits.
static uint64_t* Present4kLeaf(uint64_t virtual_address) {
  auto* e = reinterpret_cast<uint64_t*>(GetRootPageTable()) + ((virtual_address >> 39) & 0x1FF);
  // The PML4 entry, then the PDPT and page directory entries (a large
  // page at either is not a 4 KB mapping), then the 4 KB entry.
  for (unsigned shift = 30; shift >= 12; shift -= 9) {
    if ((*e & kPresentBit) == 0 || (*e & kPageSizeBit) != 0) return nullptr;
    e = reinterpret_cast<uint64_t*>(*e & kAddressMask) + ((virtual_address >> shift) & 0x1FF);
  }
  if ((*e & kPresentBit) == 0) return nullptr;
  return e;
}

bool IsMapped4k(uint64_t virtual_address) { return Present4kLeaf(virtual_address) != nullptr; }

uint64_t Unmap4kPage(uint64_t virtual_address) {
  if (IsLowerHalf(virtual_address)) PANIC("Unmap4kPage: a lower-half address");
  // (no busy count: removed, above)
  MmuLock lock;
  uint64_t* e = Present4kLeaf(virtual_address);
  if (e == nullptr) return 0;
  uint64_t pa = *e & kAddressMask;
  {
    DisableWriteProtection dwp;
    dwp.StoreAndRestore(e, 0);  // the scope's only table write
  }
  FlushPage(virtual_address);
  return pa;
}

// The 4 KB entry for virtual_address, after splitting the 1 GB or 2 MB page
// that maps it, if one does; panics if no table leads to it. The entry
// itself may be not present.
static uint64_t* Leaf4kEntry(uint64_t virtual_address) {
  ASSERT_MMU_LOCKED("Leaf4kEntry: without the page-table lock");
  auto* pt4 = reinterpret_cast<uint64_t*>(GetRootPageTable());
  uint64_t* e = &pt4[(virtual_address >> 39) & 0x1FF];
  if ((*e & 1) == 0) PANIC("Leaf4kEntry: not mapped");
  e = &reinterpret_cast<uint64_t*>(*e & kAddressMask)[(virtual_address >> 30) & 0x1FF];
  if ((*e & 1) == 0) PANIC("Leaf4kEntry: not mapped");
  if (*e & kPageSizeBit) SplitLargePage(e, true, virtual_address);
  e = &reinterpret_cast<uint64_t*>(*e & kAddressMask)[(virtual_address >> 21) & 0x1FF];
  if ((*e & 1) == 0) PANIC("Leaf4kEntry: not mapped");
  if (*e & kPageSizeBit) SplitLargePage(e, false, virtual_address);
  return &reinterpret_cast<uint64_t*>(*e & kAddressMask)[(virtual_address >> 12) & 0x1FF];
}

void MapWriteCombining(uint64_t address, uint64_t size) {
  constexpr uint64_t kPresent = 1, kPwt = 1ULL << 3, kPcd = 1ULL << 4;
  constexpr uint64_t kPat4k = kPageSizeBit;  // bit 7 in a 4 KB entry
  uint64_t first = address & ~0xFFFULL;
  uint64_t end = (address + size + 0xFFF) & ~0xFFFULL;
  // No interrupt handler may touch the range while its pages are not
  // present. ProgramPat masks interrupts and does not unmask them; this
  // keeps a reordering of Handoff from silently breaking that.
  if (readrflags() & kRflagsIf) PANIC("MapWriteCombining: interrupts enabled");
  MmuLock lock;
  DisableWriteProtection dwp;
  // Every page must be mapped: checked before any entry changes, so that the
  // panic message can still be drawn.
  for (uint64_t p = first; p < end; p += 4096) {
    if ((*Leaf4kEntry(p) & kPresent) == 0) PANIC("framebuffer page not mapped");
  }
  // 1. The old mappings, not present.
  for (uint64_t p = first; p < end; p += 4096) {
    uint64_t* e = Leaf4kEntry(p);
    PteStore(e, *e & ~kPresent);
  }
  // 2. Out of the TLB (this CPU is the only one running).
  for (uint64_t p = first; p < end; p += 4096) invlpg(reinterpret_cast<void*>(p));
  // 3. The same translations, PAT entry kPatWcIndex: PAT=1, PCD=0, PWT=1.
  for (uint64_t p = first; p < end; p += 4096) {
    uint64_t* e = Leaf4kEntry(p);
    PteStore(e, (*e & ~kPcd) | kPat4k | kPwt | kPresent);
  }
  // 4. No line of the old mappings left in the caches.
  _wbinvd();
}

void Set4kPageReadOnly(uint64_t virtual_address) {
  MmuLock lock;
  auto pt4 = GetRootPageTable();
  DisableWriteProtection dwp;
  auto pt4_ofs = Pml4Index(virtual_address);
  if (!pt4[pt4_ofs].present) PANIC("Set4kPageReadOnly: not mapped");
  auto pt3 = (pt3e*)(pt4[pt4_ofs].ptr_shr_12 << 12);
  auto pt3_ofs = (virtual_address >> (uint64_t)(12 + 9 * 2)) & 0x1FFULL;
  if (!pt3[pt3_ofs].present || (pt3[pt3_ofs].raw & kPageSizeBit)) {
    PANIC("Set4kPageReadOnly: not a 4K mapping");
  }
  auto pt2 = (pt2e*)(pt3[pt3_ofs].ptr_shr_12 << 12);
  auto pt2_ofs = (virtual_address >> (uint64_t)(12 + 9 * 1)) & 0x1FFULL;
  if (!pt2[pt2_ofs].present || pt2[pt2_ofs].is_2mb_pt2e) {
    PANIC("Set4kPageReadOnly: not a 4K mapping");
  }
  auto pt1 = (pt1e*)(pt2[pt2_ofs].ptr_shr_12 << 12);
  auto pt1_ofs = (virtual_address >> (12 + 9 * 0)) & 0x1FFULL;
  if (!pt1[pt1_ofs].present) PANIC("Set4kPageReadOnly: not mapped");
  dwp.StoreAndRestore(&pt1[pt1_ofs].raw, pt1[pt1_ofs].raw & ~kPteWritable);  // W off, WP back
  // Else a colour alias of the page could stay writable in the TLB.
  FlushPage(virtual_address);
}

void SetPageReadOnlyNoExecute(uint64_t virtual_address) {
  MmuLock lock;
  DisableWriteProtection dwp;
  uint64_t* e = Leaf4kEntry(virtual_address);  // a large page split first, its flags kept
  if ((*e & kPresentBit) == 0) PANIC("SetPageReadOnlyNoExecute: not mapped");
  dwp.StoreAndRestore(e, (*e & ~kPteWritable) | kPteXdIfNx());  // the leaf whole, then WP back
  // Else a colour alias of the page could stay writable or executable in the TLB.
  FlushPage(virtual_address);
}

#if defined(KRAKEN_UNIT_PERMS) && KRAKEN_UNIT_PERMS
// UNIT_PERMS (x64_mmu.h): a new entry, so no TLB holds it; the flush is for the
// aliases' paging-structure caches, and costs eight INVLPGs per unit page
// at load only.
void* Map4kPageFlags(uint64_t virtual_address, uint64_t physical_address, PageType type,
                     uint32_t p_flags) {
  void* r = Map4kPage(virtual_address, physical_address, type);
#if defined(KRAKEN_UNIT_PERMS_NEG) && KRAKEN_UNIT_PERMS_NEG == 1
  if (p_flags & 1) p_flags |= 2;  // UNIT_PERMS_NEG=text_rw: the text writable (and executable)
#endif
  MmuLock lock;
  DisableWriteProtection dwp;
  uint64_t* e = Leaf4kEntry(virtual_address);
  uint64_t v = *e;
  if ((p_flags & 2) == 0) v &= ~kPteWritable;
  if ((p_flags & 1) == 0) v |= kPteXdIfNx();
  dwp.StoreAndRestore(e, v);  // the leaf whole, then WP back
  FlushPage(virtual_address);
  return r;
}

#endif

uint64_t Leaf4kRaw(uint64_t virtual_address) {
  auto* t = reinterpret_cast<const uint64_t*>(GetRootPageTable());
  for (int shift = 39;; shift -= 9) {
    uint64_t e = t[(virtual_address >> shift) & 0x1FF];
    if ((e & kPresentBit) == 0) return 0;
    if (shift == 12) return e;
    if (e & kPageSizeBit) return 0;
    t = reinterpret_cast<const uint64_t*>(e & kAddressMask);
  }
}

#if KRAKEN_TLB_SELFTEST == 2
// TLB_SELFTEST=2's probe (stack_x64.cc): va's 4 KiB leaf, or 0.
uint64_t Leaf4kForTest(uint64_t va) {
  const uint64_t* e = Present4kLeaf(va);
  return e != nullptr ? *e : 0;
}
#endif

/* UnitTablesTake (x64_mmu.h). A unit's request takes its page tables here,
   before it maps, from the page allocator: a refusal instead of AllocatePages'
   PANIC, and no bound but the unit room. */
namespace {
// Bump pages the raw unit's load (LoadRawUnit's check, BumpPagesForUnit) never
// counts as its own: they stay for the kernel's boot-time AllocatePages users,
// which PANIC when the bump is out.
constexpr uint64_t kBumpKernelFloor = 512;  // 2 MiB
#if defined(KRAKEN_THREAD_NEG) && KRAKEN_THREAD_NEG == 25
// THREAD_NEG=bump_floor (build.sh, test only): for the lower half (the slot
// window) only, the requests from the first one there on may take 4 table
// pages in all, and a request needing more is refused, so a spawn storm
// reaches the refusal; the stack window's requests are not limited (its
// self-tests PANIC on a refusal by design).
uint64_t gTablesNegLeft = ~uint64_t{0};
bool TablesNegRefuses(uint64_t va, uint64_t n) {
  if ((va >> 47) != 0) return false;
  if (gTablesNegLeft == ~uint64_t{0}) gTablesNegLeft = 4;
  if (n > gTablesNegLeft) return true;
  gTablesNegLeft -= n;
  return false;
}
#elif defined(KRAKEN_THREAD_NEG) && KRAKEN_THREAD_NEG == 26
// THREAD_NEG=bump_floor_stack (build.sh, test only): from the second tier-2
// commit on (stack_x64.cc, KRAKEN_TABLES_NEG_ARM; the first is the self-test's
// setup, which PANICs on a refusal), an upper-half (stack window) request that
// needs a table page is refused, while the slot window's tables are not.
uint64_t gTablesNegArmed = 0;
bool TablesNegRefuses(uint64_t va, uint64_t n) { return n != 0 && (va >> 47) != 0 && gTablesNegArmed != 0; }
}  // namespace
uint64_t gTablesArmCalls = 0;
void TablesNegArmForTest() {
  if (++gTablesArmCalls == 2) gTablesNegArmed = 1;
}
namespace {
#else
bool TablesNegRefuses(uint64_t, uint64_t) { return false; }
#endif
#if defined(KRAKEN_STACK_BUMP_TABLES) && KRAKEN_STACK_BUMP_TABLES
// STACK_NEG=bump_tables (build.sh, test only): an upper-half (stack window)
// request takes its table pages from the boot bump, as before the page
// allocator served them, refused where the bump would go below
// kBumpKernelFloor. The bump has no free, so a refused or surplus take's pages
// stay taken, in this image only.
constexpr bool kStackBumpTables = true;
uint64_t BumpTablePage() {
  uint64_t base = OrdLoad64(&gAllocBase);
  for (;;) {
    if ((gAllocLimit - base) / 0x1000 <= kBumpKernelFloor) return 0;
    const uint64_t seen = Cas64(&gAllocBase, base, base + 0x1000);
    if (seen == base) break;
    base = seen;
  }
  ZeroPages(reinterpret_cast<char*>(base), 1);  // before any entry names it
  return base;
}
#else
constexpr bool kStackBumpTables = false;
uint64_t BumpTablePage() { return 0; }
#endif

/* Under MmuLock: the walk over each 2 MiB step of [va, end) through the PML4,
   PDPT and page-directory entries, as Pdpt and Map4kPage would make them.
   With chain == nullptr it counts the tables missing (*n) and links nothing;
   with a chain it links each missing one, a page popped from the chain (its
   first word the next page's address, cleared before the page is linked).
   False: the range holds a colour alias or a large page (nothing a unit
   window has), or the lower half is not mirrored yet. */
bool UnitTablesWalk(uint64_t va, uint64_t end, uint64_t* chain, uint64_t* n) {
  auto pt4 = GetRootPageTable();
  DisableWriteProtection dwp;
  if (!gLowerHalfMirrored) return false;
  uint64_t counted4 = ~uint64_t{0}, counted3 = ~uint64_t{0};  // counting: the PML4 slot and 1 GiB step last counted
  auto pop = [&]() -> uint64_t {
    const uint64_t t = *chain;
    if (t == 0) PANIC("unit tables: the pages taken for a range ran short");
    *chain = *reinterpret_cast<uint64_t*>(t);
    *reinterpret_cast<uint64_t*>(t) = 0;
    return t;
  };
  *n = 0;
  for (uint64_t a = va & ~0x1FFFFFULL; a < end; a += 0x200000) {
    const uint64_t i = Pml4Index(a);
    if (i >= kMirrorPeriod && i < kLowerPml4Entries) return false;  // the colour aliases (as Pdpt)
    bool need3 = false, need2 = false;
    if (pt4[i].raw == 0) {
      if (chain == nullptr) {
        if (counted4 != i) ++*n, counted4 = i;
        need3 = true;
      } else {
        const uint64_t t = pop();
        if (i < kMirrorPeriod) {
          SetLowerPml4e(pt4, i, t | 3);
        } else {
          PteStore(&pt4[i].raw, t | 3);
        }
      }
    }
    const uint64_t pt3_ofs = (a >> 30) & 0x1FFULL;
    if (!need3) {
      auto pt3 = (pt3e*)(pt4[i].ptr_shr_12 << 12);
      if (pt3[pt3_ofs].raw == 0) {
        if (chain == nullptr) {
          need3 = true;
        } else {
          PteStore(&pt3[pt3_ofs].raw, pop() | 3);
        }
      } else if (pt3[pt3_ofs].raw & kPageSizeBit) {
        return false;
      }
      if (!need3) {
        auto pt2 = (pt2e*)(pt3[pt3_ofs].ptr_shr_12 << 12);
        const uint64_t pt2_ofs = (a >> 21) & 0x1FFULL;
        if (pt2[pt2_ofs].raw == 0) {
          if (chain == nullptr) {
            need2 = true;
          } else {
            PteStore(&pt2[pt2_ofs].raw, pop() | 3);
          }
        } else if (pt2[pt2_ofs].is_2mb_pt2e) {
          return false;
        }
      }
    }
    if (need3) {  // counting only: this step's page directory, once per 1 GiB step, and its page table
      if (counted3 != (a >> 30)) ++*n, counted3 = a >> 30;
      need2 = true;
    }
    if (need2) ++*n;
  }
  return true;
}
void UnitTablesGive(uint64_t chain) {
  while (chain != 0) {
    const uint64_t next = *reinterpret_cast<uint64_t*>(chain);
    *reinterpret_cast<uint64_t*>(chain) = 0;
    PageFree(chain);
    chain = next;
  }
}
// UnitTablesTake and KernelTablesTake: `kernel` takes the pages with PageAlloc
// (the reserve allowed, a PANIC when exhausted) and checks no unit room.
bool TablesTake(uint64_t virtual_address, uint64_t bytes, uint64_t data_pages, bool kernel) {
  if (bytes == 0 || bytes > ~virtual_address) return false;
  const uint64_t end = virtual_address + bytes;
  uint64_t n = 0;
  {
    MmuLock lock;
    if (!UnitTablesWalk(virtual_address, end, nullptr, &n)) return false;
  }
  if (n == 0) return kernel || PagesAvailableForUnit(data_pages);
  if (!kernel && (TablesNegRefuses(virtual_address, n) || !PagesAvailableForUnit(data_pages + n))) return false;
  // The table pages, outside MmuLock (the page allocator's lock is never taken under it), all or none.
  const bool bump = kStackBumpTables && !kernel && (virtual_address >> 47) != 0;  // STACK_NEG=bump_tables only
  uint64_t chain = 0;
  for (uint64_t k = 0; k < n; ++k) {
    const uint64_t t = bump ? BumpTablePage() : kernel ? PageAlloc() : PageAllocForUnit();
    if (t == 0) {
      if (!bump) UnitTablesGive(chain);
      return false;
    }
    *reinterpret_cast<uint64_t*>(t) = chain;
    chain = t;
  }
  // No unit table is ever unlinked, so the tables missing now are among those counted: the n pages suffice.
  bool ok;
  {
    MmuLock lock;
    uint64_t linked = 0;
    ok = UnitTablesWalk(virtual_address, end, &chain, &linked);
  }
  if (!bump) UnitTablesGive(chain);  // what another CPU's request linked meanwhile left over
  return ok;
}
}  // namespace

bool UnitTablesTake(uint64_t virtual_address, uint64_t bytes, uint64_t data_pages) {
  return TablesTake(virtual_address, bytes, data_pages, false);
}

bool KernelTablesTake(uint64_t virtual_address, uint64_t bytes) {
  return TablesTake(virtual_address, bytes, 0, true);
}

uint64_t BumpPagesForUnit() {
  const uint64_t left = BumpPagesLeft();
  return left > kBumpKernelFloor ? left - kBumpKernelFloor : 0;
}

// PrebuildLowerTables and Unmap2MPage (x64_mmu.h): the lower-half range a
// caller reserved in whole 1 GiB slots gets its PDPT entries and page
// directories once, at setup, so that later 2 MiB leaves need no table and
// clearing one frees none. The range is recorded, and Unmap2MPage clears
// leaves inside it only: no other lower-half 2 MiB page (S, an identity-
// mapped device window) can be unmapped through it.
namespace {
uint64_t gPrebuiltLo = 0, gPrebuiltHi = 0;  // [lo, hi): PrebuildLowerTables's one range; written before the APs run
}  // namespace

void PrebuildLowerTables(uint64_t virtual_address, uint64_t bytes) {
  if (SmpApsReleased()) PANIC("PrebuildLowerTables: after the APs run (setup only)");
  if (gPrebuiltHi != 0) PANIC("PrebuildLowerTables: a second range");
  if (virtual_address >= (1ULL << 44) || virtual_address % k1G != 0 || bytes == 0 || bytes % k1G != 0 ||
      bytes > (1ULL << 44) - virtual_address) {
    PANIC("PrebuildLowerTables: not whole 1 GiB slots below 2^44");
  }
  MmuLock lock;
  auto pt4 = GetRootPageTable();
  DisableWriteProtection dwp;
  for (uint64_t va = virtual_address; va != virtual_address + bytes; va += k1G) {
    auto pt3 = Pdpt(pt4, va, false);
    auto pt3_ofs = (va >> (uint64_t)(12 + 9 * 2)) & 0x1FFULL;
    if (pt3[pt3_ofs].raw != 0) PANIC("PrebuildLowerTables: a slot already has a table");
    // A zeroed page (AllocatePages) before the entry names it: every leaf
    // below starts not present.
    PteStore(&pt3[pt3_ofs].raw, AllocatePages(1) | 3);
  }
  gPrebuiltLo = virtual_address;
  gPrebuiltHi = virtual_address + bytes;
}

uint64_t Unmap2MPage(uint64_t virtual_address) {
  if (virtual_address % k2M != 0 || virtual_address < gPrebuiltLo || virtual_address >= gPrebuiltHi) {
    PANIC("Unmap2MPage: not a 2 MiB page of the prebuilt range");
  }
  MmuLock lock;
  auto* e = reinterpret_cast<uint64_t*>(GetRootPageTable()) + Pml4Index(virtual_address);
  if ((*e & kPresentBit) == 0) return 0;
  e = reinterpret_cast<uint64_t*>(*e & kAddressMask) + ((virtual_address >> 30) & 0x1FF);
  if ((*e & kPresentBit) == 0 || (*e & kPageSizeBit) != 0) return 0;  // no directory, or a 1 GiB page
  e = reinterpret_cast<uint64_t*>(*e & kAddressMask) + ((virtual_address >> 21) & 0x1FF);
  if ((*e & kPresentBit) == 0 || (*e & kPageSizeBit) == 0) return 0;  // not a 2 MiB leaf
  const uint64_t pa = *e & kAddressMask & ~(k2M - 1);
  {
    DisableWriteProtection dwp;
    dwp.StoreAndRestore(e, 0);  // the scope's only table write; the directory stays
  }
  FlushPage(virtual_address);
  return pa;
}
