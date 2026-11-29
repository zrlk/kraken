/*
 * x86-64 paging for the Kraken EFI stub (see x64_mmu.h).
 */
#include "x64_mmu.h"

#include <efi.h>

#include "debug.h"
#include "stub.h"  // memset

namespace {
uint64_t gFreeVirtualAddress = 0;
uint64_t gAllocBase = 0;
// One past the highest physical address in the EFI memory map (InitMMU).
uint64_t gPhysicalTop = 0;
// Set by MirrorLowerHalf; no mapping is made before.
bool gLowerHalfMirrored = false;
// The upper half's bump allocator (AllocateUpperVirtualAddress), from the
// first canonical address with bit 47 set (PML4 entry 256).
constexpr uint64_t kUpperHalfStart = 0xFFFF800000000000ULL;
uint64_t gFreeUpperVirtualAddress = kUpperHalfStart;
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

  gAllocBase = largest_block_start;
  gFreeVirtualAddress = 0xB0000000000ULL;

  return EFI_SUCCESS;
}

uint64_t AllocatePages(uint64_t pages) {
  auto allocated_base = gAllocBase;
  gAllocBase += pages * 0x1000;
  char* bp = (char*)allocated_base;
  memset(bp, 0, pages * 0x1000);
  // LOAD_BEARING_PRINT(SV(allocated_base));
  return allocated_base;
}

uint64_t AllocateVirtualAddress(uint64_t pages) {
  auto base = gFreeVirtualAddress;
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

uint64_t Allocate2MVirtualAddress(uint64_t pages) {
  if ((gFreeVirtualAddress % 0x200000) != 0) {
    gFreeVirtualAddress += (0x200000 - (gFreeVirtualAddress % 0x200000));
  }
  auto base = gFreeVirtualAddress;
  gFreeVirtualAddress += pages * 0x200000;
  return base;
}

constexpr uint64_t k2M = 1ULL << 21;
constexpr uint64_t k1G = 1ULL << 30;
// Bit 7: PS in a PDPT or PD entry (a 1 GB or 2 MB page), PAT in a PTE.
constexpr uint64_t kPageSizeBit = 1ULL << 7;
// PAT in a 1 GB or 2 MB page's entry.
constexpr uint64_t kLargePagePat = 1ULL << 12;
// The physical address bits of an entry (51:12).
constexpr uint64_t kAddressMask = 0x000FFFFFFFFFF000ULL;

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
 * only through SetLowerPml4e (from Pdpt, for Map2MPage and Map4kPage), and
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
constexpr uint64_t kColourShift = 44;
constexpr uint64_t kColours = 8;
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

// The one writer of lower-half PML4 entries: entry i (i < 32) and its 7
// copies i + 32c. Only the PML4 needs the fan-out: the 8 copies point at
// one PDPT, so the PDPTs, page directories and page tables below are shared
// by all 8 aliases and are written once.
static void SetLowerPml4e(pt4e* pt4, uint64_t i, uint64_t e) {
  if (i >= kMirrorPeriod) PANIC("SetLowerPml4e: not an entry below 2^44");
  for (uint64_t c = 0; c < kColours; ++c) pt4[i + kMirrorPeriod * c].raw = e;
}

// The PDPT that maps virtual_address, from its PML4 entry; a missing one
// gets a fresh zeroed page (or a PANIC if no_alloc). The caller has
// disabled write protection.
static pt3e* Pdpt(pt4e* pt4, uint64_t virtual_address, bool no_alloc) {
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
      pt4[i].raw = e;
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
  uint64_t a = virtual_address & ~((kColours - 1) << kColourShift);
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
  {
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
  for (uint64_t i = 0; i < 512; ++i) table[i] = flags | (base + i * child_size);
  // The table's own entry: present and writable, user if the page was; the
  // pages below keep their own permissions.
  *entry = reinterpret_cast<uint64_t>(table) | 3 | (e & 4);
  // Same translations at a new page size: drop the large page from the TLB
  // in every alias (INVLPG also clears the paging-structure caches).
  FlushPage(virtual_address);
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
                bool cache_disable, bool writethrough, bool remap_ok,
                bool no_alloc) {
  if (virtual_address % 0x200000 != 0 || physical_address % 0x200000 != 0) {
    // PrintString("unaligned Map2MPage");
    for (;;);
  }
  auto pt4 = GetRootPageTable();
  DisableWriteProtection dwp;
  auto pt3 = Pdpt(pt4, virtual_address, no_alloc);
  auto pt3_ofs = (virtual_address >> (uint64_t)(12 + 9 * 2)) & 0x1FFULL;
  if (pt3[pt3_ofs].raw == 0) {
    if (no_alloc) {
      // PrintString("would allocate");
      for (;;);
    }
    pt3[pt3_ofs].raw = AllocatePages(1) | 3;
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
  pt2_2mb[pt2_ofs].raw = physical_address | kPageSizeBit | 3;
  pt2_2mb[pt2_ofs].page_level_cache_disable = cache_disable ? 1 : 0;
  pt2_2mb[pt2_ofs].page_level_writethrough = writethrough ? 1 : 0;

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
                bool cache_disable, bool writethrough, bool remap_ok,
                bool no_alloc) {
  auto pt4 = GetRootPageTable();
  DisableWriteProtection dwp;
  auto pt3 = Pdpt(pt4, virtual_address, no_alloc);
  auto pt3_ofs = (virtual_address >> (uint64_t)(12 + 9 * 2)) & 0x1FFULL;
  if (pt3[pt3_ofs].raw == 0) {
    if (no_alloc) {
      PANIC("would allocate");
    }
    pt3[pt3_ofs].raw = AllocatePages(1) | 3;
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
    pt2[pt2_ofs].raw = AllocatePages(1) | 3;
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
  pt1[pt1_ofs].raw = physical_address | 3;
  pt1[pt1_ofs].page_level_cache_disable = cache_disable ? 1 : 0;
  pt1[pt1_ofs].page_level_writethrough = writethrough ? 1 : 0;
  // LOAD_BEARING_PRINT(PrintString("mapped "));
  // LOAD_BEARING_PRINT(PrintUint64(virtual_address));
  // LOAD_BEARING_PRINT(PrintString(" to "));
  // LOAD_BEARING_PRINT(PrintUint64(physical_address));
  // LOAD_BEARING_PRINT(PrintString("\n"));
  // A changed entry (a remap) in every alias; a new one needs nothing.
  if (was_present) FlushPage(virtual_address);
  return (void*)(virtual_address);
}

void Set4kPageReadOnly(uint64_t virtual_address) {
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
  pt1[pt1_ofs].read_write = 0;
  // Else a colour alias of the page could stay writable in the TLB.
  FlushPage(virtual_address);
}
