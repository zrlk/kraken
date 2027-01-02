/*
 * x86-64 paging for the Kraken EFI stub: the 4-level page table entries
 * (amd64_page_directory, pt4e..pt1e, pt2e_2mb), the current root table
 * (GetRootPageTable) and CR0.WP (DisableWriteProtection). Implementation in
 * x64_mmu.cc.
 */
#ifndef KRAKEN_EFI_X64_MMU_H_
#define KRAKEN_EFI_X64_MMU_H_

#include <stdint.h>  // clang's own header

#include "debug.h"
#include "ord_cpu_x64.h"  // WpOffIrq, WpRestoreIrq
#include "x64.h"  // readcr0, writecr0, readcr3

/// the first three levels in the amd64 page table look identical to one
/// another:
typedef struct __attribute__((packed)) amd64_page_directory_s {
  union {
    struct {
      uint64_t present : 1;
      uint64_t read_write : 1;       /// if 0, writes may not be allowed to the
                                     /// region controlled by this entry
                                     /// (depends on CPL and CR0.WP (sec 4.6))
      uint64_t user_supervisor : 1;  /// if 0, accesses to the region with CPL=3
                                     /// are refused (4.6)
      uint64_t page_level_writethrough : 1;   /// (4.9)
      uint64_t page_level_cache_disable : 1;  /// (4.9)
      uint64_t accessed : 1;  /// indicates if this entry has been used for
                              /// linear access translation (4.8)
      uint64_t ignored_0 : 1;
      uint64_t is_2mb_pt2e : 1;  /// must be 0; if 1 and this is a pt2e, it's a
                                 /// 2mb
                                 /// page
      uint64_t ignored_1 : 4;
      uint64_t ptr_shr_12 : 41;  /// phys address of page-aligned next level,
                                 /// shifted
                                 /// right by 12 bits
      uint64_t ignored_2 : 10;
      uint64_t execute_disable : 1;  /// if 1 and IA32_EFER.NXE, disallow insn
                                     /// fetches from the region (otherwise must
                                     /// be 0)
    };
    uint64_t raw;
  };
} amd64_page_directory;

typedef amd64_page_directory pt4e;  // 512GB
typedef amd64_page_directory pt3e;  // 1GB
typedef amd64_page_directory pt2e;  // 2MB

typedef struct __attribute__((packed)) pt2e_2mb_s {
  union {
    struct {
      uint64_t present : 1;
      uint64_t read_write : 1;                /// see above (region here is 2MB)
      uint64_t user_supervisor : 1;           /// see above
      uint64_t page_level_writethrough : 1;   /// (4.9)
      uint64_t page_level_cache_disable : 1;  /// (4.9)
      uint64_t
          accessed : 1;  /// indicates whether software has accessed this page
      uint64_t
          dirty : 1;  /// indicates whether software has written to this page
      uint64_t one_0 : 1;   /// must be 1 (if not, this is actually a pde_s)
      uint64_t global : 1;  /// if CR4.PGE=1, determines if translation is
                            /// global
                            /// (4.10); ignored otherwise
      uint64_t ignored_0 : 3;
      uint64_t pat : 1;  /// controls memory type (4.9)
      uint64_t zero_0 : 8;
      uint64_t ptr_shr_21 : 32;  /// physical address of the page, shr 21.
      uint64_t ignored_1 : 10;
      uint64_t execute_disable : 1;  /// see above
    };
    uint64_t raw;
  };
} pt2e_2mb;

/// 4KB pages live underneath PDEs.
typedef struct __attribute__((packed)) pt1e_s {
  union {
    struct {
      uint64_t present : 1;
      uint64_t read_write : 1;                /// see above (region here is 4KB)
      uint64_t user_supervisor : 1;           /// see above
      uint64_t page_level_writethrough : 1;   /// (4.9)
      uint64_t page_level_cache_disable : 1;  /// (4.9)
      uint64_t
          accessed : 1;  /// indicates whether software has accessed this page
      uint64_t
          dirty : 1;     /// indicates whether software has written to this page
      uint64_t pat : 1;  /// controls memoty type (4.9)
      uint64_t global : 1;  /// if CR4.PGE=1, determines if translation is
                            /// global
                            /// (4.10); ignored otherwise
      uint64_t ignored_0 : 3;
      uint64_t ptr_shr_12 : 41;  /// phys address of the page, shr 12
      uint64_t ignored_1 : 10;
      uint64_t execute_disable : 1;  /// see above
    };
    uint64_t raw;
  };
} pt1e;

static inline pt4e* GetRootPageTable() {
  uint64_t cr3 = readcr3();
  return (pt4e*)(cr3 & ~0x7FFULL);
}

// CR0.WP off for a page-table write, with interrupts masked meanwhile: units
// run at CPL 0, so a handler taken while WP is clear could write a read-only
// page (the unit's routine table). Both are put back as they were.
// StoreAndRestore(entry, value) ends the scope early: the entry written
// whole, then WP and IF put back, in one routine (PteStoreWpRestoreIrq,
// ord_x64.asm), so a scope's last table write costs no call of its own
// (Map4kPage, Map2MPage, Unmap4kPage, Set4kPageReadOnly, Map4kPageFlags).
// After it no table may be written in the scope (WP is set again), and the
// destructor does nothing.
struct DisableWriteProtection {
  DisableWriteProtection() { rflags = WpOffIrq(&cr0); }
  ~DisableWriteProtection() {
    if (!restored) WpRestoreIrq(cr0, rflags);
  }
  void StoreAndRestore(uint64_t* entry, uint64_t value) {
    PteStoreWpRestoreIrq(entry, value, cr0, rflags);
    restored = true;
  }
  uint64_t cr0;
  uint64_t rflags;
  bool restored = false;
};

extern uint64_t gApBootstrapAddress;

// Expensive and cheerful memory management.
uint64_t AllocatePages(uint64_t pages);
/* The block AllocatePages takes pages from: [*lo, *hi), fixed by InitMMU. */
void PageBlockBounds(uint64_t* lo, uint64_t* hi);
/* Pages AllocatePages can still hand out from its block. Any CPU. */
uint64_t BumpPagesLeft();
/* Prints "bump: block LO-HI, used U pages, left L pages" (the bump's
   use at a unit's end is the evidence for its cap). Any CPU. */
void BumpReport();
/* The RAM the memory map InitMMU saw describes, in bytes: the types the
   firmware or the stub uses as memory (loader, boot- and runtime-services
   code and data, conventional, ACPI reclaim and NVS), whether or not the
   stub may allocate it. The base of the page allocator's reserve. */
uint64_t RamBytes();
/* (PageAllocatorBusy, whether AllocatePages or Map4kPage was running on
   any CPU, is removed: nothing called it, and its count was a word every
   CPU wrote; x64_mmu.cc.) */
/* Lower-half addresses from a bump allocator that never goes past 2^44 -
   4096 (a PANIC): shared memory ends there (start.h, "Placement"). */
uint64_t AllocateVirtualAddress(uint64_t pages);
/* Whether `bytes` from `from` stay below the lower-half bound. */
bool LowerBumpFits(uint64_t from, uint64_t bytes);
/* Checks LowerBumpFits at the bound's edges and prints "lower half: bump
   allocator at A, bounded by B: ok" (or FAILED). */
void LowerBumpSelfTest();
uint64_t Allocate2MVirtualAddress(uint64_t pages);
/* Virtual addresses in the upper half (bit 47 set), which is not mirrored
   and never carries colour: for thread-private memory and the device
   mappings handed to a unit (start.h, "Placement"). AllocateVirtualAddress
   hands out lower-half addresses, for shared memory and the kernel's own. */
uint64_t AllocateUpperVirtualAddress(uint64_t pages);
/* Whether the PML4 entry that maps virtual_address is empty: StackPoolInit
   checks that the firmware left the stack pool's entries empty, as
   MirrorLowerHalf checks the other windows' (a read only). */
bool Pml4EntryEmpty(uint64_t virtual_address);
uint64_t PhysicalAddressForVirtualAddress(uint64_t virtual_address);
/* The memory type of a page Map4kPage or Map2MPage maps. The entry's PAT
   bit stays clear, and PCD and PWT select (SDM Table 14-11) PAT entry 0,
   write-back, or entry 3, strong uncacheable, under kKrakenPat (x64.h).
   Entries 1 (WT) and 2 (UC-) cannot be asked for: UC- is not a type the
   MTRRs leave alone (an MTRR WC or WP range makes it WC, SDM Table 14-7),
   so a register window mapped with it could become write-combining. */
enum class PageType {
  kWriteBack,    // PCD=0 PWT=0: PAT entry 0, WB
  kUncacheable,  // PCD=1 PWT=1: PAT entry 3, UC
};
void* Map2MPage(uint64_t virtual_address, uint64_t physical_address,
                PageType type, bool remap_ok = false, bool no_alloc = false);
void* Map4kPage(uint64_t virtual_address, uint64_t physical_address,
                PageType type, bool remap_ok = false, bool no_alloc = false);
/* Whether the 4 KB page at virtual_address is mapped by a present 4 KB
   entry (a walk that never allocates or faults). */
bool IsMapped4k(uint64_t virtual_address);
/* Upper half only (stack window: stack_x64.cc): clears the 4 KB entry for
   virtual_address and invalidates it in this CPU's TLB; returns the
   physical page it mapped, or 0 if none was present. Other CPUs' TLBs are
   not shot down: the caller makes sure no other CPU uses the page (the
   stack window never unmaps; stack_x64.cc's THREAD_NEG=keep_unmap does). */
uint64_t Unmap4kPage(uint64_t virtual_address);
/* Reads the MTRRs (SDM 14.11) and refuses (panics) if a write-combining
   range overlaps the memory map InitMMU saw or the local APIC's page: MTRR
   WC turns the WB of the firmware's tables, and UC-, into WC (SDM Table
   14-7). The framebuffer needs no check: PAT WC is WC under every MTRR
   type. */
void CheckMtrrs();

/* Whether a page of [lo, hi) lies in a range of the memory map InitMMU saw
   (the one ExitBootServices accepted) that the stub may allocate or itself
   occupies: conventional memory, boot-services code or data, loader code or
   data (UEFI 2.10, 7.2, EFI_MEMORY_TYPE 1-4 and 7). If so, *type and *at
   are the first such range's type and the first such page. True also if
   InitMMU saw no map. */
bool MemoryMapMayHandOut(uint64_t lo, uint64_t hi, uint32_t* type, uint64_t* at);

/* The type of the range of that memory map holding the page at a, or
   0xFFFFFFFF if none does. Reserved (0) and the other types not counted
   above are no reason to refuse. */
uint32_t MemoryMapTypeOf(uint64_t a);
/* The i-th descriptor (from 0) of that memory map: false past its end (or
   if InitMMU saw no map), else its type, first byte and page count. For
   FrameAllocInit (frame_alloc_x64.h), which walks the map once. */
bool MemoryMapEntry(uint64_t i, uint32_t* type, uint64_t* start, uint64_t* pages);
/* Finds a present leaf entry (a 4 KB, 2 MB or 1 GB page) in the live page
   tables that selects one of the PAT entries in index_mask (bit i: entry
   i; SDM 14.12.3); on success sets the page's address, the entry and the
   PAT entry it selects, and returns true. */
bool FindPatIndexUser(uint8_t index_mask, uint64_t* virtual_address,
                      uint64_t* entry, unsigned* index);
/* Remaps the identity-mapped [address, address + size), rounded out to
   whole pages, write-combining (PAT entry kPatWcIndex), in place: the pages
   keep their virtual addresses, so no second mapping of them exists. 1 GB
   and 2 MB pages around the range are split. The order is the one SDM
   14.12.4 gives for turning a cacheable mapping into WC: the old entries
   not present, their TLB entries flushed, the new entries, then WBINVD.
   Call with interrupts masked, before the APs start, with IA32_PAT already
   holding kKrakenPat; nothing may touch the range meanwhile. */
void MapWriteCombining(uint64_t address, uint64_t size);
/* Whether every page of [lo, hi) (whole pages) is mapped at its own
   address (virtual = physical), writable, with PAT entry 0 (write-back
   under kKrakenPat), in the live page tables. */
bool IdentityMappedWriteBack(uint64_t lo, uint64_t hi);
/* Clears the writable bit of a page Map4kPage mapped. Supervisor writes
   fault on it only while CR0.WP is set, which the boot CPU sets at hand-off
   (SetWriteProtect, stub_x64.cc) and the other CPUs at start-up
   (ap_entry.asm). */
void Set4kPageReadOnly(uint64_t virtual_address);
/* Makes a page that is already mapped (the firmware's identity map, say) read-only and, on a CPU
   with NX, execute-disable, keeping the rest of its leaf: the translation, the memory type and the
   other bits stay as they were. A 1 GB or 2 MB page around it is split first, the other pages
   keeping their entries; PANICs if the page is not mapped. Writes through it then fault while
   CR0.WP is set, and fetches while EFER.NXE is (which every CPU sets on a CPU with NX). */
void SetPageReadOnlyNoExecute(uint64_t virtual_address);

/* The mirrored lower half (x64_mmu.cc): makes PML4 entry i + 32c equal to
   entry i for i < 32 and c = 0..7, so that the colour bits 46:44 of a
   lower-half address do not change its translation. Called once, after
   ExitBootServices and before anything is mapped; refuses to boot, with
   one line saying why, if the firmware's identity map reaches 2^44 or its
   PML4 entries 32..255 are not zero or copies already. */
void MirrorLowerHalf();
/* Writes a word of heap_page (lower half, below 2^44) through each colour
   1..7 and reads it back through colour 0 and another colour, and checks
   that the PML4 is periodic; prints one summary line and restores the
   word. True if nothing failed. */
bool MirrorSelfTest(uint64_t heap_page);

/* UNIT_PERMS=1 (build.sh): the raw unit's pages are mapped by their
   PT_LOAD flags, so that no unit page is writable and executable: the
   executable segment read-only and executable, a read-only segment
   read-only and execute-disable, a writable segment writable and
   execute-disable (its routine-table page then read-only, as always); a
   segment both writable and executable is refused at load. Execute-disable
   needs EFER.NXE, which every CPU sets (CheckW16 refuses a machine without
   NX). Read-only binds the unit (CPL 0) through CR0.WP; the kernel's few
   writes into unit text (GC_VERIFY_BP's int3s) clear WP around the store
   (DisableWriteProtection, per CPU, nesting). The colour aliases of the
   unit window share its leaf tables (MirrorLowerHalf), so one leaf write
   covers all eight; UnitPermsCheck reads every unit page's leaf through all
   eight aliases and refuses to boot (PANIC) on any page writable and
   executable, a leaf that disagrees with its segment, or aliases that
   differ. Without the knob the hooks are empty and the unit maps as before
   (every page writable and executable). */
constexpr uint64_t kPteWritable = uint64_t{1} << 1;
constexpr uint64_t kPteXd = uint64_t{1} << 63;
// Page-table entry bits and the MTRR MSRs, shared by x64_mmu.cc,
// mtrr_ram_x64.cc and LeafRaw below (constants and a pure function: nothing
// here stores).
constexpr uint64_t k2M = 1ULL << 21;
constexpr uint64_t k1G = 1ULL << 30;
// Bit 7: PS in a PDPT or PD entry (a 1 GB or 2 MB page), PAT in a PTE.
constexpr uint64_t kPageSizeBit = 1ULL << 7;
// PAT in a 1 GB or 2 MB page's entry.
constexpr uint64_t kLargePagePat = 1ULL << 12;
// The physical address bits of an entry (51:12).
constexpr uint64_t kAddressMask = 0x000FFFFFFFFFF000ULL;
// MTRRs (SDM 14.11.2): capabilities, default type, the first variable
// range's base MSR (base and mask MSR pairs follow it).
constexpr uint32_t kMtrrCapMsr = 0xFE;
constexpr uint32_t kMtrrDefTypeMsr = 0x2FF;
constexpr uint32_t kMtrrPhysBase0Msr = 0x200;
// The PAT entry a leaf entry selects: 4*PAT + 2*PCD + PWT, PAT being bit 7
// in a 4 KB page's entry and bit 12 in a 2 MB or 1 GB page's (SDM 14.12.3).
constexpr unsigned PatIndex(uint64_t e, bool large_page) {
  return (((e & (large_page ? kLargePagePat : kPageSizeBit)) != 0) ? 4 : 0) |
         (((e >> 4) & 1) << 1) | ((e >> 3) & 1);
}
/* The 4 KB leaf entry that maps virtual_address in the live tables, or 0
   when none does (a walk that never allocates, splits or faults). */
uint64_t Leaf4kRaw(uint64_t virtual_address);
/* The leaf entry (4 KB, 2 MB or 1 GB page) that maps virtual_address in the
   live tables, with *bytes set to its page size, or 0 when none does (a
   read-only walk that never allocates, splits or faults, as Leaf4kRaw). */
static inline uint64_t LeafRaw(uint64_t virtual_address, uint64_t* bytes) {
  auto* t = reinterpret_cast<const uint64_t*>(GetRootPageTable());
  for (int shift = 39;; shift -= 9) {
    uint64_t e = t[(virtual_address >> shift) & 0x1FF];
    if ((e & 1) == 0) return 0;
    if (shift == 12 || (shift < 39 && (e & kPageSizeBit) != 0)) {
      *bytes = uint64_t{1} << shift;
      return e;
    }
    t = reinterpret_cast<const uint64_t*>(e & kAddressMask);
  }
}
#if defined(KRAKEN_UNIT_PERMS) && KRAKEN_UNIT_PERMS
/* Map4kPage, then the leaf's R/W := PF_W (bit 1 of p_flags) and XD := not
   PF_X (bit 0). */
void* Map4kPageFlags(uint64_t virtual_address, uint64_t physical_address, PageType type,
                     uint32_t p_flags);
void UnitPermsCheck(const uint8_t* elf, uint64_t base);  // unit_perms_x64.cc
void UnitPermsApCheck();                                 // unit_perms_x64.cc
void UnitPermsTest();                                    // unit_perms_x64.cc (UNIT_PERM_SELFTEST)
#define KRAKEN_UNIT_MAP(va, pa, p_flags) Map4kPageFlags(va, pa, PageType::kWriteBack, p_flags)
#define KRAKEN_UNIT_WX_REFUSE(p_flags)                     \
  if (((p_flags) & (kPfW | kPfX)) == (kPfW | kPfX)) {    \
    return RefuseRawUnit("a PT_LOAD segment is writable and executable"); \
  }
#define KRAKEN_UNIT_PERMS_HOOK(elf, base) UnitPermsCheck(elf, base)
#define KRAKEN_UNIT_PERMS_AP() UnitPermsApCheck()
#define KRAKEN_UNIT_PERMS_TEST() UnitPermsTest()
#define KRAKEN_UNIT_TEXT_WRITE DisableWriteProtection unit_text_dwp;
#else
#define KRAKEN_UNIT_MAP(va, pa, p_flags) Map4kPage(va, pa, PageType::kWriteBack)
#define KRAKEN_UNIT_WX_REFUSE(p_flags)
#define KRAKEN_UNIT_PERMS_HOOK(elf, base)
#define KRAKEN_UNIT_PERMS_AP()
#define KRAKEN_UNIT_PERMS_TEST()
#define KRAKEN_UNIT_TEXT_WRITE
#endif

/* A unit request's page tables for [virtual_address, +bytes) (lower half
   below 2^44, or upper half; as Map4kPage would make them): every missing
   PML4 entry's PDPT, page directory and page table on the way, each a zeroed
   page from the page allocator (PageAllocForUnit). The tables missing are
   counted first, then PagesAvailableForUnit(data_pages + tables) is checked
   once (data_pages: the caller's own pages for the range, which it takes
   after), then the table pages are taken outside the page-table lock, all
   or none, and linked; any left over (another CPU's request linked some
   meanwhile) go back. True: Map4kPage there then takes nothing (tables are
   never freed). False: refused, nothing linked or taken (the check is not a
   reservation, so a later take of the caller's own may still be refused), or
   the range holds a large page. Cost: none when every table is there (one
   walk under the lock); else one page-allocator take per table missing, one
   per 2 MiB step first touched. Any CPU; takes the page-table lock, never
   while it holds the page allocator's. */
bool UnitTablesTake(uint64_t virtual_address, uint64_t bytes, uint64_t data_pages);
/* The kernel's form of UnitTablesTake, for a kernel request after boot that
   maps where no unit request linked the tables (AllocSlot's kernel slot):
   the same walk, count and link, its pages from PageAlloc, which may use the
   reserve and PANICs when memory is exhausted, so never the boot bump. False
   only where UnitTablesTake's walk is (a large page or a colour alias, or
   before the lower half is mirrored). Same locks as UnitTablesTake. */
bool KernelTablesTake(uint64_t virtual_address, uint64_t bytes);
/* Bump pages the raw unit's load may still take (BumpPagesLeft() less the
   kernel's floor, 0 below it): LoadRawUnit's check, at boot. Any CPU. */
uint64_t BumpPagesForUnit();
/* The bump pages LoadRawUnit's check compares its need with: the window's pages and tables, and the
   tables the identity splits of its read-only data and text may take. LOAD_BUMP_NEG=identity (build.sh,
   test only): one page fewer than both, so the window's need alone fits and only the identity
   term refuses the unit. */
#if defined(KRAKEN_LOAD_BUMP_IDENTITY_NEG) && KRAKEN_LOAD_BUMP_IDENTITY_NEG
#define KRAKEN_LOAD_BUMP_PAGES(window, identity) ((window) + (identity) - 1)
#else
#define KRAKEN_LOAD_BUMP_PAGES(window, identity) BumpPagesForUnit()
#endif
#ifndef KRAKEN_LOAD_BUMP_NEG
#define KRAKEN_LOAD_BUMP_NEG 0  // LOAD_BUMP_NEG=refuse (build.sh): LoadRawUnit's bump check refuses
#endif
#if defined(KRAKEN_THREAD_NEG) && KRAKEN_THREAD_NEG == 26
void TablesNegArmForTest();  // THREAD_NEG=bump_floor_stack (x64_mmu.cc)
#define KRAKEN_TABLES_NEG_ARM() TablesNegArmForTest();
#else
#define KRAKEN_TABLES_NEG_ARM()
#endif

// The memory type of the RAM the stub hands out (mtrr_ram_x64.cc):
// this CPU's MTRR type of every in-scope memory-map range is WB or WT
// (skipped under a hypervisor), and, on the BSP (bsp true), every leaf over
// those ranges is present, identity and WB by the PAT. Refuses (PANIC) unless
// built with KRAKEN_MTRR_REFUSE=0. The BSP calls it once the maps are final
// (after MapWriteCombining, before FrameAllocInit); each AP before it joins.
void CheckRamTypes(uint32_t cpu, bool bsp);
// The RAM type check's summary at the unit's end (HaltUnit, runtime_x64.cc):
// one line, "mtrr ram check: at the end: cpus N/M, mtrr checked C, refusals
// R", N the CPUs that ran CheckRamTypes of the M started, C those whose MTRRs
// were evaluated (0 under a hypervisor), R the refusal lines printed. Each CPU
// counts before the unit starts (an AP before it joins), so nothing waits.
void ReportRamTypes();

// The collector's S-sized tables are no longer in the bump: they are the side maps (sidemap_x64.h),
// taken from frames and sized after SetupApLapics from the CPUs it took, so the bump's need has no
// collector term and no CPU check.
#define KRAKEN_BUMP_CONST constexpr
#define KRAKEN_BUMP_COLLECTOR_ADD
#define KRAKEN_BUMP_CPU_CHECK()

#include "sidemap_x64.h"  // the collector's side maps (KRAKEN_SIDEMAP, SideMapSlot, KRAKEN_BUMP_HEAP_TERM)

/* Once per boot, at setup, before the APs are released (a PANIC after
   SmpApsReleased, or on a second call): [virtual_address, virtual_address
   + bytes), whole 1 GiB slots of the lower half below 2^44 that nothing
   has mapped yet (a PANIC if a slot
   already has a page directory), gets a PDPT entry and a zeroed page
   directory per slot, from AllocatePages (a PDPT, and its PML4 entries
   through SetLowerPml4e, where missing). Afterwards Map2MPage with no_alloc
   maps a 2 MiB leaf there without taking a table, and Unmap2MPage clears
   one; no table of the range is ever freed. The range is the only one
   Unmap2MPage accepts; it reads the range without the page-table lock,
   which is sound because the range is written once, before the APs run. */
void PrebuildLowerTables(uint64_t virtual_address, uint64_t bytes);
/* Inside PrebuildLowerTables's range only (2 MiB-aligned, uncoloured; a
   PANIC otherwise): clears the 2 MiB leaf entry for virtual_address under the
   page-table lock and invalidates its page in all 8 colour aliases in this
   CPU's TLB; returns the physical page it mapped, or 0 if no present 2 MiB
   leaf maps it. No table is allocated, split or freed. Other CPUs' TLBs are
   not shot down: the caller retires the address under rule L (TlbRetire)
   and reuses it, or its frame, only once TlbAllFlushedSince holds. */
uint64_t Unmap2MPage(uint64_t virtual_address);

#endif  // KRAKEN_EFI_X64_MMU_H_
