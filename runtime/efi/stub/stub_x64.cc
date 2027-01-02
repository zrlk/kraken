/*
 * Kraken EFI stub, x86-64 part (see stub.cc): the AP startup code, port I/O,
 * TSC calibration (InitPlatform) and the final halt (entry.asm).
 */
#include "acpi.h"
#include "pci.h"
#include "pci_x64.h"
#include "dmar_x64.h"
#include "devmem_x64.h"
#if KRAKEN_DEVMEM_SELFTEST || KRAKEN_DEVMEM_TIMING
#include "devmem_selftest_x64.h"
#endif
#if KRAKEN_IR_SELFTEST == 1 || KRAKEN_IR_SELFTEST == 3
#include "ir_selftest_x64.h"
#elif KRAKEN_IR_SELFTEST == 2
#include "ir_forge_x64.h"
#endif
#include "board_check_x64.h"
#include "stub.h"
#include "x64_mmu.h"
#include "x64.h"
#include "runtime_x64.h"  // and HeapBudgetWarn (heap_budget_x64.cc)
#include "stack_x64.h"  // StackPoolInit, StackFaultWhere
#include "zero_x64.h"  // ZeroersStartHere
#include "thread_x64.h"  // ThreadTimerArm, ThreadTimerDisarm (defined here)
#include "windows_x64.h"  // kUnitWindowBase, kUnitWindowBytes
#include "gctab_x64.h"
#include "rseq_x64.h"  // RseqLoad, RseqDescVersionOk
#include "irq_x64.h"
#include "line_x64.h"
#include "ord_x64.h"  // IoApicRead, IoApicWrite
#include "smp_ord_x64.h"  // XapicIpiSend: the xAPIC set's IPI
#include "frame_alloc_x64.h"
#include "heap_x64.h"  // HeapSetup: S, the small-object heap
#include "page_alloc_x64.h"
#include "line_cap_selftest_x64.h"  // KRAKEN_LINE_CAP_SETUP (empty without LINE_CAP_TEST)
#if KRAKEN_LINE_SELFTEST
#include "line_selftest_x64.h"
#endif
#if KRAKEN_THREAD_SELFTEST >= 2 || KRAKEN_THREAD_COMPUTE
#include "thread_selftest_x64.h"
#endif
#if KRAKEN_DB_SELFTEST
#include "db_selftest_x64.h"
#endif
#if KRAKEN_TIMER_SELFTEST
#include "timer_selftest_x64.h"
#endif
#include "start.h"
#include "debug.h"
#include "imgb_x64.h"  // KRAKEN_IMGB_*: empty without IMGB=1 (build.sh)
/* entry.asm (NASM): cli, then hlt in a loop. */
extern "C" [[noreturn]] void kraken_halt();

void halt_forever() { kraken_halt(); }

extern "C" [[noreturn]] void EnterRuntime(uint64_t gcpus_addr, uint64_t cpu_record_size);

#if !defined(KRAKEN_AP_ENTRY)
#error "build with runtime/efi/build.sh: it defines the AP startup code's path"
#endif
__asm__(
    ".section .rdata,\"dr\"\n"
    ".p2align 4\n"
    ".globl ApBootstrap\n"
    "ApBootstrap:\n"
    ".incbin \"" KRAKEN_AP_ENTRY
    "\"\n"
    ".globl ApBootstrapEnd\n"
    "ApBootstrapEnd:\n"
    ".text\n");
extern "C" const uint8_t ApBootstrap[];
extern "C" const uint8_t ApBootstrapEnd[];

/* The raw unit, an ELF executable of `scc --host raw`, whose path build.sh
   passes (RAW_UNIT; by default runtime/efi/units/lvb/hello/raw, hello1.w as a
   product unit, uncertified; see Scc/RELEASE.md): RawUnit to RawUnitEnd,
   read-only, the file byte for byte. LoadRawUnit maps its read-only
   segments in place, 4 KiB page by 4 KiB page, so the buffer must be page
   aligned (kRawUnitAlign), which InitPlatform checks (CheckRawUnitAligned).
   The offset in the image is 16 KiB aligned here and the x64 image is
   linked with /align:16384 (build.sh); edk2 (OVMF) honours that section
   alignment, but some board firmware places the image only page aligned
   (seen on a board: raw_unit 0x1042e000), and nothing needs more than a
   page. RAW_UNIT_MISALIGN (build.sh, a test knob) moves RawUnit 4 KiB (1)
   or 2 KiB (2) off the 16 KiB boundary. As with ApBootstrap, take the
   length as RawUnitEnd - RawUnit where it is used. */
#if !defined(KRAKEN_RAW_UNIT)
#error "build with runtime/efi/build.sh: it defines the raw unit's path"
#endif
#if !defined(KRAKEN_RAW_UNIT_MISALIGN)
#define KRAKEN_RAW_UNIT_MISALIGN 0
#endif
#if KRAKEN_RAW_UNIT_MISALIGN == 1
#define KRAKEN_RAW_UNIT_PAD ".space 4096\n"
#elif KRAKEN_RAW_UNIT_MISALIGN == 2
#define KRAKEN_RAW_UNIT_PAD ".space 2048\n"
#else
#define KRAKEN_RAW_UNIT_PAD ""
#endif
__asm__(
    ".section .rdata,\"dr\"\n"
    ".p2align 14\n"  // 16 KiB in the image (see above; the check needs only kRawUnitAlign)
    KRAKEN_RAW_UNIT_PAD
    ".globl RawUnit\n"
    "RawUnit:\n"
    ".incbin \"" KRAKEN_RAW_UNIT
    "\"\n"
    ".globl RawUnitEnd\n"
    "RawUnitEnd:\n"
    ".text\n");
extern "C" const uint8_t RawUnit[];
extern "C" const uint8_t RawUnitEnd[];
constexpr uint64_t kRawUnitAlign = 4096;  // LoadRawUnit maps it page by page

// Refuses a raw unit (LoadRawUnit): says why, and returns nullptr.
static const uint8_t* RefuseRawUnit(const char* why) {
  DisplayString("raw unit refused: ");
  DisplayString(why);
  DisplayString("\n");
  return nullptr;
}

// Loads the raw unit b[0 .. size), an x86-64 ELF executable of
// `scc --host raw` (linked by Scc/Test/rtl/board/raw.ld), and returns its entry
// point (e_entry: scc_rt_main, raw.ld's ENTRY), or refuses it (says why and
// returns nullptr).
//
// The unit is mapped in the unit window (windows_x64.h), from its base,
// with its segments' relative layout, so that its code reaches the rest of
// the unit, its routine table included, RIP-relative. There is one unit
// window, so a second unit is refused.
// Each read-only segment is mapped onto the buffer's own pages, in place;
// the writable segment is copied into fresh zeroed pages, since its first
// 4 KiB are the unit's routine table (SccUnitKabi), which the kernel fills.
//
// The table is found from the program headers, at the start of the first
// writable PT_LOAD segment, where raw.ld puts it: a loader reads the program
// headers anyway, while the section headers and the symbol scc_kabi are not
// needed to run an executable and may be stripped (under DOMAINS: dom_unit_x64.h). A unit linked otherwise
// has no magic there, or a table that is not file-backed, and is refused.
// Everything is checked in the buffer before anything is mapped: the ELF
// header, each PT_LOAD's page alignment and bounds, the table's segment
// (4 KiB aligned, at least 4 KiB in the file) and the table (CheckUnitKabi).
// The table is then filled through the new mapping and its page made
// read-only; it holds nothing else (the section is padded to 4 KiB). Its
// identity mapping is made read-only and execute-disable too under DOMAINS
// (KRAKEN_KABI_RO_IDENTITY). The pages of a read-only, non-executable
// segment (where the GC tables lie) are made read-only at the unit window,
// and read-only and execute-disable at their identity address, whatever
// UNIT_PERMS is (SccGcLoadMaps,
// gctab_x64.cc, checks both); the text's pages are made read-only and
// execute-disable at their identity address too, whatever UNIT_PERMS is
// (SccGcLoadMaps checks it, so a writable text segment is refused); every
// other page is mapped as KRAKEN_UNIT_MAP gives it (x64_mmu.h).
static bool gRawUnitLoaded = false;  // the unit window is taken
static const uint8_t* LoadRawUnit(const uint8_t* b, uint64_t size) {
  if (gRawUnitLoaded) return RefuseRawUnit("one unit window; a unit is loaded already");
  auto u16 = [&](uint64_t o) { return *reinterpret_cast<const uint16_t*>(b + o); };
  auto u32 = [&](uint64_t o) { return *reinterpret_cast<const uint32_t*>(b + o); };
  auto u64 = [&](uint64_t o) { return *reinterpret_cast<const uint64_t*>(b + o); };
  constexpr uint64_t kPage = 4096;
  constexpr uint32_t kPtLoad = 1, kPfX = 1, kPfW = 2;
  // "\x7fELF", 64-bit (ELFCLASS64), little-endian, EM_X86_64.
  if (size < 64 || u32(0) != 0x464C457F || b[4] != 2 || b[5] != 1 ||
      u16(0x12) != 62) {
    return RefuseRawUnit("not an x86-64 ELF executable");
  }
  // The read-only segments are mapped onto the buffer's pages.
  if (reinterpret_cast<uint64_t>(b) % kPage != 0) {
    return RefuseRawUnit("its buffer is not page aligned");
  }
  uint64_t entry = u64(0x18), phoff = u64(0x20); KRAKEN_DOM_UNIT_SHDRS(b, size)
  uint16_t phentsize = u16(0x36), phnum = u16(0x38);
  if (phentsize < 56 || phoff > size || uint64_t{phnum} * phentsize > size - phoff) {
    return RefuseRawUnit("program headers out of the file");
  }
  auto ph = [&](uint16_t i) { return phoff + uint64_t{i} * phentsize; };
  // The unit's extent [lo, hi), its alignment, the table's segment and
  // whether an executable segment holds the entry point.
  uint64_t lo = ~uint64_t{0}, hi = 0, align = kPage;
  uint64_t kabi_offset = 0, kabi_vaddr = 0;
  bool have_kabi = false, have_entry = false;
  // The one executable segment (the GC reader records one code range).
  uint64_t code_vaddr = 0, code_filesz = 0, n_code = 0, wpages = 0;  // wpages: the bump's writable pages
  uint64_t idtables = 0;  // the tables the identity splits of the read-only data and text may take (below)
  for (uint16_t i = 0; i < phnum; ++i) {
    if (u32(ph(i)) != kPtLoad) continue;
    uint32_t flags = u32(ph(i) + 4);
    uint64_t offset = u64(ph(i) + 8), vaddr = u64(ph(i) + 16);
    uint64_t filesz = u64(ph(i) + 32), memsz = u64(ph(i) + 40);
    uint64_t p_align = u64(ph(i) + 48); if ((flags & kPfW) != 0) wpages += (memsz + kPage - 1) / kPage;
    // A non-writable segment's pages (read-only data and text) are made read-only at their identity
    // address: its bytes touch at most memsz/2M + 2 firmware 2 MiB pages and memsz/1G + 2 1 GiB
    // pages, and splitting each takes one table.
    if ((flags & kPfW) == 0) idtables += memsz / 0x200000 + memsz / 0x40000000 + 4;
    if (offset % kPage != 0 || vaddr % kPage != 0 || vaddr < hi) {
      return RefuseRawUnit("a PT_LOAD segment is not page aligned or overlaps another");
    }
    if (offset > size || filesz > size - offset || filesz > memsz ||
        vaddr > (uint64_t{1} << 32) || memsz > (uint64_t{1} << 32)) {
      return RefuseRawUnit("a PT_LOAD segment is out of the file");
    }
    if ((flags & kPfW) == 0 && memsz != filesz) {
      return RefuseRawUnit("a read-only PT_LOAD segment has zero-filled bytes");
    } KRAKEN_UNIT_WX_REFUSE(flags)
    if ((p_align & (p_align - 1)) != 0 || p_align > (uint64_t{1} << 30)) {
      return RefuseRawUnit("a PT_LOAD segment's alignment is not a power of two");
    }
    if (p_align > align) align = p_align;
    if (lo > vaddr) lo = vaddr;
    hi = (vaddr + memsz + kPage - 1) & ~(kPage - 1);
    if ((flags & kPfW) != 0 && !have_kabi) {
      if (filesz < kSccUnitKabiAlign) {
        return RefuseRawUnit("its writable segment is shorter than a routine table");
      }
      have_kabi = true;
      kabi_offset = offset;
      kabi_vaddr = vaddr;
    }
    if ((flags & kPfX) != 0 && entry >= vaddr && entry < vaddr + filesz) {
      have_entry = true;
    }
    if ((flags & kPfX) != 0) {
      ++n_code;
      code_vaddr = vaddr;
      code_filesz = filesz;
    }
  }
  if (n_code != 1) {
    return RefuseRawUnit("it has not exactly one executable segment (the "
                         "GC table reader records one code range)");
  }
  if (!have_kabi) return RefuseRawUnit("no writable segment, so no routine table");
  if (!have_entry) return RefuseRawUnit("its entry point is in no executable segment"); KRAKEN_DOM_UNIT_KABI(b + kabi_offset)
  if (!CheckUnitKabi(reinterpret_cast<const SccUnitKabi*>(b + kabi_offset))) {
    return nullptr;  // CheckUnitKabi said why
  }
  // The unit's vaddr v is at base + v, with base + lo the unit window's
  // base (windows_x64.h), which is `align` aligned.
  lo &= ~(align - 1);
  if (hi - lo > kUnitWindowBytes) return RefuseRawUnit("it does not fit in the unit window");
  if (kUnitWindowBase % align != 0) {
    return RefuseRawUnit("its alignment is larger than the unit window's");
  }
  uint64_t base = kUnitWindowBase - lo;
  const uint64_t window_need = wpages + (hi - lo) / 0x200000 + (hi - lo) / 0x40000000 + 4;
  if (window_need + idtables + KRAKEN_LOAD_BUMP_NEG > KRAKEN_LOAD_BUMP_PAGES(window_need, idtables)) {
    return RefuseRawUnit("the boot bump cannot hold its writable pages and their page tables");
  }
  gRawUnitLoaded = true;
  DisplayString("raw unit mapped at ");
  DisplayUint64(kUnitWindowBase);
  DisplayString(" - ");
  DisplayUint64(kUnitWindowBase + (hi - lo));
  DisplayString(" (unit window)\n");
  for (uint16_t i = 0; i < phnum; ++i) {
    if (u32(ph(i)) != kPtLoad) continue;
    bool writable = (u32(ph(i) + 4) & kPfW) != 0;
    uint64_t offset = u64(ph(i) + 8), vaddr = u64(ph(i) + 16);
    uint64_t filesz = u64(ph(i) + 32), memsz = u64(ph(i) + 40);
    for (uint64_t p = 0; p < memsz; p += kPage) {
      uint64_t phys;
      if (writable) {
        phys = AllocatePages(1);  // zeroed, identity-mapped
        if (p < filesz) {
          uint64_t n = filesz - p < kPage ? filesz - p : kPage;
          memcpy(reinterpret_cast<void*>(phys), b + offset + p, n);
        }
      } else {
        phys = PhysicalAddressForVirtualAddress(
            reinterpret_cast<uint64_t>(b + offset + p));
      }
      KRAKEN_UNIT_MAP(base + vaddr + p, phys, u32(ph(i) + 4));
      // Read-only data: read-only at the unit window, and read-only and execute-disable at its
      // identity address (a firmware large page split first, the rest of the leaf kept), as
      // KabiTableIdentityReadOnly does for the routine table. Text: read-only and execute-disable
      // at its identity address the same way (the unit runs only at the window). UNIT_RO_NEG
      // (build.sh, test only) leaves the read-only data's identity step (1), its window step (2,
      // with UNIT_PERMS=0) or the text's identity step (3) out, so the GC tables' check must
      // refuse the unit.
#if !(defined(KRAKEN_UNIT_RO_NEG) && KRAKEN_UNIT_RO_NEG == 2)
      if ((u32(ph(i) + 4) & (kPfW | kPfX)) == 0) Set4kPageReadOnly(base + vaddr + p);
#endif
      if (!writable) {
        bool step = true;
#if defined(KRAKEN_UNIT_RO_NEG) && KRAKEN_UNIT_RO_NEG == 1
        step = (u32(ph(i) + 4) & kPfX) != 0;  // the text's step only
#endif
#if defined(KRAKEN_UNIT_RO_NEG) && KRAKEN_UNIT_RO_NEG == 3
        step = (u32(ph(i) + 4) & kPfX) == 0;  // the read-only data's step only
#endif
        if (step) SetPageReadOnlyNoExecute(phys);
      }
    }
  }
  // The GC tables (gctab_x64.h): the executable range and the descriptor,
  // named by the granule word at the end of the range's first granule (the
  // reader's first step; `scc --host raw` always runs the
  // granule pass, so the text is whole granules, each ending in its word).
  // The descriptor must lie in a read-only, non-executable segment, have
  // the magic and version kSccGcDescVersion (a version 1 descriptor is
  // refused by name: tables from an older compiler), its text range
  // inside the executable range,
  // and the entry point inside its text. (The segments stay mapped when the
  // unit is refused here.)
  uint64_t code_lo = base + code_vaddr, code_hi = code_lo + code_filesz;
  if (code_lo % kSccGcGranule != 0 || code_filesz == 0 ||
      code_filesz % kSccGcGranule != 0) {
    return RefuseRawUnit("its executable segment is not whole 64 KiB granules "
                         "(no granule words: not scc --host raw output)");
  }
  const int64_t* word =
      reinterpret_cast<const int64_t*>(code_lo + kSccGcGranule - 8);
  uint64_t d = reinterpret_cast<uint64_t>(word) + static_cast<uint64_t>(*word);
  bool in_ro = false;
  uint64_t ro_lo = 0, ro_hi = 0;  // the descriptor's segment (its window table must lie in it too)
  for (uint16_t i = 0; i < phnum; ++i) {
    uint32_t flags = u32(ph(i) + 4);
    if (u32(ph(i)) != kPtLoad || (flags & (kPfW | kPfX)) != 0) continue;
    uint64_t seg = base + u64(ph(i) + 16), len = u64(ph(i) + 32);
    if (d % 8 == 0 && d >= seg && len >= sizeof(SccGcDesc) &&
        d - seg <= len - sizeof(SccGcDesc)) {
      in_ro = true;
      ro_lo = seg;
      ro_hi = seg + len;
    }
  }
  if (!in_ro) {
    return RefuseRawUnit("its first granule word names no place in its "
                         "read-only data");
  }
  const SccGcDesc* desc = reinterpret_cast<const SccGcDesc*>(d);
  if (desc->magic == kSccGcMagic && desc->version == 1) {
    return RefuseRawUnit("its GC tables are from an older compiler: "
                         "recompile the unit");
  }
  if (desc->magic != kSccGcMagic || !RseqDescVersionOk(desc->version)) {
    return RefuseRawUnit("its first granule word names no GC table "
                         "descriptor (SCCGCDS1, version 2)");
  }
  uint64_t text_start = reinterpret_cast<uint64_t>(&desc->text_start) +
                        static_cast<uint64_t>(desc->text_start);
  uint64_t text_end = reinterpret_cast<uint64_t>(&desc->text_end) +
                      static_cast<uint64_t>(desc->text_end);
  if (text_start < code_lo || text_start >= text_end || text_end > code_hi) {
    return RefuseRawUnit("its GC tables' text is not inside its executable "
                         "segment");
  }
  if (base + entry < text_start || base + entry >= text_end) {
    return RefuseRawUnit("its entry point is outside its GC tables' text");
  }
  // The restartable sequences' table (rseq_x64.h), checked and installed
  // before the unit's first instruction and before the APs start. Then the
  // GC tables' load pass, over the descriptor's segment and the text.
  if (const char* why = RseqLoad(desc, text_start, text_end, ro_lo, ro_hi)) return RefuseRawUnit(why); gRseqReportT0 = rdtsc(); uint64_t gc_mv = 0, gc_f = 0; if (const char* why = KRAKEN_GC_LOADMAPS(desc, ro_lo, ro_hi, code_lo, code_hi, &gc_mv, &gc_f)) return RefuseRawUnit(why); KRAKEN_DOM_UNIT_KABIV(gc_mv, gc_f)
  KRAKEN_DOM_UNIT_DESC(b, size, d - base, base) gRawUnitCode = {code_lo, code_hi, desc, base + entry, base + kabi_vaddr};
  FillUnitKabiFor(reinterpret_cast<SccUnitKabi*>(base + kabi_vaddr), gc_mv == 3 && (gc_f & 1) != 0);
  Set4kPageReadOnly(base + kabi_vaddr); KRAKEN_KABI_RO_IDENTITY(base + kabi_vaddr) if (const char* why = SccGcReachCheck()) return RefuseRawUnit(why); KRAKEN_TSC_HOOK(TscNoteUnit(b, base)); KRAKEN_UNIT_PERMS_HOOK(b, base);  // TSC=1; UNIT_PERMS=1
  return reinterpret_cast<const uint8_t*>(base + entry);
}

// RawUnit's entry point, as loaded (MapRuntimeStartImage), or nullptr if
// the loader refused it.
static const uint8_t* gRawUnitEntry = nullptr;

// RawUnit's executable range and GC table descriptor, as loaded
// (LoadRawUnit; gctab_x64.h), or all zero.
SccUnitCode gRawUnitCode = {0, 0, nullptr, 0, 0};

// From the record only: no read of the unit (gctab_x64.h). The routine
// trampolines are inside the range but are not drive targets.
bool SccPcInUnitCode(uint64_t pc) {
  return gRawUnitCode.desc != nullptr && pc >= gRawUnitCode.code_lo &&
         pc < gRawUnitCode.code_hi;
}

// various of methods to read the tsc frequency. we need to know this because
// we need to be able to pause for precise amounts of time when eg initializing
// application processors. automation helpfully provided the cpuid variant after
// my old code didn't work, but then it turned out that was a different bug and
// qemu doesn't do the cpuid one anyway (?)
static uint64_t CpuidTicksPerSecond() {
  uint32_t max_leaf, ebx, ecx, edx;
  __cpuid(0, max_leaf, ebx, ecx, edx);
  if (max_leaf < 0x15) return 0;
  uint32_t denominator, numerator, crystal_hz;
  __cpuid(0x15, denominator, numerator, crystal_hz, edx);
  if (denominator == 0 || numerator == 0) return 0;
  if (crystal_hz != 0) {
    return static_cast<uint64_t>(crystal_hz) * numerator / denominator;
  }
  if (max_leaf < 0x16) return 0;
  uint32_t base_mhz;
  __cpuid(0x16, base_mhz, ebx, ecx, edx);
  return static_cast<uint64_t>(base_mhz & 0xFFFF) * 1000000;
}

// TSC ticks per second and per microsecond (CalibrateTicks).
uint64_t gTicksPerSecond = 0;
uint64_t gTicksPerUsec = 0;
uint64_t gTickSource = 0;

constexpr uint64_t kPitHz = 1193182;
// 11931 PIT clocks: 9.9993 ms.
constexpr uint16_t kPitCount = kPitHz / 100;
// Give up on the PIT after this many TSC ticks (at least 1 s for any TSC up
// to 10 GHz): firmware can clock-gate or disable the 8254.
constexpr uint64_t kPitTimeout = 10'000'000'000;

// A TSC slower than this means the PIT did not really count.
constexpr uint64_t kMinTicksPerSecond = 100'000'000;

// TSC ticks over kPitCount clocks of PIT channel 2, or 0 if the PIT is not
// counting: OUT already high after the count is loaded (no PIT: QEMU with
// pit=off reads it high), no terminal count within kPitTimeout, or an
// implausibly short interval.
static uint64_t MeasurePit() {
  // Channel 2's gate on, its speaker output off.
  outb(0x61, (inb(0x61) & 0xFD) | 1);
  // Channel 2, low then high byte, mode 0 (interrupt on terminal count),
  // binary. OUT goes low when the count is written and high when it reaches
  // zero; no gate edge is needed to start it. The PIT takes the two count
  // bytes back to back, without a delay between them.
  outb(0x43, 0xB0);
  outb(0x42, kPitCount & 0xFF);
  outb(0x42, kPitCount >> 8);
  uint64_t start = rdtsc();
  // OUT is bit 5 of port 0x61. In mode 0 it is low from the control word
  // on, so high here means the PIT is not counting.
  if ((inb(0x61) & 0x20) != 0) return 0;
  while ((inb(0x61) & 0x20) == 0) {
    if (rdtsc() - start > kPitTimeout) return 0;
  }
  uint64_t ticks = rdtsc() - start;
  if (ticks * kPitHz / kPitCount < kMinTicksPerSecond) return 0;
  return ticks;
}

// try cpuid first, then the pit, then finally efi Stall (since we can
// still touch boot services at this point)
void CalibrateTicks(EFI_BOOT_SERVICES* bs) {
  uint64_t cpuid_hz = CpuidTicksPerSecond();
  if (cpuid_hz >= kMinTicksPerSecond) {
    gTicksPerSecond = cpuid_hz;
    gTicksPerUsec = gTicksPerSecond / 1000000;
    return;
  }
  gTickSource = 1;
  uint64_t best = 0;
  EFI_TPL old_tpl = bs->RaiseTPL(TPL_HIGH_LEVEL);
  for (int i = 0; i < 3; i++) {
    uint64_t ticks = MeasurePit();
    if (ticks == 0) {
      best = 0;
      break;
    }
    if (best == 0 || ticks < best) best = ticks;
  }
  bs->RestoreTPL(old_tpl);
  if (best != 0) {
    gTicksPerSecond = best * kPitHz / kPitCount;
  } else {
    uint64_t start = rdtsc();
    bs->Stall(10000);  // 10 ms
    gTicksPerSecond = (rdtsc() - start) * 100;
    gTickSource = 2;
  }
  gTicksPerUsec = gTicksPerSecond / 1000000;
}

MADT* gMadt = nullptr;
DMAR* gDmar = nullptr;
MCFG* gMcfg = nullptr;

EFI_STATUS GetACPITables(EFI_SYSTEM_TABLE* system_table) {
  struct EfiGuid {
    uint32_t a;
    uint16_t b, c;
    uint8_t d[8];
    bool IsGuid(const EFI_GUID& guid) const {
      return a == guid.Data1 && b == guid.Data2 && c == guid.Data3;
    }
  };
  constexpr auto acpi20_guid = EfiGuid ACPI_20_TABLE_GUID;
  void* acpi20_rsdp = nullptr;
  for (UINTN i = 0; i < system_table->NumberOfTableEntries; ++i) {
    const auto& guid = system_table->ConfigurationTable[i].VendorGuid;
    if (acpi20_guid.IsGuid(guid)) {
      acpi20_rsdp = system_table->ConfigurationTable[i].VendorTable;
    }
  }
  DV(acpi20_rsdp);
  if (acpi20_rsdp == nullptr) {
    EFIConOut(system_table, "Can't find RSDP\r\n");
    return EFI_INVALID_PARAMETER;
  }
  const XSDP* xsdp = (const XSDP*)(acpi20_rsdp);
  const char* xsdp_raw = (const char*)xsdp;
  uint8_t checksum = 0;
  for (int i = 0; i < 20; ++i) checksum += xsdp_raw[i];
  if (checksum != 0) {
    EFIConOut(system_table, "xsdp checksum #1 bad\r\n");
    return EFI_INVALID_PARAMETER;
  }
  for (int i = 0; i < 16; ++i) checksum += xsdp_raw[i + 20];
  if (checksum != 0) {
    EFIConOut(system_table, "xsdp checksum #2 bad\r\n");
    return EFI_INVALID_PARAMETER;
  }
  uint64_t num_tables = (xsdp->xsdt->header.length - sizeof(SDTHeader)) / 8;
  for (uint64_t i = 0; i < num_tables; ++i) {
    const char* sig = xsdp->xsdt->sdt[i]->signature;
    if (FourCCMatch(sig, "APIC")) {
      gMadt = (MADT*)xsdp->xsdt->sdt[i];
    }
    if (FourCCMatch(sig, "DMAR")) {
      gDmar = (DMAR*)xsdp->xsdt->sdt[i];
    }
    if (FourCCMatch(sig, "MCFG")) {
      gMcfg = (MCFG*)xsdp->xsdt->sdt[i];
    }
  }
  if (gMadt == nullptr) {
    EFIConOut(system_table, u"missing madt\r\n");
    return EFI_INVALID_PARAMETER;
  }
  if (gMcfg == nullptr) {
    EFIConOut(system_table, u"missing mcfg\r\n");
    return EFI_INVALID_PARAMETER;
  }
  if (gDmar == nullptr) {
    EFIConOut(system_table, u"missing dmar\r\n");
    return EFI_INVALID_PARAMETER;
  }
  DV(gMadt);
  DV(gDmar);
  DV(gMcfg);
  return EFI_SUCCESS;
}

/* The start of the image, as loaded: the linker's symbol (lld-link). */
extern "C" const uint8_t __ImageBase[];

/* [__ImageBase, + SizeOfImage), SizeOfImage from the PE32+ header, which is
   loaded with the image (PE signature (4) + COFF header (20), then
   SizeOfImage at 56 in the optional header). */
bool InKernelImage(uint64_t a) {
  uint64_t base = reinterpret_cast<uint64_t>(__ImageBase);
  uint32_t pe = *reinterpret_cast<const uint32_t*>(__ImageBase + 0x3C);
  uint32_t size = *reinterpret_cast<const uint32_t*>(__ImageBase + pe + 24 + 56);
  return a >= base && a - base < size;
}

/* Code that uses 32-bit absolute addresses (jmp targets, for one) needs the
   whole image below 4 GB. build.sh links the image at a base below 4 GB,
   which EDK2-based firmware tries first, but firmware may still load it
   elsewhere: fail rather than run there. The image's size is SizeOfImage in
   its PE32+ header, which is loaded with it. */
// nb: we probably don't care about this anymore because we switched to
// passing in a vtable of runtime functions in the tcb
static EFI_STATUS CheckLoadedBelow4G(EFI_SYSTEM_TABLE* system_table) {
  uint64_t image_base = reinterpret_cast<uint64_t>(__ImageBase);
  uint32_t pe = *reinterpret_cast<const uint32_t*>(__ImageBase + 0x3C);
  /* PE signature (4) + COFF header (20), then SizeOfImage at 56. */
  uint32_t image_size =
      *reinterpret_cast<const uint32_t*>(__ImageBase + pe + 24 + 56);
  uint64_t image_end = image_base + image_size;
  DV(image_base);
  DV(image_end);
  if (image_end > 0x100000000ULL) {
    EFIConOut(system_table, u"the stub is loaded above 4 GB\r\n");
    return EFI_LOAD_ERROR;
  } else {
    EFIConOut(system_table, u"the stub is loaded at ");
    EFIConOut(system_table, image_base);
    EFIConOut(system_table, u"\r\n");
  }
  return EFI_SUCCESS;
}

/* The firmware picks the load address; RawUnit must be page aligned (see
   RawUnit), which it is wherever the firmware put the image page aligned.
   16 KiB is not needed: the read-only segments are mapped 4 KiB by 4 KiB,
   and the granule word at the end of each 64 KiB text granule is read
   through the unit window's address (LoadRawUnit), not the buffer's. The
   line says whether the firmware kept the 16 KiB section alignment. */
static EFI_STATUS CheckRawUnitAligned(EFI_SYSTEM_TABLE* system_table) {
  uint64_t raw_unit = reinterpret_cast<uint64_t>(RawUnit);
  DV(raw_unit);
  DisplayString("raw unit at ");
  DisplayUint64(raw_unit);
  DisplayString(raw_unit % 16384 == 0 ? " (16 KiB aligned: yes)\n" : " (16 KiB aligned: no)\n");
  if (raw_unit % kRawUnitAlign != 0) {
    EFIConOut(system_table, u"RawUnit is not page aligned\r\n");
    return EFI_LOAD_ERROR;
  }
  return EFI_SUCCESS;
}

/* W16: the whole system runs only on machines whose
   aligned 16-byte loads and stores are single-copy atomic. On x64 that is a
   CPU that enumerates AVX, CPUID.01H:ECX[bit 28] (SDM Vol. 3A 11.1.1,
   p. 11-2; AMD64 APM vol. 2, 7.3.2, p. 197; as irq_x64.h). Any other machine is
   refused here, before anything else is set up: one line and a halt, never
   a fallback. The check also covers what EnterRuntime (entry.asm) does
   unconditionally next, so that it cannot #GP undiagnosed instead:
   CR4.OSXSAVE needs CPUID.01H:ECX.XSAVE[bit 26] (SDM 2.5), and xsetbv
   with XCR0 |= 7 needs XCR0 to support SSE and AVX state, CPUID.(EAX=0DH,
   ECX=0):EAX[bits 2:1] (SDM 13.3). CPUID.01H:ECX.OSXSAVE[bit 27] is not
   tested: it mirrors CR4.OSXSAVE, which nothing has set yet. NX,
   CPUID.80000001H:EDX[bit 20] (SDM Vol. 3A 4.1.4), is not required: it is
   recorded in gHaveNx, and pages are mapped execute-disable (EFER.NXE, set
   at hand-off and on each AP: SetNoExecuteEnable) only when it is present.
   The boot CPU decides for the machine; the APs are the same part. */
bool gHaveNx = false;

static EFI_STATUS CheckW16() {
  uint32_t max_leaf, eax, ebx, ecx, edx;
  __cpuid(0, max_leaf, ebx, ecx, edx);
  __cpuid(1, eax, ebx, ecx, edx);
  bool xsave = (ecx >> 26) & 1;
  bool avx = (ecx >> 28) & 1;
  bool xcr0_sse_avx = false;
  if (max_leaf >= 0xD) {
    uint32_t xa, xb, xc, xd;
    __cpuid_count(0xD, 0, xa, xb, xc, xd);
    xcr0_sse_avx = (xa & 6) == 6;
  }
  uint32_t max_ext, xa, xb, xc, xd;
  __cpuid(0x80000000, max_ext, xb, xc, xd);
  bool nx = false;
  if (max_ext >= 0x80000001) {
    __cpuid(0x80000001, xa, xb, xc, xd);
    nx = (xd >> 20) & 1;
  }
  gHaveNx = nx;
  if (avx && xsave && xcr0_sse_avx) return EFI_SUCCESS;
  DisplayString(!avx ? "W16: machine refused (no AVX)\n"
                     : !xsave ? "W16: machine refused (no XSAVE)\n"
                              : "W16: machine refused (XCR0 lacks SSE/AVX state)\n");
  return EFI_UNSUPPORTED;
}

EFI_STATUS InitPlatform(EFI_SYSTEM_TABLE* system_table, uint64_t* bootstrap_length) {
  auto sw = CheckW16();
  if (EFI_ERROR(sw)) {
    return sw;
  }
  auto s4 = CheckLoadedBelow4G(system_table);
  if (EFI_ERROR(s4)) {
    return s4;
  }
  auto sa = CheckRawUnitAligned(system_table);
  if (EFI_ERROR(sa)) {
    return sa;
  }
  CalibrateTicks(system_table->BootServices);
  DV(gTicksPerSecond);
  DV(gTicksPerUsec);
  DV(gTickSource);
  auto s = GetACPITables(system_table);
  if (EFI_ERROR(s)) {
    return s;
  }
  *bootstrap_length = ApBootstrapEnd - ApBootstrap; KRAKEN_IMGB_CAPTURE(system_table)
  return EFI_SUCCESS;
}

// These offsets are used in asm.
static_assert(offsetof(Cpu, stack_top) == 0);
static_assert(offsetof(Cpu, tss) == 8);

/// All known cpus, by dense index (Cpu::index): the BSP is
/// gCpus[0], the MADT's other enabled CPUs follow in its order.
Cpu gCpus[kMaxCpus];
extern "C" {
/// gApicIds[i] = gCpus[i].lapic_id, for i < gCpuCount: an AP finds its
/// record by its APIC id here (entry.asm, EnterRuntime).
uint32_t gApicIds[kMaxCpus];
uint32_t gCpuCount;
}
volatile uint64_t gAwakeCpus;
volatile uint64_t* gBootstrapDebugCounter;

// The bits each AP ORs into IA32_EFER before paging (ap_entry.asm,
// ApEferOr): LME, and NXE only when the CPU has NX (SetNoExecuteEnable).
constexpr uint64_t kApEferLme = 0x100;
constexpr uint64_t kApEferLmeNxe = kApEferLme | kEferNxe;
static_assert(kApEferLmeNxe == 0x900);

void SetupBootstrap() {
  auto root_page_table = GetRootPageTable();
  if ((uint64_t)root_page_table >= 0x100000000) {
    PANIC("root_page_table is out of range");
  }
  uint8_t* d = (uint8_t*)memcpy((void*)gApBootstrapAddress, &ApBootstrap,
                                &ApBootstrapEnd[0] - &ApBootstrap[0]);
  while (d < &ApBootstrapEnd[0]) {
    auto* d64 = (uint64_t*)d;
    if (*d64 == 0xDEADBEEFBAADF00D) {
      gBootstrapDebugCounter = (d64 - 1);
      *d64++ = (uint64_t)root_page_table;
      *d64++ = (uint64_t)&gAwakeCpus;
      *d64++ = (uint64_t)EnterRuntime;
      *d64++ = (uint64_t)&gCpus[0];
      *d64++ = (uint64_t)sizeof(gCpus[0]);
      *d64++ = gHaveNx ? kApEferLmeNxe : kApEferLme;  // ApEferOr
      return;
    }
    ++d;
  }
  PANIC("Could not find bootstrap code");
}

// Loads RawUnit (LoadRawUnit) before the APs start, so that nothing else
// changes the page tables meanwhile; CpuEntryPoint enters it on the BSP.
// Then checks the unit's GC tables (SccGcSelfCheck, which prints a short
// summary); a unit that fails the check is not run.
void MapRuntimeStartImage() {
  gRawUnitEntry = LoadRawUnit(RawUnit, RawUnitEnd - RawUnit);
  if (gRawUnitEntry != nullptr && !SccGcSelfCheck()) {
    DisplayString("raw unit refused: its GC tables fail the self-check\n");
    gRawUnitEntry = nullptr;
  }
#if defined(KRAKEN_GC_PAIRS_USE_TEST) && KRAKEN_GC_PAIRS_USE_TEST
  // GC_PAIRS_USE_TEST=1 (build.sh, test only): every entry's pair records read the way a consumer
  // reads them (SccGcEntryPairs; the load pass checked every entry), with the counts printed. The unit
  // then runs as usual.
  if (gRawUnitEntry != nullptr) {
    SccGcUnit u;
    uint64_t entries = 0, records = 0, refused = 0;
    if (SccGcFindUnit(reinterpret_cast<uint64_t>(gRawUnitEntry), &u) == 0) {
      entries = u.maps->n_entries;
      for (uint64_t i = 0; i < entries; ++i) {
        uint64_t n = 0;
        const int64_t* w = nullptr;
        const auto* x = reinterpret_cast<const SccGcMapEntry*>(u.entries + i * u.entry_words);
        if (SccGcEntryPairs(&u, x, &n, &w) != 0) ++refused; else records += n;
      }
    }
    DisplayString("gc pairs use test: entries ");
    DisplayHex(entries, 4);
    DisplayString(", pair records ");
    DisplayHex(records, 4);
    DisplayString(", refused at use ");
    DisplayHex(refused, 4);
    DisplayString("\n");
  }
#endif
#if KRAKEN_RAW_UNIT_RELOAD_TEST
  // RAW_UNIT_RELOAD_TEST=1 (build.sh): the same unit a second time, which
  // the loader must refuse (one unit window); the first stays as it is.
  DisplayString("reload test: loading the unit again\n");
  if (LoadRawUnit(RawUnit, RawUnitEnd - RawUnit) != nullptr) {
    PANIC("reload test: a second unit was loaded");
  }
#endif
}

/* What the raw unit takes as its start argument (build.sh, RAW_UNIT_START):
   nothing (0), the carved virtio-net package (1), the carved RTL8168
   package (2) or a window package for one function (3; start version 5). */
#if !defined(KRAKEN_RAW_UNIT_START)
#error "build with runtime/efi/build.sh: it says what the raw unit's start argument is"
#endif
enum class RawUnitStart { kNone = 0, kVirtioNet = 1, kRtl8168 = 2, kFnPkg = 3, kFnPkg2 = 4 };
constexpr RawUnitStart kRawUnitStart = static_cast<RawUnitStart>(KRAKEN_RAW_UNIT_START);
static_assert(KRAKEN_RAW_UNIT_START >= 0 && KRAKEN_RAW_UNIT_START <= 4); static void D2SetupFunctions(); static void D2QuiesceSecond(); static void D2BuildStartBlock(SccStartBlock* block); static void D2ForgeRun();

// The virtio-net function a raw unit may drive (FindVirtioNet), if one was
// found and accepted.
static VirtioNetFn gVirtioNet;
static bool gHaveVirtioNet = false;

// The RTL8168 function a raw unit may drive (FindRtl8168), if the unit takes
// one and it was found and accepted.
static Rtl8168Fn gRtl8168;
static bool gHaveRtl8168 = false;

// The function a raw unit takes as a window package (FindFnPkgFunction), if
// the unit takes one and it was found and accepted.
static FnPkgFn gFnPkgFn;
static bool gHaveFnPkg = false;

// The kernel's device object for a function handed to the unit (gVirtioNet
// or gRtl8168): the carved package's device handle is its address
// (start.h). Its layout is the kernel's own; compiled code never reads it.
struct DeviceObject {
  uint64_t magic;  // kDeviceObjectMagic (devmem_x64.h)
  uint64_t cfg;    // the function's ECAM page
  uint64_t bar;  // its BAR, mapped uncached at this address (the kernel's)
  uint64_t bar_size;
  uint64_t unit_bar;  // the BAR's upper-half mapping, which the package uses
  uint8_t bus, dev, fn;
};
static DeviceObject gVirtioNetObject;
static DeviceObject gRtl8168Object;
static DeviceObject gFnPkgObject;  // bar, bar_size, unit_bar: its first usable BAR
static_assert(offsetof(DeviceObject, magic) == 0);

// gVirtioNet as the carved virtio-net package (start.h, SccVirtioNetPkg).
static SccVirtioNetPkg gVirtioNetPkg;

// gRtl8168 as the carved RTL8168 package (start.h, SccRtl8168Pkg).
static SccRtl8168Pkg gRtl8168Pkg;

// gFnPkgFn as a window package (start.h, SccFnPkg).
static SccFnPkg gFnPkg;

// Maps the BAR's pages a second time, uncached as FindVirtioNet and
// FindRtl8168 mapped them at their own addresses, in the upper half (start.h, "Placement"),
// and returns the BAR's address there. A new mapping: nothing to flush.
static uint64_t MapBarForUnit(uint64_t bar, uint64_t size) {
  constexpr uint64_t kPage = 4096;
  uint64_t lo = bar & ~(kPage - 1);
  uint64_t hi = (bar + size + kPage - 1) & ~(kPage - 1);
  uint64_t va = AllocateUpperVirtualAddress((hi - lo) / kPage);
  for (uint64_t a = lo; a < hi; a += kPage) {
    Map4kPage(va + (a - lo), a, PageType::kUncacheable);
  }
  return va + (bar - lo);
}

// Fills gVirtioNetObject and gVirtioNetPkg from gVirtioNet, and shows the
// package's words. The register handles point into the BAR's upper-half
// mapping.
static void BuildVirtioNetPkg() {
  const VirtioNetFn& fn = gVirtioNet;
  uint64_t unit_bar = MapBarForUnit(fn.bar, fn.bar_size);
  gVirtioNetObject = {kDeviceObjectMagic, fn.cfg, fn.bar, fn.bar_size, unit_bar,
                      fn.bus, fn.dev, fn.fn};
  DisplayString("virtio-net: BAR 4 mapped for the unit at ");
  DisplayUint64(unit_bar);
  DisplayString("\n");
  uint64_t common = unit_bar + fn.common.offset;
  SccVirtioNetPkg& pkg = gVirtioNetPkg;
  pkg.dev = reinterpret_cast<uint64_t>(&gVirtioNetObject);
  pkg.features = common + kVirtioCommonFeatures;
  pkg.msix_num = common + kVirtioCommonMsixNum;
  pkg.status_gen = common + kVirtioCommonStatusGen;
  pkg.queue = common + kVirtioCommonQueue;
  pkg.queue_addr = common + kVirtioCommonQueueAddr;
  pkg.isr = unit_bar + fn.isr.offset;
  pkg.mac = unit_bar + fn.device.offset;
  pkg.notify = unit_bar + fn.notify.offset;
  static const char* const names[kSccVirtioNetPkgWords] = {
      "dev", "features", "msix_num", "status_gen", "queue",
      "queue_addr", "isr", "mac", "notify"};
  const uint64_t* words = reinterpret_cast<const uint64_t*>(&pkg);
  for (uint64_t i = 0; i < kSccVirtioNetPkgWords; ++i) {
    DisplayString("virtio-net: package word ");
    DisplayUint64(i);
    DisplayString(" ");
    DisplayString(names[i]);
    DisplayString(" ");
    DisplayUint64(words[i]);
    DisplayString("\n");
  }
}

// Fills gRtl8168Object and gRtl8168Pkg from gRtl8168, and shows the
// package's words, as BuildVirtioNetPkg.
static void BuildRtl8168Pkg() {
  const Rtl8168Fn& fn = gRtl8168;
  uint64_t unit_bar = MapBarForUnit(fn.bar, fn.bar_size);
  gRtl8168Object = {kDeviceObjectMagic, fn.cfg, fn.bar, fn.bar_size, unit_bar,
                    fn.bus, fn.dev, fn.fn};
  DisplayString("rtl8168: BAR 2 mapped for the unit at ");
  DisplayUint64(unit_bar);
  DisplayString("\n");
  SccRtl8168Pkg& pkg = gRtl8168Pkg;
  pkg.dev = reinterpret_cast<uint64_t>(&gRtl8168Object);
  pkg.mac_mar = unit_bar + kRtl8168RegMacMar;
  pkg.tx_desc = unit_bar + kRtl8168RegTxDesc;
  pkg.chip_cmd = unit_bar + kRtl8168RegChipCmd;
  pkg.intr = unit_bar + kRtl8168RegIntr;
  pkg.tx_rx_config = unit_bar + kRtl8168RegTxRxConfig;
  pkg.cfg9346 = unit_bar + kRtl8168RegCfg9346;
  pkg.phy_status = unit_bar + kRtl8168RegPhyStatus;
  pkg.eri = unit_bar + kRtl8168RegEri;
  pkg.ephyar = unit_bar + kRtl8168RegEphyar;
  pkg.ocpdr = unit_bar + kRtl8168RegOcpdr;
  pkg.gphy_ocp = unit_bar + kRtl8168RegGphyOcp;
  pkg.rx_max_size = unit_bar + kRtl8168RegRxMaxSize;
  pkg.cplus_cmd = unit_bar + kRtl8168RegCplusCmd;
  pkg.rx_desc = unit_bar + kRtl8168RegRxDesc;
  pkg.max_tx_packet = unit_bar + kRtl8168RegMaxTxPacket;
  pkg.misc = unit_bar + kRtl8168RegMisc;
  pkg.ticks_per_second = gTicksPerSecond;
  static const char* const names[kSccRtl8168PkgWords] = {
      "dev", "mac_mar", "tx_desc", "chip_cmd", "intr", "tx_rx_config",
      "cfg9346", "phy_status", "eri", "ephyar", "ocpdr", "gphy_ocp",
      "rx_max_size", "cplus_cmd", "rx_desc", "max_tx_packet", "misc",
      "ticks_per_second"};
  const uint64_t* words = reinterpret_cast<const uint64_t*>(&pkg);
  for (uint64_t i = 0; i < kSccRtl8168PkgWords; ++i) {
    DisplayString("rtl8168: package word ");
    DisplayUint64(i);
    DisplayString(" ");
    DisplayString(names[i]);
    DisplayString(" ");
    DisplayUint64(words[i]);
    DisplayString("\n");
  }
}

// Fills gFnPkgObject and gFnPkg from gFnPkgFn (start.h, "A function
// package"), and shows the package's non-empty words. Each usable memory
// BAR gets a fresh upper-half alias, uncached, of its pages outside the
// MSI-X table's and PBA's pages; its pieces are the BAR's bytes outside the
// table and PBA by exact ranges (CutBar), at most three. A page shared by a
// piece and the table or PBA is left unmapped: the PCI Express rule that no
// other register shares a naturally aligned 4 KiB range with an MSI-X
// structure (6.0, 7.7.2) means no register is lost. cfg is a read-only
// uncached alias of the function's ECAM page (read-only binds at CPL 0
// because hand-off sets CR0.WP). Empty pieces stay {0, 0, 0}.
static void BuildFnPkg() {
  const FnPkgFn& fn = gFnPkgFn;
  SccFnPkg& pkg = gFnPkg;
  pkg = {};
  constexpr uint64_t kPage = 4096;
  bool have_object = false;
  for (uint64_t i = 0; i < kSccPciBars; ++i) {
    const FnPkgBar& b = fn.bars[i];
    if (b.size == 0) continue;
    uint64_t hole_lo[2], hole_hi[2], holes = 0;
    if (fn.have_msix && fn.table_bir == i) {
      hole_lo[holes] = fn.table_lo;
      hole_hi[holes++] = fn.table_hi;
    }
    if (fn.have_msix && fn.pba_bir == i) {
      hole_lo[holes] = fn.pba_lo;
      hole_hi[holes++] = fn.pba_hi;
    }
    auto in_hole_page = [&](uint64_t off) {
      for (uint64_t h = 0; h < holes; ++h) {
        uint64_t lo = hole_lo[h] & ~(kPage - 1);
        uint64_t hi = (hole_hi[h] + kPage - 1) & ~(kPage - 1);
        if (lo <= off && off < hi) return true;
      }
      return false;
    };
    // BARs are page-aligned (SizeFnPkgBar: size >= a page, aligned to it).
    uint64_t va = AllocateUpperVirtualAddress(b.size / kPage);
    uint64_t pages = 0;
    for (uint64_t off = 0; off < b.size; off += kPage) {
      if (in_hole_page(off)) continue;
      Map4kPage(va + off, b.bar + off, PageType::kUncacheable);
      ++pages;
    }
    BarPieces cut = CutBar(b.size, holes, hole_lo, hole_hi);
    for (uint64_t j = 0; j < cut.n; ++j) {
      pkg.bar[i][j] = {{va + cut.lo[j], cut.hi[j] - cut.lo[j]}, cut.lo[j]};
    }
    DisplayString("fnpkg: BAR ");
    DisplayUint64(i);
    DisplayString(" mapped for the unit at ");
    DisplayUint64(va);
    DisplayString(" (");
    DisplayUint64(pages);
    DisplayString(" of ");
    DisplayUint64(b.size / kPage);
    DisplayString(" pages), ");
    DisplayUint64(cut.n);
    DisplayString(cut.n == 1 ? " piece\n" : " pieces\n");
    if (!have_object) {
      gFnPkgObject = {kDeviceObjectMagic, fn.cfg, b.bar, b.size, va, fn.bus, fn.dev, fn.fn};
      have_object = true;
    }
  }
  uint64_t cfg_va = AllocateUpperVirtualAddress(1);
  Map4kPage(cfg_va, fn.cfg, PageType::kUncacheable);
  Set4kPageReadOnly(cfg_va);
  pkg.cfg = {cfg_va, kSccCfgWindowBytes};
  pkg.dev = reinterpret_cast<uint64_t>(&gFnPkgObject);
  DisplayString("fnpkg: package word 0 dev ");
  DisplayUint64(pkg.dev);
  DisplayString("\n");
  for (uint64_t i = 0; i < kSccPciBars; ++i) {
    for (uint64_t j = 0; j < kSccPiecesPerBar; ++j) {
      const SccBarPiece& q = pkg.bar[i][j];
      if (q.w.len == 0) continue;
      DisplayString("fnpkg: package words ");
      DisplayUint64(1 + 3 * (kSccPiecesPerBar * i + j));
      DisplayString("-");
      DisplayUint64(3 + 3 * (kSccPiecesPerBar * i + j));
      DisplayString(" BAR ");
      DisplayUint64(i);
      DisplayString(" piece ");
      DisplayUint64(j);
      DisplayString(": base ");
      DisplayUint64(q.w.base);
      DisplayString(" len ");
      DisplayUint64(q.w.len);
      DisplayString(" bar_off ");
      DisplayUint64(q.bar_off);
      DisplayString("\n");
    }
  }
  DisplayString("fnpkg: package words 55-56 cfg: base ");
  DisplayUint64(pkg.cfg.base);
  DisplayString(" len ");
  DisplayUint64(pkg.cfg.len);
  DisplayString(" (read-only)\n");
}

// Sets up the IOMMU for the function `name` at id, if `have` (FindVirtioNet
// or FindRtl8168 accepted it), and turns its bus mastering on; returns
// whether it may be handed out, with its DMA domain in *domain (nullptr if
// no device memory can be mapped for it). SetupDMAR runs either way: it
// leaves every remapping unit alone when there is no function to hand out.
// The function's domain gets tables for the device-memory pool's range,
// with nothing mapped, before its bus mastering is turned on.
static bool HandOutFunction(bool have, const PciFunctionId& id, const char* name,
                            DmarDomain** domain) {
#if !(defined(KRAKEN_PCI_NEG_NO_REFUSE) && KRAKEN_PCI_NEG_NO_REFUSE)
  // A function whose bus mastering the PCI walk could not turn off is not
  // handed out: nothing could stop its DMA at the unit's end. The IOMMU is
  // then set up as for no function.
  if (have && PciBusMasteringStuck(id)) {
    DisplayString(name);
    DisplayString(": refused: its bus mastering cannot be turned off (the PCI walk found it stuck on)\n");
    have = false;
  }
#endif
  if (!SetupDMAR(have ? &id : nullptr) || !have) return false;
  *domain = DmarDomainOf(id);
  uint64_t pool_lo, pool_hi;
  DevMemPoolRange(&pool_lo, &pool_hi);
  if (pool_lo == pool_hi || !DmarPrepareRange(*domain, pool_lo, pool_hi)) {
    DisplayString(name);
    DisplayString(": no device memory can be mapped for it\n");
    *domain = nullptr;
  }
  // Its context entry exists and translation is on: its DMA can only reach
  // what its second-stage table maps.
  StartBusMastering(id.segment, id.bus, id.dev, id.fn);
  PollDmarFaults("bus mastering on");
  return true;
}

// The RTL8168's MSI handler (StartRtl8168Msi). IrqDispatch counts its
// runs; it does nothing else yet: the unit polls the chip's IntrStatus.
KRAKEN_SCC_ABI static void Rtl8168Interrupt(uint64_t, uint64_t) {}

#if !defined(KRAKEN_RAW_UNIT_LINES)
#error "build with runtime/efi/build.sh: it says whether the unit takes lines (RAW_UNIT_LINES)"
#endif

// With RAW_UNIT_LINES=1 (build.sh): the RTL8168's interrupt as a line
// (line_x64.h), handed to the unit in a version 4 start block.
static LineSlot* gFnLine = nullptr;

// The function's device vector: with RAW_UNIT_LINES=1 a line's, placed by
// LineCreate (`place`: kLineAnyCpu, or kLineAnyCpuHeld for an MSI-X entry
// held masked until its owner starts), else Rtl8168Interrupt's on the BSP
// (index 0). 0 if none is left. The line is f's message 0's
// (LineCreateFor): a set-up again of f takes the same line.
static uint32_t FnVector(const char* name, uint32_t place, const PciFunctionId& id) {
  if (!KRAKEN_RAW_UNIT_LINES) return IrqAllocate(0, &Rtl8168Interrupt, 0, name);
  gFnLine = LineCreateFor(name, place, id, 0);
  return gFnLine != nullptr ? static_cast<uint32_t>(gFnLine->vector) : 0;
}

// The APIC id the function's message names: its line's owner's (the whole
// id; x2APIC: 32 bits), else the BSP's.
static uint32_t FnApicId() { return gFnLine != nullptr ? gCpus[gFnLine->owner].lapic_id : ThisApicId(); }

#if !defined(KRAKEN_RTL_MSIX)
#error "build with runtime/efi/build.sh: it says how the RTL8168 interrupts (RTL_IRQ)"
#endif

// With RTL_IRQ=msix (build.sh): the RTL8168's MSI-X table (FindMsixTable),
// checked by CheckRtl8168MsixTable.
static MsixTable gFnMsix;

// RTL_IRQ=msix: finds the function's MSI-X table and refuses the function
// (false, after saying why) unless the table's BAR lies outside every
// window the unit is handed: the function's registers (BAR 2, whose pages
// the unit maps) and the device-memory pool. The unit must not be able to
// write the table: an entry's address and data would let its device write
// any interrupt message, or any memory below the interrupt range.
static bool CheckRtl8168MsixTable(const PciFunctionId& id, const Rtl8168Fn& fn) {
  if (!FindMsixTable(id, "rtl8168", &gFnMsix)) return false;
  const MsixTable& t = gFnMsix;
  constexpr uint64_t kPage = 4096;
  auto overlaps = [&](uint64_t lo, uint64_t hi) {
    uint64_t tlo = t.bar & ~(kPage - 1), thi = (t.bar + t.bar_size + kPage - 1) & ~(kPage - 1);
    lo &= ~(kPage - 1);
    hi = (hi + kPage - 1) & ~(kPage - 1);
    return tlo < hi && lo < thi;
  };
  uint64_t pool_lo, pool_hi;
  DevMemPoolRange(&pool_lo, &pool_hi);
  DisplayString("rtl8168: MSI-X table in BAR ");
  DisplayUint64(t.bir);
  DisplayString(" at ");
  DisplayUint64(t.bar);
  DisplayString(" size ");
  DisplayUint64(t.bar_size);
  if (overlaps(fn.bar, fn.bar + fn.bar_size)) {
    DisplayString(": overlaps the registers' pages\nrtl8168: function refused: its MSI-X table "
                  "is in a window the unit is handed\n");
    return false;
  }
  if (pool_lo != pool_hi && overlaps(pool_lo, pool_hi)) {
    DisplayString(": overlaps the device-memory pool\nrtl8168: function refused: its MSI-X table "
                  "is in a window the unit is handed\n");
    return false;
  }
  DisplayString(": outside the unit's windows (registers ");
  DisplayUint64(fn.bar);
  DisplayString(" - ");
  DisplayUint64(fn.bar + fn.bar_size);
  DisplayString(", device memory ");
  DisplayUint64(pool_lo);
  DisplayString(" - ");
  DisplayUint64(pool_hi);
  DisplayString(")\n");
  return true;
}

// What an MSI or MSI-X message StartRtl8168Msi(x) programmed means:
// " (remappable, handle h)" (its entry's line came from DmarRemapInterrupt)
// or, with interrupt remapping off, " (vector v, fixed, edge, to APIC id a)".
static void DisplayMessageKind(const DmarMsiMessage& m, uint32_t vector, uint8_t apic) {
  if (m.remapped) {
    DisplayString(" (remappable, handle ");
    DisplayUint64(m.handle);
  } else {
    DisplayString(" (vector ");
    DisplayUint64(vector);
    DisplayString(", fixed, edge, to APIC id ");
    DisplayUint64(apic);
  }
  DisplayString(")");
}

// The RTL8168's message as StartRtl8168Msi(x) made it, and its vector.
static DmarMsiMessage gFnMessage;
static uint32_t gFnVector = 0;

// A setup DmarRemapInterrupt refused (the unit's remapping table full):
// says so, turns f's bus mastering off (no message, no DMA from it), and
// drops the function's line, which no one is handed. The caller leaves f
// un-handed: no package, no device record.
static void RefuseFunction(const char* name, const PciFunctionId& id) {
  DisplayString(name);
  DisplayString(": function refused: no interrupt remapping entry left\n");
  StopBusMastering(id);
  gFnLine = nullptr;
}

// RTL_IRQ=msix: the MSI-X counterpart of StartRtl8168Msi, through table
// entry 0 (EnableMsix); the other entries stay masked. False if the
// function was refused (RefuseFunction).
static bool StartRtl8168Msix(const PciFunctionId& id) {
  uint32_t vector = FnVector("rtl8168 MSI-X", kLineAnyCpuHeld, id);
  const uint32_t apic_id = FnApicId();
  if (vector == 0) PANIC("rtl8168: no device vector left for its MSI-X");
  DmarMsiMessage m = DmarRemapInterrupt(id, vector, apic_id); KRAKEN_LINE_ROUTE(gFnLine, id, m)
  if (m.refused) {
    RefuseFunction("rtl8168", id);
    return false;
  }
  gFnMessage = m;
  gFnVector = vector;
  const MsixTable& t = gFnMsix;
  const bool hold = gFnLine != nullptr && LineOwnerWaits(gFnLine);  // its owner starts later
  MsixState s = EnableMsix(id, t, m.address, m.data, hold);
  if (hold) LineHold(gFnLine, reinterpret_cast<volatile uint32_t*>(t.bar + t.offset + 12));
  DisplayString("rtl8168: MSI-X capability at ");
  DisplayUint64(t.cap);
  DisplayString(": control ");
  DisplayHex(s.control, 4);
  DisplayString((s.control & kPCIMSIXEnable) ? " (on" : " (OFF");
  DisplayString((s.control & kPCIMSIXFunctionMask) ? ", function MASKED" : ", function unmasked");
  DisplayString(", ");
  DisplayUint64(t.entries);
  DisplayString(" entries), table BAR ");
  DisplayUint64(t.bir);
  DisplayString(" + ");
  DisplayUint64(t.offset);
  DisplayString(", PBA BAR ");
  DisplayUint64(t.pba_bir);
  DisplayString(" + ");
  DisplayUint64(t.pba_offset);
  DisplayString("\nrtl8168: MSI-X entry 0: address ");
  DisplayHex(s.address, 16);
  DisplayString(", data ");
  DisplayHex(s.data, 8);
  DisplayMessageKind(m, vector, apic_id);
  DisplayString(", vector control ");
  DisplayHex(s.vector_control, 8);
  DisplayString((s.vector_control & kPCIMSIXVectorMasked) ? " (MASKED)" : " (unmasked)");
  DisplayString("; other entries masked ");
  DisplayUint64(s.masked);
  DisplayString(" of ");
  DisplayUint64(t.entries - 1);
  DisplayString("; command ");
  DisplayHex(s.command, 4);
  DisplayString((s.command & kPCICommandInterruptDisable) ? " (INTx off)" : " (INTx ON)");
  DisplayString(s.msi_was_on ? ", MSI was on: turned off\n" : ", MSI off\n");
  return true;
}

// Turns the RTL8168's MSI on, once its bus mastering is (an MSI is a memory
// write): a device vector for it (Rtl8168Interrupt), an interrupt
// remapping entry for it, or the compatibility-format message when
// remapping is off (DmarRemapInterrupt), and its MSI pointed at its line's
// owner, a CPU started (the BSP at boot; EnableMsi), which takes every
// interrupt of the function. Says what the capability reads afterwards.
// False if the function was refused (RefuseFunction).
static bool StartRtl8168Msi(const PciFunctionId& id) {
  uint32_t vector = FnVector("rtl8168 MSI", kLineAnyCpu, id);
  const uint32_t apic_id = FnApicId();
  if (vector == 0) PANIC("rtl8168: no device vector left for its MSI");
  DmarMsiMessage m = DmarRemapInterrupt(id, vector, apic_id); KRAKEN_LINE_ROUTE(gFnLine, id, m)
  if (m.refused) {
    RefuseFunction("rtl8168", id);
    return false;
  }
  gFnMessage = m;
  gFnVector = vector;
  MsiState s = EnableMsi(id, m.address, static_cast<uint16_t>(m.data));
  if (s.cap == 0) PANIC("rtl8168: its MSI capability is gone");  // checked by FindRtl8168
  DisplayString("rtl8168: MSI capability at ");
  DisplayUint64(s.cap);
  DisplayString(": control ");
  DisplayHex(s.control, 4);
  DisplayString((s.control & kPCIMSIEnable) ? " (on" : " (OFF");
  DisplayString((s.control & kPCIMSI64BitCapable) ? ", 64-bit" : ", 32-bit");
  DisplayString((s.control & kPCIMSIPerVectorMasking) ? ", maskable)" : ", not maskable)");
  DisplayString(", address ");
  DisplayHex(s.address, 16);
  DisplayString(", data ");
  DisplayHex(s.data, 4);
  DisplayMessageKind(m, vector, apic_id);
  DisplayString(", command ");
  DisplayHex(s.command, 4);
  DisplayString((s.command & kPCICommandInterruptDisable) ? " (INTx off)" : " (INTx ON)");
  DisplayString(s.msix_was_on ? ", MSI-X was on: turned off\n" : ", MSI-X off\n");
  return true;
}

// How long QuiesceHandedOutInterrupts keeps interrupts unmasked after the
// handed-out functions' messages are masked, in milliseconds of TSC time.
constexpr uint64_t kExitDrainMs = 50;

void QuiesceHandedOutInterrupts() {
  // Called with interrupts masked. The unit's handler, if it bound one to
  // a line, must not run after the unit's end: the line runs nothing from
  // here on (LineEntry skips a closure with code 0), and IrqDispatch still
  // counts its vector.
  if (kRawUnitStart == RawUnitStart::kFnPkg2) D2QuiesceSecond();
  if (gFnLine != nullptr) LineUnbind(gFnLine); KRAKEN_LINE_STOP_TEST_CHECK()  // bind lock, then {0, 0} in one 16-byte store
  // Every function the unit was handed (bus mastering on for it) stops
  // sending messages: masked in its configuration space, read back
  // (pci_x64.h, MaskHandedOutMessages). No device register is written: the
  // runtime knows the PCI capability structure only. A message the
  // function sent before the mask is a posted write; the read back's
  // completion may not pass it (PCIe 6.0 2.4.1, D2a; an MSI or MSI-X
  // message is such a write, 2.2.7.1), so when the read returns, it has
  // reached the root complex. The remapping entries stay valid until the
  // window and the held report end (StopHandedOutInterrupts, after them on
  // the exit path, runtime_x64.cc), so such a message is
  // delivered and counted, not turned into a remapping fault.
  if (!MaskHandedOutMessages()) return;
  // Then the messages that reached the local APIC are taken: interrupts
  // unmasked for kExitDrainMs on this CPU, which the vectors target (the
  // BSP). The window also covers a delivery path that keeps no PCIe
  // ordering with the read (an emulator's interrupt injection). What can
  // run in it: a handed-out function's vector (counted; its handler does
  // nothing, a line runs nothing now), the self-test and forge vectors
  // (counted, empty), and a stray vector (counted once, EOI); none enters
  // the unit or writes its memory. The timer is not armed (tickless); the
  // builds that arm it get no window: PARK_TEST_TICKS's tick unparks a unit
  // thread (a TCB store), and LINE_SELFTEST's tick sends its own line, whose
  // closure is not cleared here. The STI comes after the masks read back
  // as written, or are reported as not masked (MaskHandedOutMessages writes
  // each and reads it back once through CfgWrite16Verify, whose LFENCE holds
  // later instructions).
  if (KRAKEN_PARK_TEST_TICKS != 0 || KRAKEN_LINE_SELFTEST != 0) return;
  if (ThisCpuIndex() != 0 || gTicksPerSecond == 0) return;
  const uint64_t limit = gTicksPerSecond / 1000 * kExitDrainMs;
  const uint64_t start = rdtsc();
  IrqEnable();
  while (rdtsc() - start < limit) cpu_relax();
  disable_interrupts();
}

#if !defined(KRAKEN_LEND_MODE)
#error "build with runtime/efi/build.sh: it says the handed-out function's lend mode (LEND_MODE)"
#endif
// The lend mode of the function handed to the unit (build.sh, LEND_MODE).
constexpr LendMode kLendMode = KRAKEN_LEND_MODE ? LendMode::kVouched : LendMode::kEnforced;

// Masks every redirection entry of every I/O APIC the MADT lists (MADT
// record type 1: id, reserved, address, GSI base): the stub takes no
// interrupt through them, and with interrupt remapping on a
// compatibility-format interrupt from one would be blocked and recorded as
// a fault. Registers (82093AA datasheet, 3.0): IOREGSEL at +0, IOWIN at
// +10h; register 1 holds the highest entry's number in bits 23:16; entry n
// is registers 10h + 2n (low half: mask in bit 16) and 11h + 2n. Says how
// many entries were unmasked.
static void MaskIoApics() {
  const uint8_t* end = reinterpret_cast<const uint8_t*>(gMadt) + gMadt->header.length;
  for (const uint8_t* p = reinterpret_cast<const uint8_t*>(gMadt) + sizeof(MADT); p + 2 <= end;) {
    uint8_t type = p[0], length = p[1];
    if (length < 2 || p + length > end) break;
    if (type == 1 && length >= 12) {
      uint32_t base;
      memcpy(&base, p + 4, sizeof base);
      MapDeviceRegisters(base, base + 4096);
      // Each select and its window access in one routine.
      auto* ioapic = reinterpret_cast<volatile uint32_t*>(uint64_t{base});
      uint32_t last = (IoApicRead(ioapic, 1) >> 16) & 0xFF, unmasked = 0;
      for (uint32_t n = 0; n <= last; ++n) {
        uint32_t low = IoApicRead(ioapic, 0x10 + 2 * n);
        if ((low & (1u << 16)) == 0) {
          ++unmasked;
          IoApicWrite(ioapic, 0x10 + 2 * n, low | (1u << 16));
        } KRAKEN_IOAPIC_TEST_STEP(ioapic, 0x10 + 2 * n, low)
      }
      DisplayString("ioapic: id ");
      DisplayUint64(p[2]);
      DisplayString(" at ");
      DisplayUint64(base);
      DisplayString(": ");
      DisplayUint64(last + 1);
      DisplayString(" entries masked (");
      DisplayUint64(unmasked);
      DisplayString(" were unmasked)\n"); KRAKEN_IOAPIC_TEST_SAY()
    }
    p += length;
  }
}

// Finds and sets up the PCI functions raw units may use, before the APs
// start, as MapRuntimeStartImage: the RTL8168 for a unit that takes one,
// else the virtio-net function (also for a unit without a start argument:
// the device-memory self-test uses it). A function is handed out only with
// the IOMMU translating its DMA (HandOutFunction). The device-memory pool
// is reserved first.
static void SetupPciFunctions() {
  if (kBoardIommuCheck) BoardIommuCheck(); GFXRO_HOOK();
  MaskIoApics();
  DevMemReservePool(KRAKEN_DEVMEM_POOL_MB << 20);
  DmarDomain* domain = nullptr;
  if (kRawUnitStart == RawUnitStart::kFnPkg2) { D2SetupFunctions(); return; } if (kRawUnitStart == RawUnitStart::kFnPkg) {
    gHaveFnPkg = KRAKEN_FNPKG_FIND(&gFnPkgFn);
    const FnPkgFn& fn = gFnPkgFn;
    PciFunctionId id = {fn.segment, fn.bus, fn.dev, fn.fn};
    // RTL_IRQ=msix: the table for EnableMsix. No CheckRtl8168MsixTable: the
    // unit's pieces leave the table and PBA out (BuildFnPkg).
    if (KRAKEN_RTL_MSIX && gHaveFnPkg) gHaveFnPkg = FindMsixTable(id, "fnpkg", &gFnMsix);
    gHaveFnPkg = HandOutFunction(gHaveFnPkg, id, "fnpkg", &domain);
    GFXFLIP_SETUP(); if (!gHaveFnPkg) return;  // the cursor image beside the unit (BOARD_GFX_CURSOR_SRC=1)
    gHaveFnPkg = KRAKEN_RTL_MSIX ? StartRtl8168Msix(id) : KRAKEN_FN_START_MSI(id);
    if (!gHaveFnPkg) return;
    BuildFnPkg();
    DevMemAddDevice(reinterpret_cast<uint64_t>(&gFnPkgObject), domain, kLendMode); KRAKEN_K6_REGISTER(&gFnPkgObject, id, KRAKEN_RTL_MSIX ? &gFnMsix : nullptr, gFnLine)
    return;
  }
  if (kRawUnitStart == RawUnitStart::kRtl8168) {
    gHaveRtl8168 = FindRtl8168(RtlFunctionSelector(), &gRtl8168);
    const Rtl8168Fn& fn = gRtl8168;
    PciFunctionId id = {fn.segment, fn.bus, fn.dev, fn.fn};
    if (KRAKEN_RTL_MSIX && gHaveRtl8168) gHaveRtl8168 = CheckRtl8168MsixTable(id, fn);
    gHaveRtl8168 = HandOutFunction(gHaveRtl8168, id, "rtl8168", &domain);
    if (!gHaveRtl8168) return;
    gHaveRtl8168 = KRAKEN_RTL_MSIX ? StartRtl8168Msix(id) : StartRtl8168Msi(id);
    if (!gHaveRtl8168) return;
#if KRAKEN_IR_SELFTEST == 2
    IrForgeSetup(id, gFnMessage, gFnVector);
#endif
    BuildRtl8168Pkg();
    DevMemAddDevice(reinterpret_cast<uint64_t>(&gRtl8168Object), domain, kLendMode); KRAKEN_K6_REGISTER(&gRtl8168Object, id, KRAKEN_RTL_MSIX ? &gFnMsix : nullptr, gFnLine)
    return;
  }
  gHaveVirtioNet = FindVirtioNet(&gVirtioNet);
  const VirtioNetFn& fn = gVirtioNet;
  PciFunctionId id = {fn.segment, fn.bus, fn.dev, fn.fn};
  gHaveVirtioNet = HandOutFunction(gHaveVirtioNet, id, "virtio-net", &domain);
#if KRAKEN_IR_SELFTEST == 1 || KRAKEN_IR_SELFTEST == 3
  IrRemapSelfTestSetup(gHaveVirtioNet, id);  // 3: with no function handed out
#endif
  GFXFLIP_SETUP(); if (!gHaveVirtioNet) return;
  BuildVirtioNetPkg();
  DevMemAddDevice(reinterpret_cast<uint64_t>(&gVirtioNetObject), domain, kLendMode); KRAKEN_K6_REGISTER(&gVirtioNetObject, id, nullptr, static_cast<LineSlot*>(nullptr))  // no MSI-X table (teardown: Function Mask only) and no line: DevMemSetLine skipped, so no line names this device (rebind's gate passes)
}

/* The size of the device-memory pool in MiB (build.sh, DEVMEM_POOL_MB). */
#if !defined(KRAKEN_DEVMEM_POOL_MB)
#error "build with runtime/efi/build.sh: it says how large the device-memory pool is"
#endif
static_assert(KRAKEN_DEVMEM_POOL_MB >= 1 && KRAKEN_DEVMEM_POOL_MB <= 1024);

// The raw unit's start block (start.h), alone in a zeroed page, or nullptr
// if the unit needs a function the stub did not accept: then it is not run.
static const SccStartBlock* gStartBlock = nullptr;

// Fills gStartBlock: n_words 0 for a unit without a start argument (hello1),
// else the carved virtio-net or RTL8168 package. Says why if the unit
// cannot start.
/* The lines of a version 4 or 5 start block (start.h) from tail on: L,
   then (slot, line) per line: the device's line (dev; null with
   RAW_UNIT_LINES=0), then the timer line (line_x64.h) when TIMER_LINE_US
   makes one, always last. Returns L, or -1 (the unit is not started) when
   the timer line could not be made. */
static int64_t WriteStartLines(uint64_t* tail, LineSlot* dev) {
  LineSlot* lines[2];
  uint64_t n = 0;
  if (KRAKEN_RAW_UNIT_LINES) lines[n++] = dev;
  if (kTimerLineUs != 0) {
    LineSlot* timer = TimerLine(0);  // the BSP, index 0
    if (timer == nullptr) {
      DisplayString("raw unit not started: it takes the timer line, and none was made\n");
      return -1;
    }
    lines[n++] = timer;
  }
  tail[0] = n;
  DisplayString("start block: lines ");
  DisplayUint64(n);
  for (uint64_t i = 0; i < n; ++i) {
    tail[1 + 2 * i] = reinterpret_cast<uint64_t>(lines[i]);
    tail[2 + 2 * i] = lines[i]->line;
    DisplayString(i == 0 ? ": slot " : "; slot ");
    DisplayUint64(tail[1 + 2 * i]);
    DisplayString(", line ");
    DisplayUint64(tail[2 + 2 * i]);
  }
  DisplayString("\n");
  return static_cast<int64_t>(n);
}

static void BuildStartBlock() {
  auto* block = reinterpret_cast<SccStartBlock*>(AllocatePages(1));
  // Identity-mapped: its address is a physical one. Not page 0 (a null
  // start block is a refused one, start.h) and, as shared memory, below
  // 2^44 - 4096 (start.h, "Placement"); MirrorLowerHalf refuses physical
  // memory at or above 2^44, so this holds but for the top page; checked.
  uint64_t at = reinterpret_cast<uint64_t>(block);
  if (at < 0x1000 || at + 0x1000 > (1ULL << 44) - 0x1000) {
    PANIC("BuildStartBlock: the start block is page 0 or not below 2^44 - 4096");
  }
  block->magic = kSccStartMagic;
  switch (kRawUnitStart) {
    case RawUnitStart::kNone:
      block->version = kSccStartVersion;
      block->n_words = 0;
      break;
    case RawUnitStart::kVirtioNet:
      if (!gHaveVirtioNet) {
        DisplayString(
            "raw unit not started: it takes a virtio-net function, and none was accepted\n");
        return;
      }
      block->version = kSccStartVersionVirtioNet;
      block->n_words = kSccVirtioNetPkgWords;
      block->devobj_lo = reinterpret_cast<uint64_t>(&gVirtioNetObject);
      block->devobj_hi = reinterpret_cast<uint64_t>(&gVirtioNetObject + 1);
      memcpy(block->words, &gVirtioNetPkg, sizeof(gVirtioNetPkg));
      break;
    case RawUnitStart::kRtl8168:
      if (!gHaveRtl8168) {
        DisplayString(
            "raw unit not started: it takes a 10ec:8168 function, and none was accepted\n");
        return;
      }
      if (gRtl8168Pkg.ticks_per_second == 0) {
        DisplayString("raw unit not started: the TSC rate is not known\n");
        return;
      }
      block->version = kSccStartVersionRtl8168;
      block->n_words = kSccRtl8168PkgWords;
      block->devobj_lo = reinterpret_cast<uint64_t>(&gRtl8168Object);
      block->devobj_hi = reinterpret_cast<uint64_t>(&gRtl8168Object + 1);
      memcpy(block->words, &gRtl8168Pkg, sizeof(gRtl8168Pkg));
      if (KRAKEN_RAW_UNIT_LINES) {
        // Version 4: the package, then L, then (slot, line) per line.
        if (gFnLine == nullptr) {
          DisplayString("raw unit not started: it takes the RTL8168's line, and none was made\n");
          return;
        }
        int64_t lines = WriteStartLines(block->words + kSccRtl8168PkgWords, gFnLine);
        if (lines < 0) return;
        block->version = kSccStartVersionRtl8168Lines;
        block->n_words = kSccRtl8168PkgWords + 1 + 2 * static_cast<uint64_t>(lines);
      }
      break;
    case RawUnitStart::kFnPkg2: D2BuildStartBlock(block); return; case RawUnitStart::kFnPkg: {
      if (!gHaveFnPkg) {
        DisplayString(
            "raw unit not started: it takes a window package, and no function was accepted\n");
        return;
      }
      // Version 5 (start.h): the package, then L and (slot, line) per line:
      // the function's line with RAW_UNIT_LINES, the timer line with
      // TIMER_LINE_US. No rate word.
      if (KRAKEN_RAW_UNIT_LINES && gFnLine == nullptr) {
        DisplayString("raw unit not started: it takes the function's line, and none was made\n");
        return;
      }
      memcpy(block->words, &gFnPkg, sizeof(gFnPkg));
      int64_t lines = WriteStartLines(block->words + kSccFnPkgWords, gFnLine);
      if (lines < 0) return;
      block->version = kSccStartVersionFnPkgLines;
      block->n_words = kSccFnPkgWords + 1 + 2 * static_cast<uint64_t>(lines);
      block->devobj_lo = reinterpret_cast<uint64_t>(&gFnPkgObject);
      block->devobj_hi = reinterpret_cast<uint64_t>(&gFnPkgObject + 1);
      break;
    }
  }
  DisplayString("start block at ");
  DisplayUint64(reinterpret_cast<uint64_t>(block));
  DisplayString(": version ");
  DisplayUint64(block->version);
  DisplayString(", ");
  DisplayUint64(block->n_words);
  DisplayString(" words\n");
  gStartBlock = block;
}

void WaitUsec(uint64_t usecs);
void WaitMsec(uint64_t msecs);

// The members of gApic's two sets (x64.h) that are not single routines.
// xAPIC IPI: XapicIpiSend (smp_ord_x64.asm), the destination in ICR high 31:24, which
// holds 8 bits.
static KRAKEN_SCC_ABI void XapicIpi(volatile uint32_t* lapic, uint32_t dest, uint32_t low) {
  if (dest > 0xFF) PANIC("apic: an xAPIC IPI destination above 255");
  XapicIpiSend(lapic, dest << 24, low);
}
// Until the ICR's delivery status (bit 12) is idle: xAPIC only (the
// x2APIC ICR has no such bit, SDM Vol. 3A 13.12.9).
static void XapicDelivered(volatile uint32_t* lapic) {
  while (ApicMmioRead(lapic, kLapicInterruptCommand0) & (1u << 12)) _mm_pause();
}
// INIT (level assert), INIT level de-assert, then STARTUP twice for
// 0800:0000, each followed by a wait for its delivery, ESR cleared around
// them. Each send is XapicIpiSend: ICR high and ICR low are written whole
// (the destination, then the low word), not read-modify-written.
static KRAKEN_SCC_ABI void XapicStartup(volatile uint32_t* lapic, uint32_t dest) {
  if (dest > 0xFF) PANIC("apic: an xAPIC STARTUP destination above 255");
  ApicMmioWrite(lapic, kLapicErrorStatus, 0);
  XapicIpiSend(lapic, dest << 24, 0x00C500);
  DisplayString("Waiting for INIT to be delivered.\n");
  XapicDelivered(lapic);
  WaitMsec(10);
  XapicIpiSend(lapic, dest << 24, 0x008500);
  DisplayString("Waiting for INIT (deassert) to be delivered.\n");
  XapicDelivered(lapic);
  WaitMsec(10);
  ApicMmioWrite(lapic, kLapicErrorStatus, 0);
  for (int j = 0; j < 2; ++j) {
    ApicMmioWrite(lapic, kLapicErrorStatus, 0);
    DisplayString("Sending STARTUP.\n");
    XapicIpiSend(lapic, dest << 24, 0x000608);
    WaitUsec(200);
    DisplayString("Waiting for STARTUP to be delivered.\n");
    XapicDelivered(lapic);
    ApicMmioWrite(lapic, kLapicErrorStatus, 0);
  }
}
// x2APIC: INIT (level assert), 10 ms, then STARTUP twice for 0800:0000,
// 200 us after each (X2apicIpiSend). No INIT level de-assert (not
// supported in x2APIC mode, SDM Vol. 3A 13.12.9) and no delivery wait.
static KRAKEN_SCC_ABI void X2apicStartup(volatile uint32_t* lapic, uint32_t dest) {
  ApicMsrWrite(lapic, kLapicErrorStatus, 0);
  DisplayString("Sending INIT.\n");
  X2apicIpiSend(lapic, dest, 0x00C500);
  WaitMsec(10);
  for (int j = 0; j < 2; ++j) {
    ApicMsrWrite(lapic, kLapicErrorStatus, 0);
    DisplayString("Sending STARTUP.\n");
    X2apicIpiSend(lapic, dest, 0x000608);
    WaitUsec(200);
  }
  ApicMsrWrite(lapic, kLapicErrorStatus, 0);
}
// xAPIC: the store, then the routine's MFENCE (ord_x64.asm). x2APIC: a
// WRMSR, which the CPU orders before a later WRMSR of the deadline
// without a fence (SDM Vol. 3A 13.5.4.1).
static KRAKEN_SCC_ABI void XapicLvtTscDeadline(volatile uint32_t* lapic, uint32_t value) {
  MmioWrite32Mfence(&lapic[kLapicLvtTimer], value);
}
static KRAKEN_SCC_ABI void X2apicLvtTscDeadline(volatile uint32_t* lapic, uint32_t value) {
  ApicMsrWrite(lapic, kLapicLvtTimer, value);
}
static KRAKEN_SCC_ABI void XapicResetLogical(volatile uint32_t* lapic) {
  ApicMmioWrite(lapic, kLapicDestinationFormat, 0xFFFFFFFF);
  ApicMmioWrite(lapic, kLapicLogicalDestination,
                (ApicMmioRead(lapic, kLapicLogicalDestination) & 0x00FFFFFF) | 1);
}
static KRAKEN_SCC_ABI void X2apicResetLogical(volatile uint32_t*) {}

ApicOps gApic = {&ApicMmioRead, &ApicMmioWrite,       &XapicIpi,
                 &XapicStartup, &XapicLvtTscDeadline, &XapicResetLogical};
static const ApicOps kX2apicOps = {&ApicMsrRead,   &ApicMsrWrite,         &X2apicIpiSend,
                                   &X2apicStartup, &X2apicLvtTscDeadline, &X2apicResetLogical};
bool gX2apic = false;

// This CPU's APIC id: CPUID.0BH:EDX, the whole 32-bit id in both modes,
// when leaf 0BH exists (subleaf 0's EBX not 0); otherwise
// CPUID.01H:EBX[31:24] (SDM Vol. 3A 13.12.8.1). entry.asm finds an AP's
// id the same way.
uint32_t ThisApicId() {
  uint32_t eax, ebx, ecx, edx;
  __cpuid(0, eax, ebx, ecx, edx);
  if (eax >= 0xB) {
    __cpuid_count(0xB, 0, eax, ebx, ecx, edx);
    if (ebx != 0) return edx;
  }
  __cpuid(1, eax, ebx, ecx, edx);
  return ebx >> 24;
}

// The local APIC's mode as the firmware left it (IA32_APIC_BASE.EXTD):
// gX2apic and gApic's set for it. First in Handoff, before anything reads
// either: interrupt remapping (SetupPciFunctions, dmar_x64.cc) sets IRTA.EIME
// from gX2apic, before ConfigureBspLapic.
static void ApicModeInit() {
  gX2apic = (rdmsr(kApicBaseMsr) & kApicExtd) != 0;
  if (gX2apic) gApic = kX2apicOps;
}

// The BSP's local APIC in that mode (EXTD kept), before any AP starts.
uint32_t ConfigureBspLapic() {
  uint64_t lapic_base_phy = rdmsr(kApicBaseMsr);
  if (!gX2apic) {  // x2APIC mode has EN = 1 (SDM Vol. 3A 13.12.1): no write
    wrmsr(kApicBaseMsr, (lapic_base_phy & ~0xFFFFULL) | kApicBaseMsrEnable);
  }
  // Mapped in both modes (a CPU's Cpu::lapic is not null once it has a
  // record); only the xAPIC set accesses it.
  auto lapic_vaddr = AllocateVirtualAddress(1);
  auto lapic_base = (volatile uint32_t*)Map4kPage(lapic_vaddr, lapic_base_phy,
                                                  PageType::kUncacheable);
  const uint32_t bsp_id = ThisApicId();
  if (gX2apic) {
    DisplayString("apic: x2APIC mode, as the firmware left it; BSP APIC id ");
    DisplayUint64(bsp_id);
    DisplayString("\n");
  }
  // The BSP is index 0 (CpuCensus).
  if (gCpus[0].lapic_id != bsp_id) PANIC("the BSP's APIC id changed since the census");
  gCpus[0].is_bsp = true;
  gCpus[0].lapic = lapic_base;
  return bsp_id;
}

extern "C" {
uint64_t* gCurrentGDT;
size_t gCurrentGDTSize;
uint64_t* gLongModeGDTP;
InterruptDescriptor64* gLongModeIDT;
uint64_t* gLongModeIDTP;
}  // extern "C"

// The GDTR and IDTR pseudo-descriptors (lgdt/lidt operands, [limit:16]
// [base:64], word-aligned), each in a 16-byte slot of their own: GDTR in
// 0-1, IDTR in 2-3 (FinishCommonTables). They used to follow the last TSS in
// the GDT's page, and with 253 or more CPUs ran past it into the IDT page,
// which AllocateVirtualAddress puts right after: IDT gates 0 and 1 were
// overwritten after they had been filled.
alignas(16) static uint64_t gTablePointers[4];
// The GDT's pages: null, code and data, then a 16-byte TSS descriptor for
// each of kMaxCpus CPUs (SetupStacksAndTables), contiguous in the lower
// half. The GDTR limit is 16 bits, so this holds up to 4094 CPUs.
constexpr size_t kGdtPages = ((3 + 2 * size_t{kMaxCpus}) * 8 + 0xFFF) / 0x1000;
// The IDT as SetupCommonTables filled it, compared with the IDT once the
// tables are finished (FinishCommonTables, the "idt:" line).
static InterruptDescriptor64 gIdtAsFilled[256];

extern "C" {
#define ISR_NN(f, n) f(InitIsr##n)
#define ISR_EXT_P(f, px) \
  ISR_NN(f, px##0)       \
  ISR_NN(f, px##1)       \
  ISR_NN(f, px##2)       \
  ISR_NN(f, px##3)       \
  ISR_NN(f, px##4)       \
  ISR_NN(f, px##5)       \
  ISR_NN(f, px##6)       \
  ISR_NN(f, px##7) ISR_NN(f, px##8) ISR_NN(f, px##9)
#define ISR_ALL(f) \
  ISR_NN(f, 0)     \
  ISR_NN(f, 1)     \
  ISR_NN(f, 2)     \
  ISR_NN(f, 3)     \
  ISR_NN(f, 4)     \
  ISR_NN(f, 5)     \
  ISR_NN(f, 6)     \
  ISR_NN(f, 7)     \
  ISR_NN(f, 8)     \
  ISR_NN(f, 9)     \
  ISR_EXT_P(f, 1)  \
  ISR_EXT_P(f, 2)  \
  ISR_EXT_P(f, 3)  \
  ISR_EXT_P(f, 4)  \
  ISR_EXT_P(f, 5)  \
  ISR_EXT_P(f, 6)  \
  ISR_EXT_P(f, 7)  \
  ISR_EXT_P(f, 8)  \
  ISR_EXT_P(f, 9)  \
  ISR_EXT_P(f, 10) \
  ISR_EXT_P(f, 11) \
  ISR_EXT_P(f, 12) \
  ISR_EXT_P(f, 13) \
  ISR_EXT_P(f, 14) \
  ISR_EXT_P(f, 15) \
  ISR_EXT_P(f, 16) \
  ISR_EXT_P(f, 17) \
  ISR_EXT_P(f, 18) \
  ISR_EXT_P(f, 19) \
  ISR_EXT_P(f, 20) \
  ISR_EXT_P(f, 21) \
  ISR_EXT_P(f, 22) \
  ISR_EXT_P(f, 23) \
  ISR_EXT_P(f, 24) \
  ISR_NN(f, 250)   \
  ISR_NN(f, 251) ISR_NN(f, 252) ISR_NN(f, 253) ISR_NN(f, 254) ISR_NN(f, 255)
#define ISR_DECL(n) extern uint64_t n;
ISR_ALL(ISR_DECL)
#define ISR_MKARR(n) &n,
};

uint64_t trips = 0;

/* A CPU exception (vectors 0-31; entry.asm, isr_stub), on any CPU, in the
   unit or in the kernel: a trap frame with the vector, the error code (0
   for a vector without one), the faulting rip and CR2 (debug.h, "Serial
   frames"), the same in text, bus mastering off for the functions handed
   out (StopHandedOutBusMastering), and this CPU halts with interrupts masked.
   Before, the CPU spun at a `jmp $` and said nothing. rsp is the interrupted
   code's: when it lies on IST 1 the exception came inside an interrupt
   handler, and one more line says so, with the rip the handler's interrupt
   interrupted (the CPU's frame at IST 1's top, which an exception on its
   own IST leaves whole; under TRAP_IST1=1 it is the exception's own frame,
   the overwrite IST 5 prevents). */
extern "C" const uint64_t gIsrStackBytes;  // below
extern "C" [[noreturn]] void TrapStub(uint64_t vector, uint64_t error, uint64_t rip,
                                      uint64_t cr2, uint64_t rsp) {
  disable_interrupts(); KRAKEN_TRAP_STOP_CLAIM(vector, error, rip, cr2, rsp) KRAKEN_UNIT_TRAP_ROUTE(vector, error, rip, cr2, rsp)
  uint64_t payload[4] = {vector, error, rip, cr2};
  SerialFrame(kSerialFrameTrap, payload, sizeof payload);
  DisplayString("cpu exception: vector ");
  DisplayUint64(vector);
  DisplayString(" error ");
  DisplayUint64(error);
  DisplayString(" rip ");
  DisplayUint64(rip);
  DisplayString(" cr2 ");
  DisplayUint64(cr2);
  DisplayString("\n");
  const uint64_t ist1_top = readgsqword(offsetof(Cpu, isr_stack_top));
  if (rsp < ist1_top && rsp >= ist1_top - gIsrStackBytes) {
    // The CPU's frame of the interrupt the handler runs for: rip at the top
    // minus 40 (ss, rsp, rflags, cs, rip; IST tops are 16-byte aligned).
    DisplayString("cpu exception: in an interrupt handler (IST 1); it interrupted rip ");
    DisplayUint64(*reinterpret_cast<const uint64_t*>(ist1_top - 40));
    DisplayString("\n");
  }
  // A page fault is never resolved (no fault commits a page: stacks are committed by the
  // check, stack_x64.h): say what the address is when it is stack memory.
  if (const char* where = vector == 14 ? StackFaultWhere(cr2) : nullptr) {
    DisplayString("cpu exception: the address is ");
    DisplayString(where);
    DisplayString("\n");
  }
  StopHandedOutInterrupts(false); KRAKEN_UNIT_STOP_ROUND_TRAP()  // pci_x64.h: no IOMMU step in a trap
  StopHandedOutBusMastering();
  halt_forever();
}

// The spurious-interrupt vector (ResetApic). On P6 family and Pentium
// processors bits 0-3 of the field are hardwired to ones (SDM Vol. 3A 13.9,
// p. 13-33); a vector whose low nibble is all ones arrives as written on
// every processor.
constexpr uint64_t kSpuriousVector = 0xFF;

// Interrupts taken on a vector that nothing handles (InterruptStub), on all
// CPUs.
uint64_t gStrayInterrupts = 0;

// Each CPU's interrupt stacks (SetupStacksAndTables): IST 1, for the
// interrupts (vectors 32-255); one each for NMI, #DF and #MC (IST 2-4), so
// that those three start on a good stack whatever they interrupt; and IST 5
// for the other exceptions (vectors 0-31). The IST switch is unconditional
// (SDM Vol. 3A 7.14.5, p. 7-23): an exception on the IST of the handler it
// interrupts restarts at that stack's top, over the handler's frames. With
// exceptions on their own IST an exception inside an interrupt handler
// leaves the handler's IST 1 frames whole, so "a handler's run is the most
// IST 1 holds" (handlers run with IF = 0 and do not nest) stays true, and
// TrapStub can say what the handler interrupted. Exceptions stay fatal
// (TrapStub halts): an exception inside an exception's report restarts at
// IST 5's top, which loses only the report.
constexpr size_t kIsrStackPages = 0x20;      // 128 KiB
constexpr size_t kIsrSmallStackPages = 0x4;  // NMI, #DF, #MC, the other exceptions
#ifndef KRAKEN_TRAP_IST1
#define KRAKEN_TRAP_IST1 0
#endif
constexpr uint8_t kExceptionIst = KRAKEN_TRAP_IST1 ? 1 : 5;
// IST 1's size, for the handler-context test (runtime_x64.h,
// KRAKEN_KABI_GUARD).
extern "C" const uint64_t gIsrStackBytes = kIsrStackPages * 4096;

#if KRAKEN_IRQ_SELFTEST
// The self-test's handlers (IrqSelfTest): vector 0x51 recurses on the
// interrupt stack until it is within kDeepMargin bytes of its bottom and
// keeps the lowest rsp it saw; vector 0x52 reads the page under IST 1, which
// is never mapped.
constexpr uint64_t kDeepMargin = 0x1000;
uint64_t gDeepLowestRsp = 0;
uint64_t gDeepCalls = 0;
uint64_t gSelfTestTaken = 0;  // interrupts taken on 0x51 and 0x52
// The registered handler's runs, and the last (env, vector) it was given.
uint64_t gSelfTestHandlerRuns = 0;
uint64_t gSelfTestHandlerArgs[2] = {};

static KRAKEN_SCC_ABI void SelfTestHandler(uint64_t env, uint64_t vector) {
  // System V lets a handler change every vector register; the interrupted
  // code must find xmm6 and xmm15 as it left them (IrqCallHandler). This
  // stub's C++ uses no vector registers, so naming them clobbered is moot.
  __asm__ volatile("pxor %%xmm6, %%xmm6\n\tpxor %%xmm15, %%xmm15" ::: "memory");
  gSelfTestHandlerArgs[0] = env;
  gSelfTestHandlerArgs[1] = vector;
  Xadd64(&gSelfTestHandlerRuns, 1);
}

static __attribute__((noinline)) uint64_t DeepFrame(uint64_t floor) {
  volatile uint8_t buf[1024];
  uint64_t rsp;
  __asm__ volatile("mov %%rsp, %0" : "=r"(rsp));
  buf[0] = static_cast<uint8_t>(rsp);
  buf[sizeof buf - 1] = buf[0];
  ++gDeepCalls;
  if (rsp < gDeepLowestRsp) gDeepLowestRsp = rsp;
  if (rsp - sizeof buf - 0x100 > floor) return buf[0] + DeepFrame(floor);
  return buf[sizeof buf - 1];
}
#endif

// The timer is tickless: with one runnable thread nothing interrupts the
// unit and a parked or idle CPU stays halted until a device interrupt or an
// IPI. The BSP's timer is set up at boot (TimerSetup) and armed only for a
// running thread's slice while another thread is runnable (ThreadTimerArm,
// thread_x64.h, "Preemption"). The builds whose test needs a tick
// (PARK_TEST_TICKS, LINE_SELFTEST) instead arm it periodically: one-shot,
// one period ahead, re-armed by its interrupt, and the slices are checked
// at its ends. The period is a real time, kTickHz from the TSC rate.
// TSC-deadline mode when CPUID.1:ECX[24] says the CPU has it (LVT timer
// mode 10b, IA32_TSC_DEADLINE; SDM Vol. 3A 13.5.4.1) and TIMER_LAPIC=1
// (build.sh) does not force the other; otherwise the LAPIC one-shot, with
// the count for one period measured against the TSC: the median of five
// 1 ms windows (LapicCalibrate), then checked by a long one-shot read
// twice in flight (LapicCheck), recalibrated once if it
// is off by more than 10%. A single short window could be stretched by a stall between the
// spin's end and the count's read (QEMU TCG: the vCPU descheduled), and
// every one-shot of the boot then fired late in proportion.
#ifndef KRAKEN_TIMER_LAPIC
#define KRAKEN_TIMER_LAPIC 0
#endif
constexpr bool kTickHook = KRAKEN_PARK_TEST_TICKS != 0 || KRAKEN_LINE_SELFTEST != 0;
constexpr uint64_t kTickHz = 10000;
constexpr uint32_t kTimerVector = 32;
constexpr uint32_t kLapicTimerCurrentCount = 0x390 >> 2;
constexpr uint32_t kLvtTimerTscDeadline = 2u << 17;
constexpr uint32_t kTscDeadlineMsr = 0x6E0;
static bool gTickTscDeadline = false;
extern "C" { uint32_t gTickCount = 0; }  // LAPIC one-shot: the count for one period
// The slices' timer (ThreadTimerArm): 0 none (a tick build's tick owns the
// timer, or the BSP has not set it up), 1 TSC-deadline, 2 the LAPIC
// one-shot. Read by ThreadWakeKick.
extern "C" uint32_t gTimerMode;
uint32_t gTimerMode = 0;

// One period ahead on this CPU.
static void ArmTick(volatile uint32_t* lapic) {
  if (gTickTscDeadline) {
    TscDeadlineWrite(rdtsc() + gTicksPerSecond / kTickHz);
  } else {
    ApicWrite(lapic, kLapicTimerInitialCount, gTickCount);
  }
}

// The LAPIC count for one period (1 / kTickHz s): five windows of 1 ms,
// each scaled by the TSC ticks it actually took (read after the count, so
// a stall before the read widens both); the median. The LVT timer is
// masked meanwhile (kLapicDisable). Prints the five values' spread.
static uint32_t LapicCalibrate(volatile uint32_t* lapic) {
  constexpr int kWindows = 5;
  const uint64_t period = gTicksPerSecond / kTickHz, window = gTicksPerSecond / 1000;
  uint64_t v[kWindows];
  for (int i = 0; i < kWindows; ++i) {
    ApicWrite(lapic, kLapicTimerInitialCount, 0xFFFFFFFF);
    const uint64_t start = rdtsc();
    while (rdtsc() - start < window) cpu_relax();
    const uint64_t counted = 0xFFFFFFFFu - ApicRead(lapic, kLapicTimerCurrentCount);
    const uint64_t took = rdtsc() - start;
    v[i] = counted * period / took;
    for (int j = i; j > 0 && v[j - 1] > v[j]; --j) {  // insertion: v[0..i] sorted
      const uint64_t t = v[j]; v[j] = v[j - 1]; v[j - 1] = t;
    }
  }
  ApicWrite(lapic, kLapicTimerInitialCount, 0);
  DisplayString("timer: LAPIC one-shot: count per period ");
  DisplayUint64(v[kWindows / 2]);
  DisplayString(" (median of 5 windows of 1 ms; min ");
  DisplayUint64(v[0]);
  DisplayString(", max ");
  DisplayUint64(v[kWindows - 1]);
  DisplayString(")\n");
  return v[kWindows / 2] == 0 ? 1 : static_cast<uint32_t>(v[kWindows / 2] > 0xFFFFFFFFu ? 0xFFFFFFFFu : v[kWindows / 2]);
}

// Three samples, each a 100 ms one-shot (the LVT masked: no interrupt)
// read twice in flight at least 2 ms apart, each read bracketed by TSC
// reads: the count's drop between the reads, against the TSC between the
// brackets' midpoints, gives the length of 1 ms of count, in percent of
// 1 ms. The arm's latency is not in it, and a stall between the reads
// (QEMU TCG: the vCPU descheduled) only widens the window, as both clocks
// run on; a stall inside a bracket widens that bracket, so the sample with
// the narrowest brackets is used. Only a stall rejects a sample: one
// whose window passed 1 s, or whose one-shot expired (count 0) at least
// 90 ms after the arm; 0 if all three are. One that expired sooner (the
// count more than 10% fast) or whose count did not drop (the LAPIC not
// counting) reads as far off (10 ms). A count calibrated too high
// lengthens every sample.
static uint64_t LapicCheck(volatile uint32_t* lapic) {
  const uint64_t ms = gTicksPerSecond / 1000;
  const uint64_t per_ms = uint64_t{gTickCount} * (kTickHz / 1000);
  const uint64_t want = uint64_t{gTickCount} * (kTickHz / 10);
  const uint32_t initial = want > 0xFFFFFFFFu ? 0xFFFFFFFFu : static_cast<uint32_t>(want);
  uint64_t best_slack = ~uint64_t{0}, best = 0;
  for (int i = 0; i < 3; ++i) {
    const uint64_t armed = rdtsc();
    ApicWrite(lapic, kLapicTimerInitialCount, initial);
    const uint64_t t0a = rdtsc();
    const uint64_t c0 = ApicRead(lapic, kLapicTimerCurrentCount);
    const uint64_t t0b = rdtsc();
    while (rdtsc() - t0b < 2 * ms) cpu_relax();
    const uint64_t t1a = rdtsc();
    const uint64_t c1 = ApicRead(lapic, kLapicTimerCurrentCount);
    const uint64_t t1b = rdtsc();
    ApicWrite(lapic, kLapicTimerInitialCount, 0);
    const uint64_t took = (t1a + t1b) / 2 - (t0a + t0b) / 2;
    if (c1 == 0 ? t1b - armed < 90 * ms : c1 >= c0) return 10 * 100;
    if (c1 == 0 || took > gTicksPerSecond) continue;
    const uint64_t slack = (t0b - t0a) + (t1b - t1a);
    if (slack >= best_slack) continue;
    best_slack = slack;
    // The window in hundredths of a percent of 1 ms (at most 10^7, as it
    // is at most 1 s), times per_ms (below 2^36): below 2^60.
    best = took * 10000 / ms * per_ms / ((c0 - c1) * 100);
  }
  return best;
}

// The BSP's timer, unarmed: the mode (and for the LAPIC one-shot the count
// for one period). The tick builds then start their tick (ArmTick); the
// others arm it for slices.
static void TimerSetup(volatile uint32_t* lapic) {
  if (gTicksPerSecond / kTickHz == 0) PANIC("timer: no TSC rate");
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  gTickTscDeadline = ((ecx >> 24) & 1) != 0 && KRAKEN_TIMER_LAPIC == 0;
  if (gTickTscDeadline) {
    // The LVT write before the MSR write (SDM Vol. 3A 13.5.4.1): the
    // set's member orders them (xAPIC: the routine's MFENCE, ord_x64.asm).
    gApic.lvt_tsc_deadline(lapic, kTimerVector | kLvtTimerTscDeadline);
  } else {
    ApicWrite(lapic, kLapicLvtTimer, kTimerVector | kLapicDisable);
    gTickCount = LapicCalibrate(lapic);
    // No clean sample (LapicCheck 0) keeps the count: the check could not
    // see the LAPIC, which says nothing against the calibration. Only a
    // stalled vCPU rejects all three samples, so on bare metal this should
    // never print; treat it as a finding.
    uint64_t pct = LapicCheck(lapic);
    bool ok = pct == 0 || (pct >= 90 && pct <= 110);
    if (pct == 0) {
      DisplayString("timer: LAPIC one-shot: no clean sample of three in flight; keeping the count\n");
    } else {
      DisplayString("timer: LAPIC one-shot: 1 ms of count, of the least disturbed of three samples in flight, took ");
      DisplayUint64(pct);
      DisplayString(ok ? "% of 1 ms (hex): ok\n" : "% of 1 ms (hex): off by more than 10%, calibrating again\n");
    }
    if (!ok) {
      gTickCount = LapicCalibrate(lapic);
      pct = LapicCheck(lapic);
      ok = pct == 0 || (pct >= 90 && pct <= 110);
      if (pct == 0) {
        DisplayString("timer: LAPIC one-shot: no clean sample of three in flight; keeping the count\n");
      } else {
        DisplayString("timer: LAPIC one-shot: 1 ms of count, of the least disturbed of three samples in flight, took ");
        DisplayUint64(pct);
        DisplayString(ok ? "% of 1 ms (hex): ok\n" : "% of 1 ms (hex): STILL OFF; one-shots will fire early or late in proportion\n");
      }
    }
    ApicWrite(lapic, kLapicLvtTimer, kTimerVector);
  }
  gTimerMode = kTickHook ? 0 : gTickTscDeadline ? 1 : 2;
  // Every boot says which timer it uses (a board photo shows it).
  DisplayString(kTickHook ? (gTickTscDeadline ? "timer: mode tick (TSC-deadline)\n" : "timer: mode tick (LAPIC one-shot)\n")
                          : (gTickTscDeadline ? "timer: mode TSC-deadline\n" : "timer: mode LAPIC one-shot\n"));
}

// Slices (thread_x64.h): ThreadTimerArm and ThreadTimerDisarm are NASM
// (ord_x64.asm): the BSP's one-shot at the TSC value deadline, or none, in
// gTimerMode's mode, with interrupts masked. They read gTimerMode,
// gTicksPerSecond, gTickCount and gX2apic by name, divide by kTickHz as a
// multiply by 346DC5D63886594Bh >> 75, and use the %gs offsets and
// constants pinned below with ThreadWakeKick's.
static_assert(kTickHz == 10000, "ThreadTimerArm's per-tick divide (ord_x64.asm)");

// ThreadWakeKick (ord_x64.asm), jumped to by ThreadUnparkTcb (runtime_x64.cc)
// after it pushed a wake: in handler context (rsp inside IST 1, as
// KRAKEN_KABI_GUARD tests) it returns, since its interrupt's end looks at
// the wake list; in thread context it arms the one-shot to fire at once (a
// TSC deadline of 1, long past; a LAPIC count of 1), interrupts masked
// around that, so that the preemption check runs (thread_x64.h,
// "Preemption"), whether or not the timer was armed (Cpu::timer_armed,
// gs:144): it may be armed for a far entry of the deadline queue, which the
// interrupt then re-arms (ThreadTimerExpire). Uses rax, rcx, rdx and r11,
// and one word of stack (pushfq).
static_assert(offsetof(Cpu, lapic) == 24 && offsetof(Cpu, timer_armed) == 144,
              "ThreadWakeKick's %gs offsets");
static_assert(kLapicTimerInitialCount * 4 == 0x380 && kTscDeadlineMsr == 0x6E0,
              "ThreadWakeKick's constants");
static_assert(0x800 + kLapicTimerInitialCount / 4 == 0x838, "ThreadWakeKick's x2APIC MSR");
// isr_standard_stub (entry.asm) writes the EOI: Cpu::lapic ([gs:24], above) +
// 0B0h in xAPIC mode, MSR 80Bh in x2APIC mode (gX2apic).
static_assert(kLapicEndOfInterrupt * 4 == 0xB0 && 0x800 + kLapicEndOfInterrupt / 4 == 0x80B,
              "isr_standard_stub's EOI");
// ThreadWakeKick's instructions are in ord_x64.asm (NASM): the IST test,
// then, in thread context with a timer mode set, PUSHFQ and CLI, the
// one-shot armed at once (WRMSR of IA32_TSC_DEADLINE = 1, or the LAPIC
// initial count = 1), Cpu::timer_armed = 1, and POPFQ. The two
// static_asserts above pin the %gs offsets and constants it uses; it reads
// gIsrStackBytes and gTimerMode (this file) by name.

#if KRAKEN_PARK_TEST_TICKS
// PARK_TEST_TICKS=k (build.sh): the BSP's timer interrupt unparks the unit's
// main thread every k ticks, as a device's handler would (scc_rt_unpark,
// runtime_x64.cc).
SccTcb* gParkTestThread = nullptr;
uint64_t gParkTestTicks = 0;
#endif

// True when the interrupt is to be ended: isr_standard_stub (entry.asm) then
// writes the EOI, after this returns.
extern "C" bool InterruptStub(uint64_t vector) { KRAKEN_DT_IRQ() KRAKEN_RSEQ_TEST_IRQ(vector)
#if KRAKEN_IRQ_SELFTEST
  if (vector == 0x51 || vector == 0x52) {
    auto lapic = (uint32_t* volatile)readgsqword(offsetof(Cpu, lapic));
    uint64_t bottom = readgsqword(offsetof(Cpu, isr_stack_top)) - kIsrStackPages * 4096;
    if (vector == 0x51) {
      gDeepLowestRsp = ~uint64_t{0};
      DeepFrame(bottom + kDeepMargin);
    } else {
      DisplayString("irq selftest: reading ");
      DisplayUint64(bottom - 8);
      DisplayString(", under the interrupt stack, from a handler\n");
      (void)*reinterpret_cast<volatile uint64_t*>(bottom - 8);
    }
    ApicWrite(lapic, kLapicEndOfInterrupt, 0);
    Xadd64(&gSelfTestTaken, 1);
    return false;
  }
#endif
  if (vector == kSpuriousVector) {
    // A spurious interrupt sets no in-service bit: return without an EOI
    // (SDM Vol. 3A 13.9, p. 13-33).
    return false;
  }
  if (vector == kTimerVector) {
    // lapic timer vector: only the test builds' tick (kTickHook) arms it.
    const uint32_t index = ThisCpuIndex();  // 0 is the BSP
    auto lapic = (uint32_t* volatile)readgsqword(offsetof(Cpu, lapic));
    // ever_tripped |= (1ULL << index);
    if (index == 0) {
      // DisplayString("lapic timer on proc 0 tripped: ");
      // DisplayUint64(trips++);
      // DisplayString("\n");
      // SV(&vector);
      // SV(&lapic);
      // DV(vector);
      // DV(trips++);
      // DV(ever_tripped);
      // DV(((uint64_t*)bfi::video_base)[318]);
    }
#if KRAKEN_LINE_SELFTEST
    if (index == 0) LineSelfTestTick(lapic);
#endif
#if KRAKEN_PARK_TEST_TICKS
    if (index == 0 && gParkTestThread != nullptr &&
        ++gParkTestTicks % KRAKEN_PARK_TEST_TICKS == 0) {
      KRAKEN_DT_TICK_WAKE(gParkTestThread, lapic)
    }
#endif
    if (kTickHook && index == 0) ArmTick(lapic);
    // The one-shot has fired (ThreadTimerArm): the deadline queue's expired
    // entries run and the timer is armed for the next (thread_x64.h); the
    // preemption check follows this (entry.asm). In the tick builds the
    // tick owns the timer, and every tick looks at the queue.
    if (!kTickHook) gCpus[index].timer_armed = 0;
    ThreadTimerExpire();
    return true;
  } else if (vector > 32 && (KRAKEN_SMP_VECTOR_OR(vector) KRAKEN_DT_NIC_DISPATCH(vector))) {
    // A registered vector (irq_x64.h) or an IPI (smp_x64.cc): the EOI after its handler.
    return true;
  } else if (vector > 32) {
#if defined(KRAKEN_DEBUG) && !KRAKEN_IRQ_SELFTEST
    // Debug images stop here, for a debugger to look.
    for (;;) {
      auto lapic_id = readgsdword(offsetof(Cpu, lapic_id));
      DisplayString("Unexpected vector ");
      DisplayUint64(vector);
      DisplayString(" on lapic ");
      DisplayUint64(lapic_id);
      DisplayString("\n");
    }
#else
    // Count it, end it and go on. The EOI clears its in-service bit, which
    // would otherwise hold off this priority class and those below it, the
    // timer's included (SDM Vol. 3A 13.8.5, p. 13-31). Said once.
    if (Xadd64(&gStrayInterrupts, 1) == 0) {
      DisplayString("irq: vector ");
      DisplayUint64(vector);
      DisplayString(" on lapic ");
      DisplayUint64(readgsdword(offsetof(Cpu, lapic_id)));
      DisplayString(" has no handler: counted and ended (said once)\n");
    }
    return true;
#endif
  } else {
    for (;;) {
      //SV(vector);
      DisplayString("Unexpected vector ");
      DisplayUint64(vector);
      DisplayString("\n");
    }
  }
}

void SetupCommonTables() {
  auto table_page = AllocateVirtualAddress(kGdtPages);
  auto table_phy = AllocatePages(kGdtPages);
  void* tables = Map4kPage(table_page, table_phy, PageType::kWriteBack);
  for (size_t p = 1; p < kGdtPages; ++p) {
    Map4kPage(table_page + p * 0x1000, table_phy + p * 0x1000, PageType::kWriteBack);
  }
  gCurrentGDT = (uint64_t*)tables;
  gCurrentGDT[0] = 0;
  gCurrentGDT[1] = 0x00209A0000000000ULL;
  gCurrentGDT[2] = 0x0000920000000000ULL;
  gCurrentGDTSize = 3;

  auto idt_page = AllocateVirtualAddress(1);
  auto idt_phy = AllocatePages(1);
  auto* idt_base = (InterruptDescriptor64*)Map4kPage(idt_page, idt_phy,
                                                     PageType::kWriteBack);
  void* all_isrs[] = {ISR_ALL(ISR_MKARR)}; KRAKEN_DRIVE_DB_GATE(all_isrs);
  all_isrs[kRseqFbVector] = &RseqFbEntry;  // the restartable sequences' fallback (rseq_x64.h), IST 1
  for (size_t i = 0; i < 256; ++i) {
    idt_base[i].offset_1 = (uint64_t)all_isrs[i] & 0xFFFF;
    idt_base[i].offset_2 = ((uint64_t)all_isrs[i] >> 16) & 0xFFFF;
    idt_base[i].offset_3 = ((uint64_t)all_isrs[i] >> 32);
    // ist in tss: interrupts on IST 1 (kIsrStackPages); NMI, #DF and #MC
    // on IST 2-4; the other exceptions on IST 5 (kExceptionIst), so that an
    // exception taken inside a handler does not restart over the handler's
    // frames on IST 1. TRAP_IST1=1 (build.sh, a negative control) keeps
    // them on IST 1.
    idt_base[i].ist = i == 2 ? 2 : i == 8 ? 3 : i == 18 ? 4 : i < 32 ? kExceptionIst : 1; KRAKEN_DRIVE_DB_IST(idt_base[i], i);
    idt_base[i].selector = 0x8;          // cs
    idt_base[i].type_attributes = 0x8E;  // present | interrupt gate
  }
  gLongModeIDT = idt_base;
  memcpy(gIdtAsFilled, idt_base, sizeof(gIdtAsFilled));
}

#if !defined(KRAKEN_CARVE_NEG)
#define KRAKEN_CARVE_NEG 0
#endif
// The boot carve (frame_alloc_x64.h): the current frame, its next free byte
// and its end; frames taken; requests the bump served instead.
static uint64_t gCarveNext = 0, gCarveEnd = 0;
static uint64_t gCarveFrames = 0, gCarveFallbacks = 0;
static uint64_t gCarveFirst = 0;  // the first frame taken (FRAME_PERM_NEG's stray free)

uint64_t BootCarvePages(uint64_t pages) {
  const uint64_t bytes = pages * 4096;
  if (bytes <= kFrameBytes) {
    if (gCarveEnd - gCarveNext < bytes) {
      // CARVE_NEG=1 (build.sh, a test build): no frame, every request to the bump.
      const uint64_t frame = KRAKEN_CARVE_NEG ? 0 : FrameAllocPermanent();
      if (frame != 0) {
        if (gCarveFirst == 0) gCarveFirst = frame;
        gCarveNext = frame;
        gCarveEnd = frame + kFrameBytes;
        ++gCarveFrames;
      }
    }
    if (gCarveEnd - gCarveNext >= bytes) {
      const uint64_t p = gCarveNext;
      gCarveNext += bytes;
      ZeroPages(reinterpret_cast<void*>(p), pages);  // frames are not zeroed
      return p;
    }
  }
  ++gCarveFallbacks;
  return AllocatePages(pages);
}

void BootCarveReport() {
  DisplayString("carve: per-CPU memory from frames ");
  DisplayUint64(gCarveFrames);
  DisplayString(", requests the bump served ");
  DisplayUint64(gCarveFallbacks);
  DisplayString(gCarveFallbacks == 0 ? "\n" : " (no frame: the bump instead)\n");
#if defined(KRAKEN_FRAME_PERM_NEG) && KRAKEN_FRAME_PERM_NEG == 1
  // FRAME_PERM_NEG=1 (build.sh, a test build): a stray free of the first carve
  // frame, still in use, which FrameFreeChecked must refuse.
  DisplayString(gCarveFirst != 0 && !FrameFreeChecked(gCarveFirst) ? "carve: a free of a carve frame: refused\n"
                                                                    : "carve: a free of a carve frame: ACCEPTED\n");
#elif defined(KRAKEN_FRAME_PERM_NEG) && (KRAKEN_FRAME_PERM_NEG == 2 || KRAKEN_FRAME_PERM_NEG == 3)
  // FRAME_PERM_NEG=2 (build.sh, a test build): a stray free of the frame under
  // every 2 MiB page of S, mapped for the life of the boot, each of which
  // FrameFreeChecked must refuse. Pages from the bump are no frame and are
  // counted apart; qemu_smoke compares the count of frames with the heap line's.
  // FRAME_PERM_NEG=3 makes the same probe on an S of both kinds (HoldFramesForBump).
  {
    uint64_t frames = 0, refused = 0, bump = 0;
    for (uint64_t off = 0; off < HeapMappedBytes(); off += uint64_t{2} << 20) {
      const uint64_t s_pa = PhysicalAddressForVirtualAddress(HeapSBase() + off);
      if (!InFrameBlock(s_pa)) {
        ++bump;
        continue;
      }
      ++frames;
      if (!FrameFreeChecked(s_pa)) ++refused;
    }
    DisplayString("heap: a free of every S frame: refused ");
    DisplayUint64(refused);
    DisplayString(" of ");
    DisplayUint64(frames);
    DisplayString(", bump pages ");
    DisplayUint64(bump);
    DisplayString("\n");
  }
#endif
}

#if defined(KRAKEN_FRAME_PERM_NEG) && KRAKEN_FRAME_PERM_NEG == 3
// FRAME_PERM_NEG=3 (build.sh, a test build): right before HeapSetup, frames are
// held back (FrameAlloc) until only two fewer are free than S has pages, so S
// takes its last two pages from the bump and the rest from frames; right after
// HeapSetup every held frame goes back. The probe above then walks an S of both
// kinds, and qemu_smoke wants both counts above 0 and equal to the heap line's.
static constexpr uint32_t kHeldMax = 4096;
static uint64_t gHeld[kHeldMax];
static uint32_t gHeldCount = 0;

static void HoldFramesForBump(uint64_t heap_bytes) {
  const uint64_t pages = (heap_bytes + (uint64_t{2} << 20) - 1) >> 21;
  const uint64_t keep = pages > 2 ? pages - 2 : 0;
  while (FramesFree() > keep) {
    const uint64_t f = FrameAlloc();
    if (f == 0) break;
    if (gHeldCount == kHeldMax) PANIC("heap: forced bump: more frames to hold back than the list has room for");
    gHeld[gHeldCount++] = f;
  }
}

static void GiveBackHeldFrames() {
  uint32_t back = 0;
  for (uint32_t i = 0; i < gHeldCount; ++i) back += FrameFreeChecked(gHeld[i]) ? 1 : 0;
  DisplayString("heap: forced bump: frames held back ");
  DisplayUint64(gHeldCount);
  DisplayString(", given back ");
  DisplayUint64(back);
  DisplayString("\n");
  if (back != gHeldCount) PANIC("heap: forced bump: a held frame would not go back");
}
#endif

// Every CPU's allocation block (x64.h, Cpu::alloc_block): one line each, in
// the image's data (lower half, shared memory), all {0, 0} until the CPU's
// first allocation takes a group of S (heap_x64.h; SccRtAlloc).
AllocBlock gAllocBlocks[kMaxCpus];

// The heap: S, L and the region table (heap_x64.h), once the MADT walk has
// counted the CPUs (SetupApLapics) and before WakeupAPs.
static void SetupHeap() {
  constexpr uint64_t kHeapBytes = uint64_t{KRAKEN_HEAP_MB} << 20;
#if defined(KRAKEN_FRAME_PERM_NEG) && KRAKEN_FRAME_PERM_NEG == 3
  HoldFramesForBump(HeapMappedFor(kHeapBytes, gCpuCount));
#endif
  KRAKEN_SIDEMAP_INIT(kHeapBytes, gCpuCount); KRAKEN_HEAPZ_BEGIN(); HeapSetup(kHeapBytes, gCpuCount); KRAKEN_SIDEMAP_CHECK(); KRAKEN_HEAPZ_END(); HeapLimitLine(kHeapBytes); HeapBudgetWarn(kHeapBytes, gCpuCount); KRAKEN_MARK_INIT(); KRAKEN_HEAL_MARK_INIT(gCpuCount);
#if defined(KRAKEN_FRAME_PERM_NEG) && KRAKEN_FRAME_PERM_NEG == 3
  GiveBackHeldFrames();
#endif
}

void SetupStacksAndTables(Cpu& cpu) {
  if (gCurrentGDTSize + 2 > kGdtPages * 0x1000 / 8) {
    PANIC("GDT too big.");
  }
  // The CPU's kernel stack, where CpuEntryPoint and the kernel run, is
  // thread-private: in the upper half (start.h, "Placement"). The ISR stack
  // and the descriptor tables are the kernel's alone and stay in the lower
  // half; no unit is given their addresses.
  constexpr size_t kStackPages = 0x10;
  auto stack_bottom = AllocateUpperVirtualAddress(kStackPages);
  auto stack_phy = BootCarvePages(kStackPages);
  for (size_t s = 0; s < kStackPages; ++s) {
    Map4kPage(stack_bottom + s * 4096, stack_phy + s * 4096,
              PageType::kWriteBack);
  }
  cpu.stack_top = stack_bottom + kStackPages * 4096;

  // Each interrupt stack (kIsrStackPages) sits above a page that is never
  // mapped, so that running off its bottom faults instead of writing what
  // lies below.
  auto interrupt_stack = [](size_t pages) {
    auto bottom = AllocateVirtualAddress(pages + 1) + 4096;
    auto phy = BootCarvePages(pages);
    for (size_t s = 0; s < pages; ++s) {
      Map4kPage(bottom + s * 4096, phy + s * 4096, PageType::kWriteBack);
    }
    return bottom + pages * 4096;
  };
  cpu.isr_stack_top = interrupt_stack(kIsrStackPages);
  uint64_t small_isr_stack_tops[4];  // IST 2-5: NMI, #DF, #MC, the other exceptions
  for (auto& top : small_isr_stack_tops) top = interrupt_stack(kIsrSmallStackPages); gExceptionIstTop[cpu.index] = kExceptionIst == 1 ? cpu.isr_stack_top : small_isr_stack_tops[kExceptionIst - 2];  // TrapStub's frame read (below)

  auto table_page = AllocateVirtualAddress(1);
  auto table_phy = BootCarvePages(1);
  void* tables = Map4kPage(table_page, table_phy, PageType::kWriteBack);
  auto* tss = (TaskStateSegment*)tables;
  tss->iopb = sizeof(TaskStateSegment);
  tss->rsp[0].low = cpu.stack_top;
  tss->rsp[0].high = cpu.stack_top >> 32;
  tss->ist[0].low = cpu.isr_stack_top;
  tss->ist[0].high = cpu.isr_stack_top >> 32;
  for (size_t k = 0; k < 4; ++k) {
    tss->ist[k + 1].low = small_isr_stack_tops[k];
    tss->ist[k + 1].high = small_isr_stack_tops[k] >> 32;
  }
  cpu.tss = gCurrentGDTSize * 8;
  auto tss_int = (uint64_t)tss;
  static_assert(sizeof(TaskStateSegment) - 1 < 0xFFFF);

  gCurrentGDT[gCurrentGDTSize] = (sizeof(TaskStateSegment) - 1);
  gCurrentGDT[gCurrentGDTSize] |= (tss_int & 0xFFFF) << 16;
  gCurrentGDT[gCurrentGDTSize] |= ((tss_int >> 16) & 0xFF) << 32;
  gCurrentGDT[gCurrentGDTSize] |= ((tss_int >> 24) & 0xFF) << 56;
  gCurrentGDT[gCurrentGDTSize] |=
      0x89ULL << 40;  // Access byte (Present | Available TSS)
  gCurrentGDT[gCurrentGDTSize + 1] = tss_int >> 32;
  gCurrentGDTSize += 2;

  // The heap (scc_rt_alloc) is shared memory: lower half, mirrored, so that
  // coloured references to it work. TCBs are not here: each is in a slot of
  // the slot window, mapped when it is handed out (runtime_x64.cc,
  // AllocSlot). Every CPU allocates from its own block, a group of S
  // (heap_x64.h; SetupHeap, after this walk), taken at its first allocation.
  cpu.alloc_block = &gAllocBlocks[cpu.index];
  cpu.block_start = nullptr;
  cpu.block_end = nullptr;
}

// The census of the CPUs, before any device is set up (a device's line is
// placed on one of them, line_x64.h): every enabled CPU of the MADT (types
// 0 and 9) gets the next dense index, the BSP (ThisApicId) keeping 0, and
// its APIC id in gApicIds and gCpus[i]; gCpuCount counts them. In xAPIC
// mode an x2APIC id above 254 is skipped (it does not fit ICR high 31:24);
// in x2APIC mode every id is kept. A CPU beyond the limit (KRAKEN_CPU_LIMIT,
// kMaxCpus) is skipped. Reads only the MADT and gX2apic (ApicModeInit).
static void CpuCensus() {
  const uint32_t bsp_id = ThisApicId();
  gCpus[0].index = 0;
  gCpus[0].lapic_id = bsp_id;
  gApicIds[0] = bsp_id;
  gCpuCount = 1;
  const uint8_t* pmax = (uint8_t*)gMadt + gMadt->header.length;
  const uint8_t* p = (uint8_t*)gMadt + sizeof(MADT);
  bool bsp_seen = false;
  while (p < pmax) {
    MADTRecord* record = (MADTRecord*)p;
    p += record->length;
    if (record->type == kProcessorLocalAPIC || record->type == kProcessorLocalX2APIC) {
      bool x2 = record->type == kProcessorLocalX2APIC;
      uint32_t apic_id = x2 ? record->x2apic.x2apic_id : record->lapic.apic_id;
      uint32_t flags = x2 ? record->x2apic.flags : record->lapic.flags;
      if ((flags & 1) != 1) {
        DisplayString("(Processor is not enabled; skipping.)");
        if (apic_id == bsp_id) {
          PANIC("Fatal: boostrap processor is not enabled?");
        }
        continue;
      }
      if (apic_id == bsp_id) {
        if (bsp_seen) PANIC("the MADT lists the BSP's APIC id twice");
        bsp_seen = true;
      } else if ((!gX2apic && apic_id > 254) || gCpuCount == KRAKEN_CPU_LIMIT) {
        DisplayString(!gX2apic && apic_id > 254 ? "cpu: x2APIC id above 254 skipped (xAPIC mode): "
                                    : KRAKEN_CPU_LIMIT_SKIPPED);
        DisplayUint64(apic_id);
        DisplayString("\n");
        continue;
      } else {
        for (uint32_t i = 0; i < gCpuCount; ++i) {
          if (gApicIds[i] == apic_id) PANIC("the MADT lists an APIC id twice");
        }
        const uint32_t index = gCpuCount++;
        gApicIds[index] = apic_id;
        gCpus[index].lapic_id = apic_id;
        gCpus[index].index = index;
      }
    }
  }
  if (!bsp_seen) PANIC("the BSP's APIC id is not in the MADT");
}

// Every CPU of the census (CpuCensus): its local APIC mapped (the BSP's
// is ConfigureBspLapic's) and its stacks and tables.
void SetupApLapics() {
  for (uint32_t index = 0; index < gCpuCount; ++index) {
    auto& cpu = gCpus[index];
    if (!cpu.lapic) {
      auto ap_lapic_vaddr = AllocateVirtualAddress(1);
      cpu.lapic = (volatile uint32_t*)Map4kPage(ap_lapic_vaddr, 0,
                                                PageType::kUncacheable);
    }
    SetupStacksAndTables(cpu);
  }
}

void FinishCommonTables() {
  // [limit:16][base:64], word-aligned, in gTablePointers (not in the
  // GDT's page). The limit is the last valid byte's offset (SDM Vol. 3A
  // 3.5.1), as for the IDT below.
  uint16_t* uint_tables_limit = (uint16_t*)&gTablePointers[0];
  *uint_tables_limit = (char*)&gCurrentGDT[gCurrentGDTSize] -
                       (char*)&gCurrentGDT[0] - 1;
  uint64_t* uint_tables_ptr = (uint64_t*)(uint_tables_limit + 1);
  *uint_tables_ptr = (uint64_t)&gCurrentGDT[0];
  gLongModeGDTP = &gTablePointers[0];

  uint16_t* idt_limit = (uint16_t*)&gTablePointers[2];
  // The limit should always be one less than an integral multiple of 8.
  *idt_limit = (char*)&gLongModeIDT[256] - (char*)&gLongModeIDT[0] - 1;
  uint64_t* idt_ptr = (uint64_t*)(idt_limit + 1);
  *idt_ptr = (uint64_t)&gLongModeIDT[0];
  gLongModeIDTP = (uint64_t*)idt_limit;

  // Nothing between SetupCommonTables and here may change a gate.
  uint32_t changed = 0, first = 0;
  for (uint32_t v = 0; v < 256; ++v) {
    const uint64_t* now = reinterpret_cast<const uint64_t*>(&gLongModeIDT[v]);
    const uint64_t* then = reinterpret_cast<const uint64_t*>(&gIdtAsFilled[v]);
    if ((now[0] != then[0] || now[1] != then[1]) && changed++ == 0) first = v;
  }
  DisplayString("idt: gates changed since filled ");
  DisplayUint64(changed);
  if (changed != 0) {
    DisplayString(", the first ");
    DisplayUint64(first);
  }
  DisplayString(changed == 0 ? ": ok\n" : ": WRONG\n");
}

/// Wait for at least `usecs` usecs.
void WaitUsec(uint64_t usecs) {
  uint64_t tsc = __rdtsc();
  uint64_t acc = 0;
  usecs *= gTicksPerUsec;
  while (acc < usecs) {
    uint64_t new_tsc = __rdtsc();
    if (tsc < new_tsc) {
      acc += (new_tsc - tsc);
    }
    tsc = new_tsc;
    _mm_pause();
  }
}

/// Wait for at least `msecs` msecs.
void WaitMsec(uint64_t msecs) { WaitUsec(msecs * 1000); }

// Starts gCpus[1..gCpuCount) (SetupApLapics), in the MADT's order.
void WakeupAPs() {
  gAwakeCpus = 1;  // the BSP is awake
  volatile uint32_t* lapic_base = gCpus[0].lapic;
  const uint64_t cpu_count = gCpuCount;
  for (uint32_t index = 1; index < gCpuCount; ++index) {
    {
      const uint32_t apic_id = gCpus[index].lapic_id;
      DisplayString("Starting AP.\n");
      gApic.startup(lapic_base, apic_id);
    }
  }
  while (gAwakeCpus != cpu_count) {
    DisplayString("Waiting for APs to wake up: ");
    DisplayUint64(gAwakeCpus);
    DisplayString(" online out of ");
    DisplayUint64(cpu_count);
    DisplayString(" with BootstrapDebugCounter=");
    DisplayUint64(*gBootstrapDebugCounter);
    DisplayString("\n");
    WaitMsec(1000);
  }
  DisplayUint64(cpu_count);
  DisplayString(" total CPUs online\n");
}

// Flushes the whole TLB, global entries included: by clearing and setting
// CR4.PGE if it is set, else by reloading CR3 (SDM 14.11.8 steps 6 and 7),
// which flushes everything only because CR4.PCIDE is clear
// (CheckPagingMode).
static void FlushTlb() {
  uint64_t cr4 = readcr4();
  if (cr4 & kCr4Pge) {
    writecr4(cr4 & ~kCr4Pge);
    writecr4(cr4);
  } else {
    writecr3(readcr3());
  }
}

// Loads kKrakenPat (x64.h) into the BSP's IA32_PAT; the APs load it in
// ap_entry.asm before they enable paging, and check it in CpuEntryPoint.
// Reads the firmware's value first and prints it, before any check, so that
// a refusal always shows it; refuses if it holds a reserved type, or if a
// live mapping selects an entry whose type would change (entry 5 at least,
// unless the firmware already made it WC).
// SDM 14.12.4 asks for the invalidation of every affected TLB entry and
// paging-structure cache, and cache flushes where needed, for example by
// the procedure of SDM 14.11.8; this is that procedure on one CPU without
// the MTRR steps: interrupts masked, no-fill cache mode (CR0.CD=1, NW=0),
// WBINVD, TLB flush, the write, WBINVD and TLB flush again, then normal
// cache mode.
uint64_t gFirmwarePat = 0;

void ProgramPat() {
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  if ((edx & (1u << 16)) == 0) PANIC("no PAT (CPUID.01H:EDX[16] clear)");
  uint64_t old_pat = rdmsr(kPatMsr);
  gFirmwarePat = old_pat;
  uint8_t changed = 0;  // bit i: entry i gets another type
  for (unsigned i = 0; i < 8; ++i) {
    if (((old_pat ^ kKrakenPat) >> (8 * i)) & 0xFF) changed |= 1u << i;
  }
  DisplayString("IA32_PAT ");
  DisplayHex(old_pat, 16);
  DisplayString(old_pat == kPatPowerUp ? ": the power-up value" : ": the firmware's value");
  DisplayString(", entries changed (bit mask) ");
  DisplayUint64(changed);
  DisplayString("\n");
  for (unsigned i = 0; i < 8; ++i) {
    uint64_t t = (old_pat >> (8 * i)) & 0xFF;
    // Valid types: 0 UC, 1 WC, 4 WT, 5 WP, 6 WB, 7 UC- (SDM Table 14-10).
    if (t == 2 || t == 3 || t > 7) PANIC("the firmware's IA32_PAT holds a reserved type");
  }
  uint64_t va, entry;
  unsigned index;
  if (changed != 0 && FindPatIndexUser(changed, &va, &entry, &index)) {
    DisplayString("page ");
    DisplayUint64(va);
    DisplayString(" entry ");
    DisplayUint64(entry);
    DisplayString(" selects PAT entry ");
    DisplayUint64(index);
    DisplayString(": type ");
    DisplayUint64((old_pat >> (8 * index)) & 0xFF);
    DisplayString(" would become ");
    DisplayUint64((kKrakenPat >> (8 * index)) & 0xFF);
    DisplayString("\n");
    if (index == kPatWcIndex) {
      PANIC("a mapping selects PAT entry 5, which would become WC");
    }
    PANIC("a mapping selects a PAT entry whose type would change");
  }
  disable_interrupts();
  uint64_t cr0 = readcr0();
  writecr0((cr0 | kCr0Cd) & ~kCr0Nw);
  _wbinvd();
  FlushTlb();
  wrmsr(kPatMsr, kKrakenPat);
  _wbinvd();
  FlushTlb();
  writecr0(cr0 & ~(kCr0Cd | kCr0Nw));
  if (rdmsr(kPatMsr) != kKrakenPat) PANIC("IA32_PAT did not take the value");
}

// The counter check at boot: whether a unit may be handed the TSC's rate.
// A thread may move to another CPU between two of its reads, so a rate is
// only meaningful if every CPU's TSC counts the same time. Two checks, after
// WakeupAPs and before the unit runs:
// - the invariant TSC flag, CPUID.80000007H:EDX[8] (SDM vol. 3 20.17.1): the
//   TSC runs at a constant rate in every ACPI P-, C- and T-state;
// - a direct cross-CPU check: for each AP, in kTscRounds rounds, the BSP
//   reads its TSC (t0) and asks the AP; the AP reads its TSC (t1) and
//   publishes it; the BSP sees it and reads again (t2). Every round must give
//   t0 <= t1 <= t2: the AP's read happened between the BSP's two, so the two
//   counters cannot differ by more than the round's t2 - t0. The boot line's
//   bound is the largest, over the APs, of the tightest answered round's
//   t2 - t0 (the BSP's window; with a failure it bounds nothing).
// gTscRateForUnits is gTicksPerSecond if both pass, else 0; the boot line
// (`tsc: rate ...`, numbers in decimal) says so. TSC_CHECK_TEST=1
// (build.sh) skips only the flag (QEMU's TCG does not offer it); the line
// then says "invariant test", whatever the flag is.
// Not covered: this is a one-time check at boot. It assumes the counters do
// not drift apart afterwards, which holds for an invariant TSC on a single
// package (SDM vol. 3 20.17.1, 20.17.4); it reads neither IA32_TSC_ADJUST
// nor writes the TSC. In test mode under TCG nothing is promised.
#ifndef KRAKEN_TSC_CHECK_TEST
#define KRAKEN_TSC_CHECK_TEST 0
#endif
// TSC_CHECK_SKEW=N (build.sh, a test switch, default 0): each AP adds N
// (signed) to the t1 it publishes, to show that the check fails.
#ifndef KRAKEN_TSC_CHECK_SKEW
#define KRAKEN_TSC_CHECK_SKEW 0
#endif

uint64_t gTscRateForUnits = 0;

constexpr int kTscRounds = 8;

// The BSP's request and the AP's answer. The BSP writes target (the asked
// AP's index + 1) and then seq (a new request number); the AP that is the
// target answers with t1 and then ack = seq. done ends the check.
struct TscProbe {
  uint32_t target;
  uint32_t seq;
  uint32_t ack;
  uint32_t done;
  uint64_t t1;
};
TscProbe gTscProbe;
static_assert(__builtin_offsetof(TscProbe, target) == 0 && __builtin_offsetof(TscProbe, seq) == 4 &&
                  __builtin_offsetof(TscProbe, ack) == 8 && __builtin_offsetof(TscProbe, t1) == 16,
              "smp_ord_x64.asm's TSCP_* offsets");
// The APs that have reached TscProbeAnswer. WakeupAPs returns once every AP
// has counted itself awake (ap_entry.asm), which is before it reaches
// CpuEntryPoint, so CheckTsc first waits for this count (with the same
// timeout as a round) rather than taking a late AP for one that does not
// answer.
uint32_t gTscApsReady;

// v in decimal (DisplayUint64 writes hex): the boot line's numbers.
static void DisplayDecimal(uint64_t v) {
  char st[21];
  char* p = &st[20];
  *p = 0;
  do {
    *--p = static_cast<char>('0' + v % 10);
    v /= 10;
  } while (v != 0);
  DisplayString(p);
}

// An AP's side, in CpuEntryPoint with interrupts off: answers the requests
// for it until the BSP is done. Each look (seq, then target, then the
// reading, t1 and ack) is TscProbeStep (smp_ord_x64.asm).
static void TscProbeAnswer(const Cpu* self) {
  const uint32_t me = self->index + 1;
  uint32_t last = 0;
  Xadd32(&gTscApsReady, 1);
  while (OrdLoad32(&gTscProbe.done) == 0) {
    last = TscProbeStep(&gTscProbe, me, last, static_cast<uint64_t>(static_cast<int64_t>(KRAKEN_TSC_CHECK_SKEW)));
    cpu_relax();
  }
}

// The BSP's side, after WakeupAPs (every AP waits in TscProbeAnswer). An AP
// that does not answer within a second fails the check.
static void CheckTsc() {
  uint32_t eax, ebx, ecx, edx;
  bool invariant = false;
  __cpuid(0x80000000, eax, ebx, ecx, edx);
  if (eax >= 0x80000007) {
    __cpuid(0x80000007, eax, ebx, ecx, edx);
    invariant = (edx >> 8) & 1;
  }
  const uint64_t timeout = gTicksPerSecond > kMinTicksPerSecond ? gTicksPerSecond : kMinTicksPerSecond;
  bool cross_ok = true;
  uint64_t bound = 0;
  uint32_t seq = 0;
  const uint32_t aps = static_cast<uint32_t>(gAwakeCpus) - 1;
  const uint64_t w0 = rdtsc();
  while (OrdLoad32(&gTscApsReady) < aps && rdtsc() - w0 <= timeout) {
    cpu_relax();
  }
  // A timeout here is not a failure by itself: the rounds below then probe
  // the late AP anyway, and an AP that does not answer within a round's
  // timeout fails the check (rate 0, no rtl8168 start), so the outcome is
  // safe and the BSP never hangs (done is set after the loop in every case).
  // A late AP that arrives during a later AP's rounds may answer a request
  // it sees as new with a stale target match and overwrite t1; that can only
  // happen after its own round has already failed, so the result is still 0.
  // The line says which case it was, since "no answer" alone does not.
  const uint32_t ready = OrdLoad32(&gTscApsReady);
  if (ready < aps) {
    DisplayString("tsc: AP-ready wait timed out: ");
    DisplayDecimal(ready);
    DisplayString(" of ");
    DisplayDecimal(aps);
    DisplayString(" APs reached the probe\n");
  }
  for (unsigned id = 1; id < gCpuCount; ++id) {  // by index; 0 is the BSP
    if (gCpus[id].lapic == nullptr || gCpus[id].is_bsp) continue;
    uint64_t tightest = ~0ULL;
    for (int r = 0; r < kTscRounds; ++r) {
      ++seq;
      uint64_t t[3];  // t0, t1, t2: TscProbeRound (smp_ord_x64.asm)
      const bool answered = TscProbeRound(&gTscProbe, id + 1, seq, timeout, t) != 0;
      const uint64_t t0 = t[0], t1 = t[1], t2 = t[2];
      if (answered && t2 - t0 < tightest) tightest = t2 - t0;
      if (!answered || t1 < t0 || t2 < t1) {
        if (cross_ok) {  // the first failure
          DisplayString("tsc: AP ");
          DisplayDecimal(id);
          DisplayString(" round ");
          DisplayDecimal(r);
          if (!answered) {
            DisplayString(": no answer\n");
          } else {
            DisplayString(": t0 ");
            DisplayDecimal(t0);
            DisplayString(" t1 ");
            DisplayDecimal(t1);
            DisplayString(" t2 ");
            DisplayDecimal(t2);
            DisplayString("\n");
          }
        }
        cross_ok = false;
        if (!answered) break;
      }
    }
    if (tightest != ~0ULL && tightest > bound) bound = tightest;
  }
  OrdStore32(&gTscProbe.done, 1);
  bool flag_ok = invariant || KRAKEN_TSC_CHECK_TEST;
  gTscRateForUnits = flag_ok && cross_ok ? gTicksPerSecond : 0;
  DisplayString("tsc: rate ");
  DisplayDecimal(gTscRateForUnits);
  DisplayString(" Hz, invariant ");
  DisplayString(KRAKEN_TSC_CHECK_TEST ? "test" : invariant ? "yes" : "no");
  DisplayString(", cross-cpu ");
  DisplayString(cross_ok ? "ok" : "FAIL");
  DisplayString(" (bound ");
  DisplayDecimal(bound);
  DisplayString(" ticks)\n");
}

// After CheckTsc: the RTL8168 package's ticks_per_second (start.h) promises
// a TSC rate that holds on every CPU, so the start block gets the checked
// rate, gTscRateForUnits, not the calibrated one BuildStartBlock copied in
// (it runs before the APs are awake). With rate 0 the unit is not started.
// The package is the start of the block's words in versions 3 and 4 alike.
// The CPUs whose CR4.TSD is set (CpuEntryPoint, then CheckCr4Tsd for the
// BSP). TSD makes rdtsc fault only above CPL 0, and units run at CPL 0
// today (runtime.asm's CS 0x08), so no unit's rdtsc can fault now. The
// check is kept, fail-safe, for a future CPL-3 mode: with any CPU's TSD
// set, no unit starts. The firmware leaves TSD clear in practice.
// Silent when every CPU has it clear.
uint32_t gCr4TsdCpus = 0;
static void CheckCr4Tsd() {
  if ((readcr4() & kCr4Tsd) != 0) Xadd32(&gCr4TsdCpus, 1);
  uint32_t n = OrdLoad32(&gCr4TsdCpus);
  if (n == 0) return;
  DisplayString("raw unit not started: CR4.TSD is set on ");
  DisplayDecimal(n);
  DisplayString(" CPU(s)\n");
  gStartBlock = nullptr;
}

static void SealTscRate() {
  if (kRawUnitStart != RawUnitStart::kRtl8168 || gStartBlock == nullptr) return;
  static_assert(offsetof(SccRtl8168Pkg, ticks_per_second) % 8 == 0);
  auto* block = const_cast<SccStartBlock*>(gStartBlock);
  block->words[offsetof(SccRtl8168Pkg, ticks_per_second) / 8] = gTscRateForUnits;
  if (gTscRateForUnits == 0) {
    DisplayString("raw unit not started: the TSC is not known to count the same time on every "
                  "CPU (tsc line above)\n");
    gStartBlock = nullptr;
  }
}

#ifdef KRAKEN_FB_SELFTEST
// The framebuffer self-test on every CPU: once the BSP sets
// gFbSelfTestCpus (the number of CPUs), each CPU takes a ticket k and draws
// the rows y % n == k through its own write-combining mapping, then counts
// itself done; the BSP waits for all of them and reports.
volatile uint32_t gFbSelfTestCpus;
uint32_t gFbSelfTestTicket;
uint32_t gFbSelfTestDone;

static void FbSelfTestOnThisCpu(bool is_bsp) {
  uint32_t n;
  while ((n = gFbSelfTestCpus) == 0) cpu_relax();
  uint32_t k = Xadd32(&gFbSelfTestTicket, 1);
  DrawSelfTestRows(k, n);  // ends with SFENCE
  Xadd32(&gFbSelfTestDone, 1);
  if (is_bsp) {
    while (OrdLoad32(&gFbSelfTestDone) != n) {
      cpu_relax();
    }
    DisplayString("fbtest drawn by ");
    DisplayUint64(n);
    DisplayString(" CPUs\n");
    EndSelfTest();
  }
}
#endif

// Refuses the paging modes the stub's page-table code does not handle.
// Map4kPage, Map2MPage, FindPatIndexUser, Leaf4kEntry and
// MapWriteCombining walk four levels from CR3: with CR4.LA57 set the root
// is a fifth level (SDM 2.5, 5.5). FlushTlb reloads CR3 when CR4.PGE is
// clear, which with CR4.PCIDE set invalidates only the current PCID's
// entries (SDM 5.10.4.1).
static void CheckPagingMode() {
  uint64_t cr4 = readcr4();
  if (cr4 & kCr4La57) PANIC("5-level paging (CR4.LA57) is not supported");
  if (cr4 & kCr4Pcide) PANIC("PCIDs (CR4.PCIDE) are not supported");
}

// Sets CR0.WP on the boot CPU, so that a read-only page stops supervisor
// writes too (SDM Vol. 3A 2.5): units run at CPL 0, and the pages the stub
// makes read-only for them (the unit's routine table, Set4kPageReadOnly)
// are read-only only with WP set. The firmware usually leaves it set, but
// nothing promised it; the other CPUs set it at start-up (ap_entry.asm).
// DisableWriteProtection clears it around page-table writes and puts the
// saved value back. Refuses to boot if it does not read back as set.
static void SetWriteProtect() {
  uint64_t cr0 = readcr0();
  if ((cr0 & kCr0Wp) == 0) {
    writecr0(cr0 | kCr0Wp);
    DisplayString("CR0.WP was clear: set\n");
  }
  if ((readcr0() & kCr0Wp) == 0) PANIC("CR0.WP does not stay set");
}

// Sets IA32_EFER.NXE on the boot CPU, so that a page's execute-disable bit
// (bit 63) is honoured rather than reserved (SDM Vol. 3A 4.5: with NXE
// clear, a set bit 63 makes every access through the entry fault). Only
// with NX (gHaveNx, CheckW16): without it NXE is reserved and writing it
// raises #GP (SDM Vol. 4, IA32_EFER), so it stays clear and no entry may
// have bit 63. The other CPUs do the same at start-up, before paging
// (ap_entry.asm, ApEferOr). With NX it must be set on every CPU before any
// entry has bit 63; refuses to boot if it does not read back as set.
static void SetNoExecuteEnable() {
  if (!gHaveNx) {
    DisplayString("EFER.NXE: no NX, left clear\n");
    return;
  }
  uint64_t efer = rdmsr(kMsrEfer);
  if ((efer & kEferNxe) == 0) {
    wrmsr(kMsrEfer, efer | kEferNxe);
    DisplayString("EFER.NXE was clear: set\n");
  }
  if ((rdmsr(kMsrEfer) & kEferNxe) == 0) PANIC("EFER.NXE does not stay set");
}

// The device lines SetupPciFunctions can make: with RAW_UNIT_LINES=1, one
// per function its start mode sets up (FnVector: the RTL8168's or the
// fnpkg function's; two for fnpkg2's pair), else none (LineSlotsSize's
// census, line_x64.h).
// The remapping entries SetupPciFunctions can take: one per function its
// start mode sets up with an MSI or MSI-X message (StartRtl8168Msi(x),
// StartFnMsi; two for fnpkg2's pair), lines or not (DmarIrtSize's census,
// dmar_x64.h).
static uint64_t DeviceIrteCensus() {
  switch (kRawUnitStart) {
    case RawUnitStart::kRtl8168:
    case RawUnitStart::kFnPkg:
      return 1;
    case RawUnitStart::kFnPkg2:
      return 2;
    default:
      return 0;
  }
}

static uint64_t DeviceLineCensus() {
  if (!KRAKEN_RAW_UNIT_LINES) return 0;
  switch (kRawUnitStart) {
    case RawUnitStart::kRtl8168:
    case RawUnitStart::kFnPkg:
      return 1;
    case RawUnitStart::kFnPkg2:
      return 2;
    default:
      return 0;
  }
}

void Handoff() {
  memset(&gCpus, 0, sizeof(gCpus));
  // Every CPU's mask word before any CPU runs a thread or takes an interrupt (x64.h, Cpu::bad_mask).
  for (Cpu& c : gCpus) c.bad_mask = kInitialBadMask;
  // gs names the boot CPU's record from here (CpuEntryPoint sets it again):
  // the frame allocator's op counts are per CPU by gs (stat_x64.h), and the
  // boot carve (BootCarvePages) takes frames before CpuEntryPoint runs.
  wrmsr(kGsBaseMSR, reinterpret_cast<uint64_t>(&gCpus[0]));
  IrqSpacesInit();  // every CPU record's vector space, before any IrqAllocate
  ApicModeInit();
  CpuCensus();  // before any device: a line is placed on one of the CPUs
  CheckPagingMode();
  SetWriteProtect();
  SetNoExecuteEnable();
  CheckMtrrs();
  // Before anything is mapped (x64_mmu.h).
  MirrorLowerHalf();
  // Before anything is mapped uncached: the LAPIC, the ECAM ranges and
  // device BARs all are.
  ProgramPat();
  MapWriteCombining(reinterpret_cast<uint64_t>(video_base), video_size); CheckRamTypes(0, true);
  // The 2 MiB frames over every conventional block (frame_alloc_x64.h):
  // after InitMMU fixed the bump's block and MirrorLowerHalf, ProgramPat and
  // MapWriteCombining made the maps final (IdentityMappedWriteBack reads
  // them), before PageAllocInit. Here, before the CPUs are counted and
  // before the heap, so that per-CPU memory and S can come from frames.
  // Nothing takes a frame or a page before CpuEntryPoint yet: PageAlloc's
  // per-CPU cache needs gs, set there.
  FrameAllocInit();
  // Before anything can take a page from it (page_alloc_x64.h).
  PageAllocInit();
  SetupBootstrap(); KRAKEN_IMGB_SEAL()
  MapRuntimeStartImage();
  IrqSpacesSplit();  // after the census and the frames, before any device's vector
  LineSlotsSize(DeviceLineCensus() + (kTimerLineUs != 0 ? 1 : 0) + LineTestLines());
  DmarIrtSize(DeviceIrteCensus() + DmarTestIrtes());
  SetupPciFunctions(); KRAKEN_LINE_CAP_SETUP()
#if KRAKEN_DEVMEM_TIMING
  // DEVMEM_TIMING=1 (build.sh): the lend routines' cost on the function
  // handed out (the RTL8168 or the virtio-net function), one screen of
  // results, then halt; no unit runs.
  DevMemTimingScreen(gHaveRtl8168      ? reinterpret_cast<uint64_t>(&gRtl8168Object)
                     : gHaveVirtioNet ? reinterpret_cast<uint64_t>(&gVirtioNetObject)
                                      : 0);
#endif
#if KRAKEN_DEVMEM_SELFTEST
  // DEVMEM_SELFTEST=1 (build.sh): the device-memory self-test, on the
  // virtio-net function; the unit then runs as usual.
  if (gHaveVirtioNet) {
    DevMemSelfTest(gVirtioNet, reinterpret_cast<uint64_t>(&gVirtioNetObject));
  } else {
    DisplayString("devmem selftest: no virtio-net function; done, failures 1\n");
  }
#endif
  BuildStartBlock();
  _wbinvd();
  ConfigureBspLapic();
  SetupCommonTables();
  SetupApLapics(); KRAKEN_BUMP_CPU_CHECK() SetupHeap(); LineSlotsHeapCheck(); KRAKEN_LINE_CPUS_SETUP() BootCarveReport();
  MirrorSelfTest(HeapSBase());
  LowerBumpSelfTest();
  FinishCommonTables();
  PollDmarFaults("before the unit runs");
  IrqPrintCpuFeatures();
  WakeupAPs(); KRAKEN_HEAP_AFTER_WAKEUP() LineUnmaskHeld();  // HEAP_SELFTEST: S's entries unchanged by AP bring-up
  CheckTsc();
  CheckCr4Tsd();
  SealTscRate();
  DisplayString("EnterRuntime() on BSP\n");
#ifdef KRAKEN_FB_SELFTEST
  BeginSelfTest();
  gFbSelfTestCpus = static_cast<uint32_t>(gAwakeCpus);
#endif
  EnterRuntime((uint64_t)&gCpus[0], &gCpus[1] - &gCpus[0]);
  halt_forever();
}

void ResetApic(Cpu* self) {
  gApic.reset_logical(self->lapic);  // DFR, LDR: xAPIC only
  ApicWrite(self->lapic, kLapicLvtTimer, kLapicDisable);
  ApicWrite(self->lapic, kLapicLvtPerfCtr, kLapicNmi);
  ApicWrite(self->lapic, kLapicLvtLint0, kLapicDisable);
  ApicWrite(self->lapic, kLapicLvtLint1, kLapicDisable);
  ApicWrite(self->lapic, kLapicTaskPriority, 0);
  // Set global enable bit.
  wrmsr(kApicBaseMsr, rdmsr(kApicBaseMsr) | (1 << 11));
  // Software enable (shared with the spurious vector register). Map spurious
  // interrupt to dummy isr.
  ApicWrite(self->lapic, kLapicSpuriousVector, kSpuriousVector | kLapicSwEnable);
  // Map timer to an interrupt, enabling one-shot mode.
  ApicWrite(self->lapic, kLapicTimerInitialCount,
            0);  // cancel (TODO: check this; on vbox we get a timer interrupt a couple
          // seconds after sti on the bsp, but on actual hardware this doesn't
          // happen; setting this register seems to stop the "extra" interrupt)
  ApicWrite(self->lapic, kLapicLvtTimer, 0x20);
  // 1e sends 1f (illegal)
  // 1f sends 20 (ok)
  // Set timer divide value.
  ApicWrite(self->lapic, kLapicTimerDivide, 3);
  // TODO: send eoi
  // TODO: set up stack switching
  // TODO: make sure the stack is aligned
}

#if KRAKEN_IRQ_SELFTEST
/* The interrupt self-test (IRQ_SELFTEST=1, build.sh), on the BSP before the
   unit runs. It sends itself interrupts (ICR: destination shorthand Self,
   fixed, edge; SDM Vol. 3A 13.6.1, p. 13-19) on a vector that nothing
   handles, one at a time, each with interrupts enabled until it is taken.
   Each must be counted, and its in-service bit (ISR, 0x100 + 0x10 * (v / 32),
   bit v % 32) clear afterwards. A missing EOI would leave the bit set and
   hold the next one off, so the count would stop. Then vector 0x51, whose
   handler must get within a page of the bottom of the 128 KiB interrupt
   stack and return. With IRQ_SELFTEST=2 last vector 0x52, whose handler
   reads the unmapped page under that stack: a trap frame for the page fault
   (vector 14, CR2 the address printed) must end the run. Before that, a
   handler registered on the first device vector (irq_x64.h) must run once
   for each of three interrupts sent to it, with its word. Lines start
   "irq selftest: ". */
static void IrqSelfTest(Cpu* self) {
  constexpr uint32_t kVector = 0x50;
  constexpr uint64_t kSends = 3;
  constexpr uint32_t kLapicInService = 0x100 >> 2;
  uint32_t failures = 0;
  uint64_t before = OrdLoad64(&gStrayInterrupts);
  for (uint64_t i = 1; i <= kSends; ++i) {
    gApic.ipi(self->lapic, 0, kVector | (1 << 14) | (1 << 18));
    IrqEnable();
    for (uint64_t spin = 0; spin < 100000000 &&
                            OrdLoad64(&gStrayInterrupts) < before + i;
         ++spin) {
      _mm_pause();
    }
    disable_interrupts();
    uint64_t got = OrdLoad64(&gStrayInterrupts) - before;
    bool in_service = (ApicRead(self->lapic, kLapicInService + 4 * (kVector / 32)) >> (kVector % 32)) & 1;
    DisplayString("irq selftest: sent ");
    DisplayUint64(i);
    DisplayString(", counted ");
    DisplayUint64(got);
    DisplayString(in_service ? ", in service: BAD\n" : ", not in service\n");
    if (got != i || in_service) ++failures;
  }
  // Sends `vector` and waits, interrupts enabled, until *counter moves.
  auto send_and_take = [self](uint32_t vector, uint64_t* counter = &gSelfTestTaken) {
    uint64_t taken = OrdLoad64(counter);
    gApic.ipi(self->lapic, 0, vector | (1 << 14) | (1 << 18));
    IrqEnable();
    for (uint64_t spin = 0;
         spin < 100000000 && OrdLoad64(counter) == taken; ++spin) {
      _mm_pause();
    }
    disable_interrupts();
  };
  send_and_take(0x51);
  uint64_t top = self->isr_stack_top;
  uint64_t bottom = top - kIsrStackPages * 4096;
  bool deep_ok = OrdLoad64(&gSelfTestTaken) == 1 &&
                 bottom <= gDeepLowestRsp && gDeepLowestRsp < bottom + kDeepMargin + 0x800;
  DisplayString("irq selftest: deep handler used ");
  DisplayUint64(top - gDeepLowestRsp);
  DisplayString(" of ");
  DisplayUint64(top - bottom);
  DisplayString(" bytes of the interrupt stack in ");
  DisplayUint64(gDeepCalls);
  DisplayString(deep_ok ? " frames and returned\n" : " frames: BAD\n");
  if (!deep_ok) ++failures;
  constexpr uint64_t kEnv = 0x5eed;
  uint32_t registered = IrqAllocate(ThisCpuIndex(), &SelfTestHandler, kEnv);
  for (uint64_t i = 1; i <= kSends; ++i) {
    constexpr uint64_t kPattern = 0x0123456789abcdefULL;
    uint64_t xmm6 = 0, xmm15 = 0;
    __asm__ volatile("movq %0, %%xmm6\n\tmovq %0, %%xmm15" ::"r"(kPattern + i) : "memory");
    send_and_take(registered, &gSelfTestHandlerRuns);
    __asm__ volatile("movq %%xmm6, %0\n\tmovq %%xmm15, %1" : "=r"(xmm6), "=r"(xmm15)::"memory");
    bool kept = xmm6 == kPattern + i && xmm15 == kPattern + i;
    uint64_t runs = OrdLoad64(&gSelfTestHandlerRuns);
    uint64_t counted = IrqEntry(ThisCpuIndex(), registered).count;
    bool args_ok = gSelfTestHandlerArgs[0] == kEnv && gSelfTestHandlerArgs[1] == registered;
    DisplayString("irq selftest: registered vector ");
    DisplayUint64(registered);
    DisplayString(": sent ");
    DisplayUint64(i);
    DisplayString(", ran ");
    DisplayUint64(runs);
    DisplayString(", counted ");
    DisplayUint64(counted);
    DisplayString(args_ok ? ", its word and vector given" : ", wrong arguments: BAD");
    DisplayString(kept ? ", xmm6 and xmm15 kept\n" : ", xmm6 or xmm15 changed: BAD\n");
    if (registered != kIrqFirstDeviceVector || runs != i || counted != i || !args_ok || !kept) {
      ++failures;
    }
  }
  DisplayString("irq selftest: done, failures ");
  DisplayUint64(failures);
  DisplayString("\n");
#if KRAKEN_IRQ_SELFTEST == 2
  send_and_take(0x52);
  DisplayString("irq selftest: the read did not fault: BAD\n");
#endif
}
#endif

// CpuEntryPoint starts with interrupts off.
// If CpuEntryPoint exits, we turn interrupts on and enter the idle loop.
extern "C" void CpuEntryPoint(Cpu* self) {
  wrmsr(kGsBaseMSR, (uint64_t)self);
  wrmsr(kKernelGsBaseMSR, (uint64_t)self);
  wrmsr(kFsBaseMSR, 0);  // FS is the TCB
  // ap_entry.asm loaded it before paging. Checked before this CPU draws on
  // the framebuffer, whose write-combining mapping selects PAT entry 5 of
  // this value; the LAPIC's uncached mapping below relies on it too.
  if (!self->is_bsp && rdmsr(kPatMsr) != kKrakenPat) {
    PANIC("an AP's IA32_PAT differs");
  }
  // Before the framebuffer self-test, which waits for the BSP: the BSP runs
  // the counter check (CheckTsc) first.
  // CR4.TSD (rdtsc at CPL 0 only): counted before the AP answers the
  // counter check, which the BSP waits for, so CheckCr4Tsd sees every AP's.
  if (!self->is_bsp && (readcr4() & kCr4Tsd) != 0) Xadd32(&gCr4TsdCpus, 1);
  if (!self->is_bsp) TscProbeAnswer(self);
#ifdef KRAKEN_FB_SELFTEST
  // First, before this CPU draws anything else.
  FbSelfTestOnThisCpu(self->is_bsp);
#endif
  
  if (!self->is_bsp) {
    //bfi::DisplayString(">>>>>>>>>>>>>>>> ap entry point ");
    //DV(self);
    // On the off chance that the local apic is at a different physical address,
    // map it somewhere.
    uint64_t lapic_base_phy = rdmsr(kApicBaseMsr);
    if (((lapic_base_phy & kApicExtd) != 0) != gX2apic) PANIC("apic: an AP's x2APIC mode is not the BSP's");
    if (!gX2apic) {
      wrmsr(kApicBaseMsr,
                 (lapic_base_phy & ~0xFFFFULL) | kApicBaseMsrEnable);
    }
    // This is safe as long as no_alloc is true.
    self->lapic = (uint32_t* volatile)Map4kPage(
        (uint64_t)self->lapic, lapic_base_phy, PageType::kUncacheable,
        /*remap_ok=*/true, /*no_alloc=*/true);
    ResetApic(self); KRAKEN_DOM_AP_HOOK(); KRAKEN_UNIT_PERMS_AP(); KRAKEN_IMGB_AP() KRAKEN_PASS_SWEEP_RACE_AP();  // the timer stays unarmed (tickless)
#if KRAKEN_PAGE_SELFTEST
    PageSelfTestAp();  // the page self-test's multi-CPU step
#endif
#if defined(KRAKEN_FRAME_SELFTEST) && KRAKEN_FRAME_SELFTEST
    FrameSelfTestAp();  // the frame self-test's multi-CPU steps
#endif
#if defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST >= 3
    KRAKEN_END_HOLD_TEST_AP()  // END_HOLD_TEST=3/4: CPU 1 holds the IOMMU's lock across the unit's end
#endif
    KRAKEN_LINE_STOP_TEST_AP() KRAKEN_MARKQ_SELFTEST_AP(); CheckRamTypes(self->index, false); KRAKEN_SMP_AP_JOIN(self) } else {
    //SV(&self);
    //bfi::DisplayString(">>>>>>>> bsp entry point <<<<<<<<<");
    DisplayString("BSP entry point\n");
    ResetApic(self);
    TimerSetup(self->lapic);                 // unarmed (tickless)
    if (kTickHook) ArmTick(self->lapic);     // the tick builds' tick
  }
  DebugSetActiveStatus();
  if (self->is_bsp) {
    // The pool commits its ranges with unit pages when they are taken
    // (stack_x64.h): after PageAllocInit, before AllocThread takes the
    // unit's first stack.
    StackPoolInit(); KRAKEN_DOMAINS_INIT_HOOK(); KRAKEN_UNIT_PERMS_TEST(); KRAKEN_IMGB_TEST(gHaveVirtioNet, gVirtioNet)
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
    // DOMAINS K6a: the devices were added before the root existed.
    DevMemStartOwners(); KRAKEN_KMSI_SELFTEST_RUN()
#if KRAKEN_DEVMEM_SELFTEST
    if (gHaveVirtioNet) KRAKEN_LEAF_RACE_OR_K6(DevMemK6SelfTest(gVirtioNet, reinterpret_cast<uint64_t>(&gVirtioNetObject)));
#endif
#endif
#if KRAKEN_DB_SELFTEST
    // DB_SELFTEST=1 (build.sh): the debug-trap timing, one screen, then
    // halt; the unit's thread does not run. Before the start checks, so
    // that it runs whether or not the unit could start (a refused TSC
    // check included; its header line gives the check's verdict).
    DbSelfTest(self->lapic);
#endif
    if (gRawUnitEntry == nullptr || gStartBlock == nullptr) {
      // The loader or BuildStartBlock said why; go idle without running it.
      DisplayString("RawUnit not run\n");
      return;
    }
#if KRAKEN_LINE_SELFTEST
    // LINE_SELFTEST (build.sh): the line self-test's thread instead of
    // the raw unit's (which is loaded all the same).
    LineSelfTestSetup(self->index);
    auto* tcb = AllocThread(reinterpret_cast<const void*>(&LineSelfTestMain), gStartBlock);
#elif defined(KRAKEN_LINE_ENV_SELFTEST) && KRAKEN_LINE_ENV_SELFTEST
    // LINE_ENV_SELFTEST=1 (build.sh): the line env self-test's thread instead of the raw unit's.
    LineEnvSelfTestSetup(self->index);
    auto* tcb = AllocThread(reinterpret_cast<const void*>(&LineEnvSelfTestMain), gStartBlock);
#elif KRAKEN_THREAD_SELFTEST == 2
    // THREAD_SELFTEST=2 (build.sh): the thread self-test's main thread.
    auto* tcb = AllocThread(reinterpret_cast<const void*>(&ThreadSelfTestMain), gStartBlock);
#elif KRAKEN_THREAD_SELFTEST == 3
    // THREAD_SELFTEST=3 (build.sh): main and a compute thread, woken by the tick.
    auto* tcb = AllocThread(reinterpret_cast<const void*>(&ThreadSelfTest3Main), gStartBlock);
#elif KRAKEN_THREAD_SELFTEST == 4
    // THREAD_SELFTEST=4 (build.sh): the stacks' self-test (margin, grow, 1000 cycles).
    auto* tcb = AllocThread(reinterpret_cast<const void*>(&ThreadSelfTest4Main), gStartBlock);
#elif KRAKEN_THREAD_SELFTEST == 5
    // THREAD_SELFTEST=5 (build.sh): preemption's self-test.
    auto* tcb = AllocThread(reinterpret_cast<const void*>(&ThreadSelfTest5Main), gStartBlock);
#elif KRAKEN_THREAD_SELFTEST == 6 || KRAKEN_THREAD_SELFTEST == 7
    // THREAD_SELFTEST=6 (build.sh): the EEVDF run queue's self-test; 7: spawn placement's.
    auto* tcb = AllocThread(reinterpret_cast<const void*>(&KRAKEN_THREAD_TEST67_MAIN), gStartBlock);
#elif KRAKEN_TIMER_SELFTEST
    // TIMER_SELFTEST=1 (build.sh): the deadline queue's self-test.
    auto* tcb = AllocThread(reinterpret_cast<const void*>(&TimerSelfTestMain), gStartBlock);
#else
    auto* tcb = AllocThread(KRAKEN_LOS_MAIN_ENTRY(KRAKEN_RSEQ_MAIN_ENTRY(KRAKEN_TLB_MAIN_ENTRY(KRAKEN_ALARM_MAIN_ENTRY(KRAKEN_PARK_RACE_ENTRY(KRAKEN_COLOUR_MAIN_ENTRY(KRAKEN_DOM_MAIN_ENTRY(gRawUnitEntry))))))), gStartBlock);
#endif
    // The device table and its lend modes are fixed before the unit's
    // first instruction (devmem_x64.h).
    DevMemSeal(); D2ForgeRun(); KRAKEN_ALLOC_SELFTEST_RUN(); GFXFLIP_RUN(); ZeroersStartHere(); KRAKEN_MARK_WORKERS_START() KRAKEN_PHASE_START()  // phase_x64.h: PHASE_SELFTEST's flipper
#if KRAKEN_PARK_TEST_TICKS
    gParkTestThread = tcb; KRAKEN_DT_LINE_SETUP(self->index, tcb)
#endif
#if KRAKEN_IR_SELFTEST == 1 || KRAKEN_IR_SELFTEST == 3
    IrRemapSelfTestRun();
#elif KRAKEN_IR_SELFTEST == 2
    IrForgeRun();
#endif
#if KRAKEN_THREAD_SELFTEST == 1
    ThreadSlotSelfTest(tcb);
#endif
#if KRAKEN_THREAD_COMPUTE
    StartComputeThread();  // THREAD_COMPUTE=1 (build.sh): runnable beside the unit
#endif
#if KRAKEN_UNPARK_SELFTEST
    UnparkSelfTest(tcb);
#endif
#if KRAKEN_PAGE_SELFTEST
    PageSelfTest(static_cast<uint32_t>(gAwakeCpus) - 1);
#endif
#if defined(KRAKEN_FRAME_SELFTEST) && KRAKEN_FRAME_SELFTEST
    FrameSelfTest(static_cast<uint32_t>(gAwakeCpus) - 1);
#endif
#if KRAKEN_IRQ_SELFTEST
    // After the thread's line, so that IRQ_SELFTEST=2's trap ends the run
    // as a unit's would.
    IrqSelfTest(self);
#endif
#if KRAKEN_GC_VERIFY
    void SccGcBpInstall();  // gcmark_x64.h (C linkage, as here): GC_VERIFY_BP
    SccGcBpInstall();
#endif
    KRAKEN_MARKQ_SELFTEST_RUN(static_cast<uint32_t>(gAwakeCpus) - 1); KRAKEN_SMP_BARRIER() EnterThread(tcb);
  }
}

#if KRAKEN_GC_VERIFY
// For the collector's check of roots that point at runtime blocks
// (gcmark_x64.cc).
const SccStartBlock* SccGcStartBlock() { return gStartBlock; }
#endif

/* ----------------------------------------------------------------------
 * Two functions (RAW_UNIT_START=fnpkg2): two functions, each handed out
 * as a window package in its own DMA domain, with its own interrupt entry
 * (its own SID), vector and line, in a version 6 start block (start.h,
 * PROVISIONAL). The first function goes through the fnpkg path's own steps
 * and stays in the single-function globals (gFnPkgFn, gFnLine, ...),
 * which QuiesceHandedOutInterrupts and the rest read; the second's state is
 * kept in gD2[1]. Without KRAKEN_D2 nothing below is compiled but empty
 * stubs that the hooks above never reach.
 * -------------------------------------------------------------------- */
#if KRAKEN_D2 && KRAKEN_RAW_UNIT_START == 4
#if !defined(KRAKEN_DEVMEM_SPLIT_A)
#error "build with runtime/efi/build.sh: it says where the pool splits (DEVMEM_SPLIT_A)"
#endif
namespace {
struct D2Handed {
  FnPkgFn fn;
  SccFnPkg pkg;
  MsixTable msix;
  DmarMsiMessage message;
  uint32_t vector;
  LineSlot* line;
  DmarDomain* domain;
};
D2Handed gD2[2];
bool gD2Have = false;
// The two device objects, adjacent, so that the start block's devobj range
// spans both (start.h, version 6).
DeviceObject gD2Objects[2];

PciFunctionId D2Id(const FnPkgFn& f) { return {f.segment, f.bus, f.dev, f.fn}; }

// The second function's counterpart of HandOutFunction: a domain of its own
// (DmarAddDomain), tables over the whole pool (structure only, no leaf
// entry), then bus mastering.
bool D2HandOutSecond(const PciFunctionId& id, DmarDomain** domain) {
#if !(defined(KRAKEN_PCI_NEG_NO_REFUSE) && KRAKEN_PCI_NEG_NO_REFUSE)
  if (PciBusMasteringStuck(id)) {  // as HandOutFunction
    *domain = nullptr;
    DisplayString("fnpkg2: refused: its bus mastering cannot be turned off (the PCI walk found it stuck on)\n");
    return false;
  }
#endif
  *domain = DmarAddDomain(id);
  if (*domain == nullptr) return false;
  uint64_t pool_lo, pool_hi;
  DevMemPoolRange(&pool_lo, &pool_hi);
  if (pool_lo == pool_hi || !DmarPrepareRange(*domain, pool_lo, pool_hi)) {
    DisplayString("fnpkg2: no device memory can be mapped for the second function\n");
    *domain = nullptr;
  }
  StartBusMastering(id.segment, id.bus, id.dev, id.fn);
  PollDmarFaults("bus mastering on (second function)");
  return true;
}

// Whether [lo, hi) and [lo2, hi2) share a page.
bool D2PagesOverlap(uint64_t lo, uint64_t hi, uint64_t lo2, uint64_t hi2) {
  constexpr uint64_t kPage = 4096;
  lo &= ~(kPage - 1);
  lo2 &= ~(kPage - 1);
  hi = (hi + kPage - 1) & ~(kPage - 1);
  hi2 = (hi2 + kPage - 1) & ~(kPage - 1);
  return lo < hi2 && lo2 < hi;
}

// RTL_IRQ=msix: function `i`'s MSI-X table must lie outside EVERY window of
// the start, the other function's BAR pieces and configuration page
// included, and outside the pool (its own pieces leave it out already).
bool D2MsixOutsideWindows(int i) {
  const D2Handed& me = gD2[i];
  const D2Handed& other = gD2[1 - i];
  const MsixTable& t = me.msix;
  uint64_t tlo = t.bar + t.offset, thi = tlo + uint64_t{t.entries} * 16;
  uint64_t pool_lo, pool_hi;
  DevMemPoolRange(&pool_lo, &pool_hi);
  bool bad = pool_lo != pool_hi && D2PagesOverlap(tlo, thi, pool_lo, pool_hi);
  bad = bad || D2PagesOverlap(tlo, thi, other.fn.cfg, other.fn.cfg + 4096);
  for (uint64_t b = 0; b < kSccPciBars && !bad; ++b) {
    for (uint64_t j = 0; j < kSccPiecesPerBar && !bad; ++j) {
      const SccBarPiece& q = other.pkg.bar[b][j];
      if (q.w.len == 0) continue;
      uint64_t lo = other.fn.bars[b].bar + q.bar_off;
      bad = D2PagesOverlap(tlo, thi, lo, lo + q.w.len);
    }
  }
  DisplayString("fnpkg2: function ");
  DisplayUint64(static_cast<uint64_t>(i));
  DisplayString(bad ? ": MSI-X table in a window of the start: refused\n"
                    : ": MSI-X table outside every window of the start\n");
  return !bad;
}

// Records the single-function globals as function i's state.
void D2Save(int i, DmarDomain* domain) {
  gD2[i] = {gFnPkgFn, gFnPkg, gFnMsix, gFnMessage, gFnVector, gFnLine, domain};
  gD2Objects[i] = gFnPkgObject;
  gD2[i].pkg.dev = reinterpret_cast<uint64_t>(&gD2Objects[i]);
}
}  // namespace

static void D2SetupFunctions() {
  DmarDomain* domain = nullptr;
  // The first function: the fnpkg path's steps.
  gHaveFnPkg = FindFnPkgFunction(RtlFunctionSelector(), &gFnPkgFn);
  PciFunctionId id = D2Id(gFnPkgFn);
  if (KRAKEN_RTL_MSIX && gHaveFnPkg) gHaveFnPkg = FindMsixTable(id, "fnpkg", &gFnMsix);
  gHaveFnPkg = HandOutFunction(gHaveFnPkg, id, "fnpkg", &domain);
  if (!gHaveFnPkg) return;
  gHaveFnPkg = KRAKEN_RTL_MSIX ? StartRtl8168Msix(id) : StartRtl8168Msi(id);
  if (!gHaveFnPkg) return;
  BuildFnPkg();
  D2Save(0, domain);
  // The second: the same steps in the same globals, in its own domain.
  gFnLine = nullptr;
  gFnMessage = {};
  gFnVector = 0;
  bool ok = FindFnPkgFunction2(gD2[0].fn, &gFnPkgFn);
  PciFunctionId id2 = D2Id(gFnPkgFn);
  if (KRAKEN_RTL_MSIX && ok) ok = FindMsixTable(id2, "fnpkg", &gFnMsix);
  DmarDomain* domain2 = nullptr;
  ok = ok && D2HandOutSecond(id2, &domain2);
  // FindFnPkgFunction2's PCI walk turned bus mastering off on every function, the first
  // included: without this, A's MSI writes and DMA are silently dropped (found by D2_FORGE).
  StartBusMastering(id.segment, id.bus, id.dev, id.fn);
  ok = ok && (KRAKEN_RTL_MSIX ? StartRtl8168Msix(id2) : StartRtl8168Msi(id2));
  if (ok) {
    BuildFnPkg();
    D2Save(1, domain2);
  }
  // The first function's state back in the globals (QuiesceHandedOutInterrupts).
  gFnPkgFn = gD2[0].fn;
  gFnPkg = gD2[0].pkg;
  gFnMsix = gD2[0].msix;
  gFnMessage = gD2[0].message;
  gFnVector = gD2[0].vector;
  gFnLine = gD2[0].line;
  gFnPkgObject = gD2Objects[0];
  if (!ok) {
    DisplayString("fnpkg2: the second function was not handed out\n");
    return;
  }
  if (KRAKEN_RTL_MSIX && (!D2MsixOutsideWindows(0) || !D2MsixOutsideWindows(1))) return;
  for (int i = 0; i < 2; ++i) {
    DisplayString("fnpkg2: function ");
    DisplayUint64(static_cast<uint64_t>(i));
    DisplayString(" ");
    DisplayHex(gD2[i].fn.bus, 2);
    DisplayString(":");
    DisplayHex(gD2[i].fn.dev, 2);
    DisplayString(".");
    DisplayHex(gD2[i].fn.fn, 1);
    DisplayString(": domain ");
    DmarDisplayDomain(gD2[i].domain);
    DisplayString(", vector ");
    DisplayUint64(gD2[i].vector);
    DisplayString(", package word 0 dev ");
    DisplayUint64(gD2[i].pkg.dev);
    DisplayString("\n");
  }
  DevMemSplitPool(reinterpret_cast<uint64_t>(&gD2Objects[1]), KRAKEN_DEVMEM_SPLIT_A);
  DevMemAddDevice(reinterpret_cast<uint64_t>(&gD2Objects[0]), gD2[0].domain, kLendMode);
  DevMemAddDevice(reinterpret_cast<uint64_t>(&gD2Objects[1]), gD2[1].domain, kLendMode);
  gD2Have = true;
  AssertGrantedBusMastering("fnpkg2: both functions handed out");
}

// The second function's line stopped at the unit's end, as
// QuiesceHandedOutInterrupts does for the first (which it then does). Its
// messages are masked with the first's (MaskHandedOutMessages: both are
// bus masters), and its interrupts go off with the first's
// (StopHandedOutInterrupts covers every function handed out).
static void D2QuiesceSecond() {
  if (!gD2Have) return;
  if (gD2[1].line != nullptr) LineUnbind(gD2[1].line);  // bind lock, then {0, 0} in one 16-byte store
}

// The v6 check: reads the version 6 block back field by field and compares it
// with what it was built from. Says "fnpkg2: start block v6 parse: ok" or
// what differs.
static bool D2ParseStartBlock(const SccStartBlock* b, uint64_t lines) {
  bool ok = b->magic == kSccStartMagic && b->version == kSccStartVersionFnPkg2Lines &&
            b->n_words == 2 * kSccFnPkgWords + 1 + 2 * lines;
  const char* why = ok ? nullptr : "header";
  for (int i = 0; ok && i < 2; ++i) {
    const uint64_t* w = b->words + i * kSccFnPkgWords;
    const SccFnPkg& p = gD2[i].pkg;
    if (w[0] != reinterpret_cast<uint64_t>(&gD2Objects[i])) why = "dev word";
    const uint64_t* pw = reinterpret_cast<const uint64_t*>(&p);
    for (uint64_t k = 0; k < kSccFnPkgWords; ++k) {
      if (w[k] != pw[k]) why = "package words";
    }
    ok = why == nullptr;
  }
  if (ok && b->words[0] == b->words[kSccFnPkgWords]) why = "the two dev words are equal";
  ok = ok && why == nullptr;
  if (ok && (b->devobj_lo != reinterpret_cast<uint64_t>(&gD2Objects[0]) ||
             b->devobj_hi != reinterpret_cast<uint64_t>(&gD2Objects[2]))) {
    why = "devobj range";
    ok = false;
  }
  // The two packages' windows are disjoint (bases and lengths as mapped).
  for (uint64_t x = 0; ok && x < kSccPciBars * kSccPiecesPerBar; ++x) {
    const SccBarPiece& p = gD2[0].pkg.bar[x / kSccPiecesPerBar][x % kSccPiecesPerBar];
    if (p.w.len == 0) continue;
    for (uint64_t y = 0; ok && y < kSccPciBars * kSccPiecesPerBar; ++y) {
      const SccBarPiece& q = gD2[1].pkg.bar[y / kSccPiecesPerBar][y % kSccPiecesPerBar];
      if (q.w.len == 0) continue;
      if (p.w.base < q.w.base + q.w.len && q.w.base < p.w.base + p.w.len) {
        why = "windows overlap";
        ok = false;
      }
    }
  }
  const uint64_t* tail = b->words + 2 * kSccFnPkgWords;
  if (ok && tail[0] != lines) {
    why = "line count";
    ok = false;
  }
  if (ok && KRAKEN_RAW_UNIT_LINES &&
      (tail[1] != reinterpret_cast<uint64_t>(gD2[0].line) ||
       tail[3] != reinterpret_cast<uint64_t>(gD2[1].line) || tail[1] == tail[3])) {
    why = "line slots";
    ok = false;
  }
  DisplayString("fnpkg2: start block v6 parse: ");
  DisplayString(ok ? "ok" : "MISMATCH: ");
  if (!ok) DisplayString(why);
  DisplayString(" (PROVISIONAL layout)\n");
  return ok;
}

static void D2BuildStartBlock(SccStartBlock* block) {
  if (!gD2Have) {
    DisplayString("raw unit not started: it takes two window packages, and they were not both accepted\n");
    return;
  }
  if (KRAKEN_RAW_UNIT_LINES && (gD2[0].line == nullptr || gD2[1].line == nullptr)) {
    DisplayString("raw unit not started: it takes both functions' lines, and they were not made\n");
    return;
  }
  memcpy(block->words, &gD2[0].pkg, sizeof(SccFnPkg));
  memcpy(block->words + kSccFnPkgWords, &gD2[1].pkg, sizeof(SccFnPkg));
  // Lines: the first function's, the second's, then the timer line.
  uint64_t* tail = block->words + 2 * kSccFnPkgWords;
  LineSlot* lines[3];
  uint64_t n = 0;
  if (KRAKEN_RAW_UNIT_LINES) {
    lines[n++] = gD2[0].line;
    lines[n++] = gD2[1].line;
  }
  if (kTimerLineUs != 0) {
    LineSlot* timer = TimerLine(0);  // the BSP, index 0
    if (timer == nullptr) {
      DisplayString("raw unit not started: it takes the timer line, and none was made\n");
      return;
    }
    lines[n++] = timer;
  }
  tail[0] = n;
  DisplayString("start block: lines ");
  DisplayUint64(n);
  for (uint64_t i = 0; i < n; ++i) {
    tail[1 + 2 * i] = reinterpret_cast<uint64_t>(lines[i]);
    tail[2 + 2 * i] = lines[i]->line;
    DisplayString(i == 0 ? ": slot " : "; slot ");
    DisplayUint64(tail[1 + 2 * i]);
    DisplayString(", line ");
    DisplayUint64(tail[2 + 2 * i]);
  }
  DisplayString("\n");
  block->version = kSccStartVersionFnPkg2Lines;
  block->n_words = 2 * kSccFnPkgWords + 1 + 2 * n;
  block->devobj_lo = reinterpret_cast<uint64_t>(&gD2Objects[0]);
  block->devobj_hi = reinterpret_cast<uint64_t>(&gD2Objects[2]);
  DisplayString("start block at ");
  DisplayUint64(reinterpret_cast<uint64_t>(block));
  DisplayString(": version ");
  DisplayUint64(block->version);
  DisplayString(", ");
  DisplayUint64(block->n_words);
  DisplayString(" words\n");
  if (!D2ParseStartBlock(block, n)) return;
  gStartBlock = block;
}

#if KRAKEN_D2_FORGE
// The Realtek registers the forge below writes and reads. Its constants
// (kRtlRegisterBar, RtlIntrMask, kRtlRegIntrMask) are in its namespace.
// - The registers' BAR is BAR 2 on both chips: BAR 0 is port I/O, BAR 4
//   the MSI-X table.
// - RTL8168: IntrMask at 0x3c, 16 bits; IntrStatus follows at 0x3e
//   (kD2ForgeStatus).
// - RTL8125 (RTL_CHIP=8125): IntrMask_8125 at 0x38, 32 bits, with
//   IntrStatus_8125 after it at 0x3c (kD2ForgeStatus). The RTL8168's
//   mask offset 0x3c and the package's intr word (kRtl8168RegIntr, 0x90,
//   TxPoll_8125 there) must not be written for the mask on this chip.
// Source: Linux drivers/net/ethernet/realtek/r8169_main.c,
// rtl_irq_disable.
// Only the forge self-test image compiles this: build.sh refuses D2_FORGE=1
// without RAW_UNIT_START=fnpkg2 and RTL_IRQ=msix, and no production
// image sets it.

// D2_FORGE=1 (build.sh; fnpkg2 only): the cross-domain
// interrupt forge. Function 0 (A, domain 1) is the forger; function 1 (B, domain 2) the victim.
// A's MSI-X entry 0 is rewritten with B's remappable message (B's IRTE handle) and A is made to
// signal: the remapping unit must block it with fault 26h (source id), source A, index B's handle,
// and B's vector must not rise. Controls: A and B each through their own entry (delivered, no
// fault), before and after. The trigger is the RTL8168's interrupt rule: a message when
// IntrStatus & IntrMask goes from 0 to non-0; with a status bit held (LinkChg, set at link-up),
// unmasking it sends one (rtldev --irq-unmask-edge on). Nothing here reaches other builds.
namespace {
// The forge's trigger is the chip's own (a self-test, like ir_forge_x64.cc;
// no production image compiles it): the Realtek registers' BAR (BAR 2 on
// both chips: BAR 0 is port I/O, BAR 4 the MSI-X table) and the IntrMask
// register's offset and width. RTL8168: IntrMask 0x3c, 16 bits. RTL8125
// (RTL_CHIP=8125): IntrMask_8125 0x38, 32 bits (Linux drivers/net/ethernet/
// realtek/r8169_main.c, rtl_irq_disable).
constexpr uint64_t kRtlRegisterBar = 2;
#if defined(KRAKEN_RTL_CHIP) && KRAKEN_RTL_CHIP == 0x8125
using RtlIntrMask = uint32_t;
constexpr uint64_t kRtlRegIntrMask = 0x38;
#else
using RtlIntrMask = uint16_t;
constexpr uint64_t kRtlRegIntrMask = 0x3c;
#endif
constexpr uint64_t kD2ForgeStatus = kRtlRegIntrMask + sizeof(RtlIntrMask);  // 8168: 3Eh
uint64_t gD2ForgeFailures = 0;
uint64_t D2Count(uint32_t v) { return OrdLoad64(&IrqEntry(0, v).count); }  // its vectors are the BSP's
// Function i's RTL register at offset r (IntrMask, or the status above it):
// its address, each access one MmioReadAt / MmioWriteAt (ord_x64.h) of
// RtlIntrMask's width.
uint64_t D2Reg(int i, uint64_t r) { return gD2[i].fn.bars[kRtlRegisterBar].bar + r; }
uint64_t D2Status(int i) { return MmioReadAt<RtlIntrMask>(D2Reg(i, kD2ForgeStatus)); }
// Makes function i signal once (mask 0, then the held status bits unmasked), interrupts on for 10 ms.
void D2Signal(int i) {
  RtlIntrMask held = static_cast<RtlIntrMask>(D2Status(i));
  MmioWriteAt<RtlIntrMask>(D2Reg(i, kRtlRegIntrMask), 0);
  MmioWriteAt<RtlIntrMask>(D2Reg(i, kRtlRegIntrMask), held);
  (void)MmioReadAt<RtlIntrMask>(D2Reg(i, kRtlRegIntrMask));
  IrqEnable();
  WaitMsec(10);
  disable_interrupts();
  MmioWriteAt<RtlIntrMask>(D2Reg(i, kRtlRegIntrMask), 0);
  (void)MmioReadAt<RtlIntrMask>(D2Reg(i, kRtlRegIntrMask));
}
uint64_t D2Sid(int i) {
  return uint64_t{gD2[i].fn.bus} << 8 | uint64_t{gD2[i].fn.dev} << 3 | gD2[i].fn.fn;
}
void D2ForgeLine(bool ok, const char* what, uint64_t faults) {
  DisplayString("d2 forge: ");
  DisplayString(what);
  DisplayString(" (faults ");
  DisplayUint64(faults);
  DisplayString(ok ? "): ok\n" : "): BAD\n");
  if (!ok) gD2ForgeFailures = gD2ForgeFailures + 1;
}
// Function i through its own entry: its vector +1, the other's unchanged, no fault.
void D2Control(int i, const char* what) {
  uint64_t mine = D2Count(gD2[i].vector), other = D2Count(gD2[1 - i].vector);
  D2Signal(i);
  uint64_t n = PollDmarFaults("d2 forge control");
  D2ForgeLine(n == 0 && D2Count(gD2[i].vector) == mine + 1 && D2Count(gD2[1 - i].vector) == other,
              what, n);
}
}  // namespace

static void D2ForgeRun() {
  DisplayString("d2 forge: start\n");
  if (!gD2Have || !KRAKEN_RTL_MSIX || !gD2[0].message.remapped || !gD2[1].message.remapped) {
    D2ForgeLine(false, "not set up: two functions with remapped MSI-X (RTL_IRQ=msix) needed", 0);
  } else {
    for (int w = 0; w < 50 && (D2Status(0) == 0 || D2Status(1) == 0); ++w) WaitMsec(10);
    DisplayString("d2 forge: forger A ");
    DisplayHex(gD2[0].fn.bus, 2);
    DisplayString(":00 domain ");
    DmarDisplayDomain(gD2[0].domain);
    DisplayString(" handle ");
    DisplayUint64(gD2[0].message.handle);
    DisplayString(" vector ");
    DisplayUint64(gD2[0].vector);
    DisplayString("; victim B ");
    DisplayHex(gD2[1].fn.bus, 2);
    DisplayString(":00 domain ");
    DmarDisplayDomain(gD2[1].domain);
    DisplayString(" handle ");
    DisplayUint64(gD2[1].message.handle);
    DisplayString(" vector ");
    DisplayUint64(gD2[1].vector);
    DisplayString("; held status A ");
    DisplayHex(D2Status(0), 4);
    DisplayString(" B ");
    DisplayHex(D2Status(1), 4);
    DisplayString("\n");
    D2Control(0, "control: A through its own entry: delivered, no fault");
    D2Control(1, "control: B through its own entry: delivered, no fault");
    PciFunctionId a = D2Id(gD2[0].fn);
    uint64_t va = D2Count(gD2[0].vector), vb = D2Count(gD2[1].vector);
    EnableMsix(a, gD2[0].msix, gD2[1].message.address, gD2[1].message.data);
    D2Signal(0);
    uint64_t n = PollDmarFaults("d2 forge: A with B's handle");
    const DmarReport& r = DmarResults();
    uint64_t hi = n != 0 ? r.last[0][0] : 0, lo = n != 0 ? r.last[0][1] : 0;
    DisplayString("d2 forge: fault reason ");
    DisplayUint64((hi >> 32) & 0xFF);
    DisplayString(" source ");
    DisplayHex(hi & 0xFFFF, 4);
    DisplayString(" index ");
    DisplayUint64(lo >> 48);
    DisplayString("\n");
    D2ForgeLine(n == 1 && ((hi >> 32) & 0xFF) == 0x26 && (hi & 0xFFFF) == D2Sid(0) &&
                    (lo >> 48) == gD2[1].message.handle && D2Count(gD2[1].vector) == vb &&
                    D2Count(gD2[0].vector) == va,
                "A (domain 1) with B's handle (domain 2): blocked, fault 26h, B's vector not raised",
                n);
    EnableMsix(a, gD2[0].msix, gD2[0].message.address, gD2[0].message.data);
    D2Control(0, "control again: A through its own entry: delivered, no fault");
    D2Control(1, "control again: B unaffected: delivered, no fault");
  }
  DisplayString("d2 forge: done, failures ");
  DisplayUint64(gD2ForgeFailures);
  DisplayString("\n");
}
#else
static void D2ForgeRun() {}
#endif  // KRAKEN_D2_FORGE
#else
static void D2SetupFunctions() {}
static void D2QuiesceSecond() {}
static void D2BuildStartBlock(SccStartBlock*) {}
static void D2ForgeRun() {}
#endif  // KRAKEN_D2

// smp_x64.cc: an AP's timer, unarmed, in the BSP's mode (TimerSetup;
// the divide ResetApic set is the same everywhere), for its slices and its deadline queue.
void SmpApTimer(volatile uint32_t* lapic) {
  if (gTickTscDeadline) {
    gApic.lvt_tsc_deadline(lapic, kTimerVector | kLvtTimerTscDeadline);  // before the MSR write (13.5.4.1)
  } else {
    ApicWrite(lapic, kLapicTimerInitialCount, 0);
    ApicWrite(lapic, kLapicLvtTimer, kTimerVector);
  }
}

#if defined(KRAKEN_FNPKG_FUNCTION) && KRAKEN_FNPKG_FUNCTION
// K-MSI (pci_x64.h, FNPKG_FUNCTION): StartRtl8168Msi without the device's
// name: the function's line ("fn MSI"; a line with RAW_UNIT_LINES=1), its
// remapping entry or compatibility-format message (DmarRemapInterrupt), its
// MSI pointed at its line's owner (EnableMsi), and what the capability reads
// afterwards. With LINE_STORM_LIMIT the line's deliveries are counted
// (LineStormAttach); with IR_SELFTEST=2 the forger aims at this function.
// False if the function was refused (RefuseFunction).
bool StartFnMsi(const PciFunctionId& id) {
  uint32_t vector = FnVector("fn MSI", kLineAnyCpu, id);
  const uint32_t apic_id = FnApicId();
  if (vector == 0) PANIC("fn: no device vector left for its MSI");
  DmarMsiMessage m = DmarRemapInterrupt(id, vector, apic_id); KRAKEN_LINE_ROUTE(gFnLine, id, m)
  if (m.refused) {
    RefuseFunction("fn", id);
    return false;
  }
  gFnMessage = m;
  gFnVector = vector;
  MsiState s = EnableMsi(id, m.address, static_cast<uint16_t>(m.data));
  if (s.cap == 0) PANIC("fn: its MSI capability is gone");  // checked by FindFnPkgFunctionAt
  DisplayString("fn: MSI capability at ");
  DisplayUint64(s.cap);
  DisplayString(": control ");
  DisplayHex(s.control, 4);
  DisplayString((s.control & kPCIMSIEnable) ? " (on" : " (OFF");
  DisplayString((s.control & kPCIMSI64BitCapable) ? ", 64-bit" : ", 32-bit");
  DisplayString((s.control & kPCIMSIPerVectorMasking) ? ", maskable)" : ", not maskable)");
  DisplayString(", address ");
  DisplayHex(s.address, 16);
  DisplayString(", data ");
  DisplayHex(s.data, 4);
  DisplayMessageKind(m, vector, apic_id);
  DisplayString(", command ");
  DisplayHex(s.command, 4);
  DisplayString((s.command & kPCICommandInterruptDisable) ? " (INTx off)" : " (INTx ON)");
  DisplayString(s.msix_was_on ? ", MSI-X was on: turned off\n" : ", MSI-X off\n");
#if defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT
  LineStormAttach(gFnLine, id, s.cap);
#endif
#if KRAKEN_IR_SELFTEST == 2
  IrForgeSetup(id, gFnMessage, gFnVector);
#endif
  return true;
}
#endif

#if defined(KRAKEN_KMSI_SELFTEST) && KRAKEN_KMSI_SELFTEST
// KMSI_SELFTEST (kmsi_selftest_x64.cc): the window package's function, its
// device object and its line, once SetupPciFunctions has handed it out.
bool KmsiFunction(PciFunctionId* f, uint64_t* dev, LineSlot** line, DmarMsiMessage* m) {
  if (!gHaveFnPkg) return false;
  *f = {gFnPkgFn.segment, gFnPkgFn.bus, gFnPkgFn.dev, gFnPkgFn.fn};
  *dev = reinterpret_cast<uint64_t>(&gFnPkgObject);
  *line = gFnLine;
  *m = gFnMessage;
  return gFnLine != nullptr;
}
#endif

#if defined(KRAKEN_LINE_STOP_TEST) && KRAKEN_LINE_STOP_TEST
// LINE_STOP_TEST (line_x64.h).
#include "ord_x64.h"  // OrdLoad32, OrdStore32, SpinTry64, SpinRelease64
namespace {
uint32_t gLineStopGo = 0, gLineStopHeld = 0, gLineStopDone = 0;
KRAKEN_SCC_ABI void LineStopTestNop(uint64_t) {}
// Waits up to `seconds` for *flag to be nonzero; whether it is.
bool LineStopWait(const uint32_t* flag, uint64_t seconds) {
  const uint64_t t0 = rdtsc();
  while (OrdLoad32(flag) == 0) {
    if (rdtsc() - t0 > seconds * gTicksPerSecond) return false;
    __asm__ volatile("pause");
  }
  return true;
}
}  // namespace

void LineStopTestAp() {
  if (ThisCpuIndex() != 1) return;
  while (OrdLoad32(&gLineStopGo) == 0) __asm__ volatile("pause");
  LineSlot* s = gFnLine;
  if (s == nullptr || SpinTry64(&s->lock) == 0) {
    OrdStore32(&gLineStopHeld, 2);  // not taken
    return;
  }
  OrdStore32(&gLineStopHeld, 1);
  const uint64_t t0 = rdtsc();
  while (rdtsc() - t0 < gTicksPerSecond / 2) __asm__ volatile("pause");
  uint64_t old[2];
  LineXchg(s->closure, reinterpret_cast<uint64_t>(&LineStopTestNop), 0x5a5a, old);
  SpinRelease64(&s->lock);
  OrdStore32(&gLineStopDone, 1);
}

void LineStopTestExit() {
  OrdStore32(&gLineStopGo, 1);
  const bool held = LineStopWait(&gLineStopHeld, 2) && OrdLoad32(&gLineStopHeld) == 1;
  DisplayString(held ? "line stop test: CPU 1 holds the line's bind lock\n"
                     : "line stop test: CPU 1 did not take the line's bind lock: BAD\n");
}

// ord_x64.asm: waits for *flag, then the pair in one 16-byte load, in one routine.
extern "C" KRAKEN_SCC_ABI bool LineStopWaitLoad16(const uint32_t* flag, uint64_t ticks,
                                                  const uint64_t* pair, uint64_t* out);
void LineStopTestCheck() {
  uint64_t out[2] = {1, 1};  // left as is if CPU 1 never set Done
  const bool done = LineStopWaitLoad16(&gLineStopDone, 2 * gTicksPerSecond, gFnLine->closure, out);
  const uint64_t code = out[0], env = out[1];
  DisplayString("line stop test: closure after the stop and CPU 1's swap: ");
  DisplayUint64(code);
  DisplayString(", ");
  DisplayUint64(env);
  DisplayString(done && code == 0 && env == 0 ? ": ok\n" : ": BAD\n");
}
#endif

#if defined(KRAKEN_HEAP_TIME) && KRAKEN_HEAP_TIME
// HEAP_TIME=1 (build.sh, a test build): the TSC around the heap's setup
// (HeapSetup: S's 2 MiB pages taken, zeroed serially on the BSP and mapped),
// so the board can read how long the boot spends zeroing S. The call site
// stays one line (KRAKEN_HEAPZ_BEGIN/END, debug.h), so default images keep
// their line numbers. After the setup: S's pages are walked to count frames
// and bump pages, then the result and the summary are printed and held 2 s.
static uint64_t gHeapzT0 = 0;

void HeapzBegin() { gHeapzT0 = rdtsc(); }

void HeapzEnd() {
  const uint64_t ticks = rdtsc() - gHeapzT0;
  // ticks * 1000 / (ticks per ms): no 128-bit divide (the image has no compiler runtime); ticks * 1000
  // stays below 2^64 for any setup under about 80 days at 2.5 GHz.
  const uint64_t per_ms = gTicksPerSecond / 1000;
  const uint64_t us = per_ms == 0 ? 0 : ticks * 1000 / per_ms;
  // The walk translates every S page, so it runs only when no page was refused (left unmapped): a
  // refused page makes the line FAIL with frames and bump 0.
  uint64_t frames = 0, bump = 0;
  for (uint64_t off = 0; HeapMapRefused() == 0 && off < HeapMappedBytes(); off += uint64_t{2} << 20) {
    if (InFrameBlock(PhysicalAddressForVirtualAddress(HeapSBase() + off))) {
      ++frames;
    } else {
      ++bump;
    }
  }
  const uint64_t mib = HeapMappedBytes() >> 20;
  const bool pass = per_ms != 0 && mib != 0 && bump == 0 && HeapMapRefused() == 0;
  for (int k = 0; k < 2; ++k) {
    DisplayString(k == 0 ? "heapz: S " : "KRAKEN HEAPZ SUMMARY: S ");
    DisplayDecimal(mib);
    DisplayString(" MiB zeroed and mapped in ");
    DisplayDecimal(us);
    DisplayString(" us (decimal; frames ");
    DisplayDecimal(frames);
    DisplayString(", bump ");
    DisplayDecimal(bump);
    DisplayString(", refused ");
    DisplayDecimal(HeapMapRefused());
    DisplayString(", TSC ticks per second ");
    DisplayDecimal(gTicksPerSecond);
    DisplayString(pass ? ") PASS\n" : ") FAIL\n");
  }
  WaitMsec(2000);
}
#endif

// Unit traps (runtime_x64.h): the unit-trap test and the frame's cs.
uint64_t gExceptionIstTop[kMaxCpus];
bool UnitTrapIs(uint64_t vector, uint64_t rip, uint64_t cs) {
  // NMI (2), #DF (8) and #MC (18) are never the unit's, whatever IST they arrive on.
  if (vector >= 32 || vector == 2 || vector == 8 || vector == 18) return false;
  const bool unit = SccPcInUnitCode(rip) || ((vector == 1 || vector == 3) && SccPcInUnitCode(rip - 1));
  return unit && cs == 0x08;
}
uint64_t TrapFrameCs(uint64_t rip) {
  // The CPU's frame at the exception IST's top: ss, rsp, rflags, cs, rip (isr_stub read rip at top - 40).
  const uint64_t top = gExceptionIstTop[ThisCpuIndex()];
  if (top == 0 || *reinterpret_cast<const uint64_t*>(top - 40) != rip) return 0;
  return *reinterpret_cast<const uint64_t*>(top - 32);
}
uint64_t UnitTrapCr2() {
  uint64_t v;
  __asm__ volatile("movq %%cr2, %0" : "=r"(v));
  return v;
}

#if (defined(KRAKEN_UNIT_TRAP_LATE) && KRAKEN_UNIT_TRAP_LATE) || \
    (defined(KRAKEN_UNIT_TRAP_LINE) && KRAKEN_UNIT_TRAP_LINE) || (defined(KRAKEN_UNIT_TRAP_STK) && KRAKEN_UNIT_TRAP_STK)
/* UNIT_TRAP_LATE, UNIT_TRAP_LINE and UNIT_TRAP_STK (build.sh, test knobs): the first `ud2` (0f 0b), or the first `push
   rbp` (55), in the unit's text (runtime_x64.h: the late, line and stack unit traps). 0 if there is none. */
static uint64_t UnitTrapFind(uint8_t b0, bool two, uint8_t b1) {
  for (uint64_t p = gRawUnitCode.code_lo; p + 1 < gRawUnitCode.code_hi; ++p) {
    const uint8_t* b = reinterpret_cast<const uint8_t*>(p);
    if (b[0] == b0 && (!two || b[1] == b1)) return p;
  }
  return 0;
}
uint64_t UnitTrapUd2() { return UnitTrapFind(0x0f, true, 0x0b); }
uint64_t UnitTrapPushRbp() { return UnitTrapFind(0x55, false, 0); }
#endif
