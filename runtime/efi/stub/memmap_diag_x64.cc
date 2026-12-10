/*
 * Kraken EFI stub, x86-64, only with MEMMAP_DIAG=1 (build.sh): one screen
 * with the firmware's memory map, the MTRRs and IA32_PAT, then a halt. It is
 * a diagnostic for sizing the heap above 4 GiB and is not part of a unit's run.
 * See memmap_diag_x64.h.
 */
#include "memmap_diag_x64.h"

#include <efi.h>

#include "debug.h"
#include "x64.h"
#include "x64_mmu.h"

extern uint32_t video_hres;  // debug.cc

namespace {

struct Block {
  uint64_t base, pages;
  uint32_t type;
};
constexpr uint64_t kMaxBlocks = 512;
Block gBlocks[kMaxBlocks];
uint64_t gBlockCount = 0;

const char* TypeName(uint32_t t) {
  static const char* const kNames[] = {"resv",  "lcode", "ldata", "bcode", "bdata", "rcode",
                                       "rdata", "ram",   "unusb", "acpiR", "acpiN", "mmio",
                                       "mmioP", "pal",   "pers",  "unacc"};
  return t < sizeof(kNames) / sizeof(kNames[0]) ? kNames[t] : "other";
}

// The memory a kernel may use after ExitBootServices: the class "ram"
// (ClassOf) and ACPI reclaim (UEFI 2.10, 7.2).
bool Usable(uint32_t t) { return t == 7 || t == 9; }

void Pad(const char* s, uint64_t width) {
  uint64_t n = 0;
  while (s[n] != 0) ++n;
  DisplayString(s);
  for (; n < width; ++n) DisplayString(" ");
}

void Dec(uint64_t v) {
  char s[21];
  int i = 20;
  s[i] = 0;
  do {
    s[--i] = static_cast<char>('0' + v % 10);
    v /= 10;
  } while (v != 0);
  DisplayString(s + i);
}

const char* MtrrTypeName(uint64_t t) {
  switch (t) {
    case 0: return "UC";
    case 1: return "WC";
    case 4: return "WT";
    case 5: return "WP";
    case 6: return "WB";
    default: return "??";
  }
}

// The class a block is shown and merged as: the memory a kernel may use
// once boot services have exited (loader and boot services code and data,
// conventional; UEFI 2.10, 7.2) is one class, "ram" (shown as type 7);
// every other type is its own class.
uint32_t ClassOf(uint32_t t) { return (t >= 1 && t <= 4) || t == 7 ? 7 : t; }

// The memory map that InitMMU saw, sorted by base, with adjacent blocks of
// the same class merged.
void CollectBlocks() {
  const char* p;
  UINTN size, dsize;
  MemoryMapView(&p, &size, &dsize);
  gBlockCount = 0;
  for (const char* limit = p + size; p != nullptr && p < limit; p += dsize) {
    auto* md = reinterpret_cast<const EFI_MEMORY_DESCRIPTOR*>(p);
    Block b = {md->PhysicalStart, md->NumberOfPages, ClassOf(md->Type)};
    if (gBlockCount == kMaxBlocks) break;
    uint64_t i = gBlockCount++;
    while (i > 0 && gBlocks[i - 1].base > b.base) {
      gBlocks[i] = gBlocks[i - 1];
      --i;
    }
    gBlocks[i] = b;
  }
  uint64_t n = 0;
  for (uint64_t i = 0; i < gBlockCount; ++i) {
    if (n > 0 && gBlocks[n - 1].type == gBlocks[i].type &&
        gBlocks[n - 1].base + gBlocks[n - 1].pages * 4096 == gBlocks[i].base) {
      gBlocks[n - 1].pages += gBlocks[i].pages;
    } else {
      gBlocks[n++] = gBlocks[i];
    }
  }
  gBlockCount = n;
}

struct Var {
  uint64_t start, size, type;
  bool on, contiguous;
};
constexpr uint32_t kMaxVar = 32;
Var gVar[kMaxVar];
uint32_t gVarCount = 0;
uint64_t gDefType = 0;
bool gMtrrOn = false;

// The MTRR type of address a by the variable ranges and the default type
// (SDM 14.11.4.1): UC if any matching range is UC, WT if the matching ranges
// are WT and WB, the one type if all agree, the default with none; 0xFF
// (undefined) for other overlaps.
uint64_t TypeAt(uint64_t a) {
  bool any = false;
  uint64_t t = 0;
  bool uc = false, wt = false, wb = false, other = false;
  for (uint32_t i = 0; i < gVarCount; ++i) {
    const Var& v = gVar[i];
    if (!v.on || a < v.start || a - v.start >= v.size) continue;
    any = true;
    t = v.type;
    if (v.type == 0) uc = true;
    else if (v.type == 4) wt = true;
    else if (v.type == 6) wb = true;
    else other = true;
  }
  if (!any) return gDefType;
  if (uc) return 0;
  if (other) {
    // All the matching ranges must have that one type.
    for (uint32_t i = 0; i < gVarCount; ++i) {
      const Var& v = gVar[i];
      if (v.on && a >= v.start && a - v.start < v.size && v.type != t) return 0xFF;
    }
    return t;
  }
  if (wt) return 4;
  return wb ? 6 : gDefType;
}

}  // namespace

void MemMapDiagScreen() {
  DisplayClear(1);
  uint64_t cols_px = video_hres;
  uint64_t rows = DisplayRows(1);
  uint64_t chars = cols_px / 8;
  CollectBlocks();

  // Memory map: "type  base         pages   " cells, as many per line as fit.
  constexpr uint64_t kCell = 34;
  uint64_t per = chars / kCell == 0 ? 1 : chars / kCell;
  DisplayString("memmap diag: EFI memory map, ");
  Dec(gBlockCount);
  DisplayString(" blocks, sorted; ram = loader/boot code+data and conventional, neighbours of one class merged; base hex, pages hex (4 KiB)\n");
  // Lines left for the map: the MTRR part takes at most 6 + var lines.
  uint64_t reserve = 10 + kMaxVar / (per == 0 ? 1 : per);
  uint64_t map_lines = rows > reserve + 2 ? rows - reserve - 2 : 4;
  uint64_t shown = 0;
  for (uint64_t i = 0; i < gBlockCount; ++i) {
    if (i / per >= map_lines) break;
    Pad(TypeName(gBlocks[i].type), 6);
    DisplayHex(gBlocks[i].base, 12);
    DisplayString(" ");
    DisplayHex(gBlocks[i].pages, 8);
    ++shown;
    DisplayString((i + 1) % per == 0 || i + 1 == gBlockCount ? "\n" : "      ");
  }
  if (shown < gBlockCount) {
    if (shown % per != 0) DisplayString("\n");
    DisplayString("... ");
    Dec(gBlockCount - shown);
    DisplayString(" more blocks not shown\n");
  }

  // MTRRs (SDM 14.11.2) and PAT (SDM 14.12.2).
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  bool have_mtrr = (edx & (1u << 12)) != 0;
  bool have_pat = (edx & (1u << 16)) != 0;
  uint64_t phys_bits = 36;
  __cpuid(0x80000000, eax, ebx, ecx, edx);
  if (eax >= 0x80000008) {
    __cpuid(0x80000008, eax, ebx, ecx, edx);
    phys_bits = eax & 0xFF;
  }
  uint64_t phys_mask = ((1ULL << phys_bits) - 1) & ~0xFFFULL;
  gVarCount = 0;
  if (!have_mtrr) {
    DisplayString("MTRRs: none (CPUID.01H:EDX[12] clear)\n");
  } else {
    uint64_t cap = rdmsr(0xFE), def = rdmsr(0x2FF);
    gMtrrOn = (def & (1ULL << 11)) != 0;
    gDefType = gMtrrOn ? (def & 0xFF) : 0;
    DisplayString("MTRR cap ");
    DisplayHex(cap, 4);
    DisplayString(" def_type ");
    DisplayHex(def, 4);
    DisplayString(gMtrrOn ? " (enabled, default " : " (DISABLED: all UC");
    if (gMtrrOn) {
      DisplayString(MtrrTypeName(def & 0xFF));
      DisplayString((def & (1ULL << 10)) ? ", fixed on" : ", fixed off");
    }
    DisplayString(") phys bits ");
    Dec(phys_bits);
    DisplayString("\n");
    if ((cap & (1ULL << 8)) != 0) {
      static const uint32_t kFixed[] = {0x250, 0x258, 0x259, 0x268, 0x269, 0x26A,
                                        0x26B, 0x26C, 0x26D, 0x26E, 0x26F};
      DisplayString("fixed 250/258/259/268-26a:");
      for (uint32_t i = 0; i < 11; ++i) {
        if (i == 6) DisplayString("\nfixed 26b-26f:            ");
        DisplayString(" ");
        DisplayHex(rdmsr(kFixed[i]), 16);
      }
      DisplayString("\n");
    }
    uint32_t vcnt = static_cast<uint32_t>(cap & 0xFF);
    if (vcnt > kMaxVar) vcnt = kMaxVar;
    uint64_t vper = chars / 40 == 0 ? 1 : chars / 40;
    for (uint32_t n = 0; n < vcnt; ++n) {
      uint64_t base = rdmsr(0x200 + 2 * n), mask = rdmsr(0x201 + 2 * n);
      Var& v = gVar[gVarCount++];
      v.on = (mask & (1ULL << 11)) != 0;
      v.type = base & 0xFF;
      v.start = base & mask & phys_mask;
      v.size = (~mask & phys_mask) + 0x1000;
      v.contiguous = (v.size & (v.size - 1)) == 0;
      DisplayString("v");
      Dec(n);
      DisplayString(n < 10 ? "  " : " ");
      if (!v.on) {
        Pad("off", 33);  // the width of an enabled range's cell
      } else {
        DisplayHex(v.start, 12);
        DisplayString(" +");
        DisplayHex(v.size, 12);
        DisplayString(" ");
        DisplayString(MtrrTypeName(v.type));
        DisplayString(v.contiguous ? "    " : " NC ");
      }
      DisplayString((n + 1) % vper == 0 || n + 1 == vcnt ? "\n" : "  ");
    }
  }
  if (have_pat) {
    uint64_t pat = rdmsr(0x277);
    DisplayString("IA32_PAT ");
    DisplayHex(pat, 16);
    DisplayString(" (PA0..PA7:");
    for (unsigned i = 0; i < 8; ++i) {
      uint64_t t = (pat >> (8 * i)) & 0xFF;
      DisplayString(" ");
      DisplayString(t == 7 ? "UC-" : MtrrTypeName(t));
    }
    DisplayString(")\n");
  } else {
    DisplayString("IA32_PAT: none (CPUID.01H:EDX[16] clear)\n");
  }

  // The verdict: every page of usable RAM at or above 4 GiB has MTRR type
  // WB. The type is constant between the boundaries of the variable
  // ranges, so it is evaluated at each block's start and at each range
  // boundary inside it.
  constexpr uint64_t k4G = 1ULL << 32;
  uint64_t ram_pages = 0;
  bool all_wb = true, nc = false;
  uint64_t bad_at = 0, bad_type = 0;
  for (uint32_t i = 0; i < gVarCount; ++i) {
    if (gVar[i].on && !gVar[i].contiguous) nc = true;
  }
  for (uint64_t i = 0; i < gBlockCount && !nc; ++i) {
    const Block& b = gBlocks[i];
    if (!Usable(b.type)) continue;
    uint64_t s = b.base < k4G ? k4G : b.base, e = b.base + b.pages * 4096;
    if (s >= e) continue;
    ram_pages += (e - s) / 4096;
    uint64_t a = s;
    while (a < e && all_wb) {
      uint64_t t = have_mtrr ? (gMtrrOn ? TypeAt(a) : 0) : 6;
      if (t != 6) {
        all_wb = false;
        bad_at = a;
        bad_type = t;
        break;
      }
      // The next boundary of a variable range after a.
      uint64_t next = e;
      for (uint32_t j = 0; j < gVarCount; ++j) {
        const Var& v = gVar[j];
        if (!v.on) continue;
        if (v.start > a && v.start < next) next = v.start;
        if (v.start + v.size > a && v.start + v.size < next) next = v.start + v.size;
      }
      a = next;
    }
  }
  DisplayString("usable RAM (ram + acpiR) at or above 4 GiB: ");
  Dec(ram_pages / 256);
  DisplayString(" MiB; ");
  if (ram_pages == 0) {
    DisplayString("all WB: n/a (none)\n");
  } else if (nc) {
    DisplayString("all WB: unknown (a variable MTRR has a non-contiguous mask)\n");
  } else if (all_wb) {
    DisplayString("all WB: yes\n");
  } else {
    DisplayString("all WB: NO, first non-WB at ");
    DisplayHex(bad_at, 12);
    DisplayString(" type ");
    DisplayString(bad_type == 0xFF ? "undefined overlap" : MtrrTypeName(bad_type));
    DisplayString("\n");
  }
  DisplayString("memmap diag: end (halted)\n");
  for (;;) __asm__ volatile("cli\n  hlt" ::: "memory");
}
