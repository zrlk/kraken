// The memory type of the RAM the stub hands out (declared in x64_mmu.h).
// Its own file, so that x64_mmu.cc keeps only page-table code: nothing here
// writes a table, it only reads the BSP's (PatRamCheck).
#include <efi.h>

#include "debug.h"
#include "mtrr_ram_core.h"
#include "stub.h"  // memset
#include "ord_x64.h"  // Xadd64, OrdLoad64: the end summary's counts
#include "x64.h"   // rdmsr, __cpuid, kPatMsr
#include "x64_mmu.h"

extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started

// Scope: the memory map's descriptors MemoryMapMayHandOut accepts.
// (a) MTRRs: every CPU reads its own MSRs and walks the read-only gMemoryMap;
//     no saved copy, no global, no cross-CPU compare. Under a hypervisor
//     (CPUID.1:ECX[31]) the BSP prints a skip line and no CPU evaluates:
//     TCG ignores MTRRs, OVMF leaves the APs' at zero, and a guest cannot see
//     the host's types, so pair cells in a VM are not covered.
// (a') PAT: once, on the BSP (the APs run on the BSP's tables): every leaf
//     over an in-scope range is present, identity and selects a WB entry of
//     this CPU's IA32_PAT. Writability is not required (loader code may be
//     read-only), so FrameAllocInit's drop of a block that is not identity WB
//     and writable stays, and can fire only for a read-only leaf.
// KRAKEN_MTRR_REFUSE=0 (build.sh MTRR_REFUSE=0) reports only: a CPU that would
// refuse prints one line ending "would refuse (report only)" and boots on
// (report-only on a new board's first boots, then the default);
// at the unit's end ReportRamTypes prints one line with every CPU's result
// (an AP prints nothing when it is fine), so that a screen's last page
// carries the APs' result too;
// KRAKEN_MTRR_REFUSE=1, the default, PANICs (refuse, don't trim: nothing is removed
// from any allocator). KRAKEN_MTRR_NEG (build.sh MTRR_NEG, test only): 1 force
// (evaluate under a hypervisor too), 2 uc_ram (force, and this CPU's copy of
// its ranges gains one UC range over the first page of the first in-scope map
// range at or above 1 MiB, where the variable ranges decide; no MSR write),
// 3 pat_ram (the PAT check reads entry 0 as not WB).
#ifndef KRAKEN_MTRR_REFUSE
#define KRAKEN_MTRR_REFUSE 1
#endif
#ifndef KRAKEN_MTRR_NEG
#define KRAKEN_MTRR_NEG 0
#endif

namespace {

// The end summary's counts (ReportRamTypes). Each CPU adds to them while it
// checks, with a locked add: the BSP before the unit starts, an AP before it
// joins (SmpApJoin), so at the unit's end every started CPU's check is in
// them.
uint64_t gRamCpus = 0;         // CPUs that ran CheckRamTypes
uint64_t gRamMtrrChecked = 0;  // of them, those whose MTRRs were evaluated
uint64_t gRamRefusals = 0;     // refusal lines printed, MTRR and PAT

// One line, built whole and written with one DisplayChars, so that two CPUs'
// lines do not interleave.
struct RamLine {
  char b[200];
  uint64_t n = 0;
  RamLine& S(const char* s) {
    while (*s && n < sizeof(b) - 1) b[n++] = *s++;
    return *this;
  }
  RamLine& H(uint64_t v) {
    char d[16];
    int k = 0;
    do {
      d[k++] = "0123456789abcdef"[v & 15];
      v >>= 4;
    } while (v != 0);
    while (k > 0 && n < sizeof(b) - 1) b[n++] = d[--k];
    return *this;
  }
  void Out() {
    b[n++] = '\n';
    DisplayChars(b, n);
  }
};

// MemoryMapMayHandOut's type list (above), repeated: the two must stay equal.
bool HandOutType(uint32_t t) {
  return t == EfiConventionalMemory || t == EfiBootServicesCode || t == EfiBootServicesData ||
         t == EfiLoaderCode || t == EfiLoaderData;
}

// This CPU's MTRRs; returns its variable range count (IA32_MTRRCAP.VCNT),
// of which at most kMaxVar are read.
uint32_t ReadMtrrState(mtrr_ram::State* m) {
  memset(m, 0, sizeof(*m));
  uint32_t eax, ebx, ecx, edx;
  uint64_t max_phys_bits = 36;
  __cpuid(0x80000000, eax, ebx, ecx, edx);
  if (eax >= 0x80000008) {
    __cpuid(0x80000008, eax, ebx, ecx, edx);
    if ((eax & 0xFF) >= 36 && (eax & 0xFF) <= 52) max_phys_bits = eax & 0xFF;  // else keep 36
  }
  m->phys_mask = ((1ULL << max_phys_bits) - 1) & ~0xFFFULL;
  __cpuid(1, eax, ebx, ecx, edx);
  if ((edx & (1u << 12)) == 0) return 0;
  m->present = true;
  uint64_t cap = rdmsr(kMtrrCapMsr);
  m->def_type = rdmsr(kMtrrDefTypeMsr);
  m->enabled = ((m->def_type >> 11) & 1) != 0;
  m->fixed_enabled = ((m->def_type >> 10) & 1) != 0 && ((cap >> 8) & 1) != 0;
  if ((cap >> 8) & 1) {
    static const uint32_t kFixedMsr[11] = {0x250, 0x258, 0x259, 0x268, 0x269, 0x26A,
                                           0x26B, 0x26C, 0x26D, 0x26E, 0x26F};
    for (int i = 0; i < 11; ++i) m->fixed[i] = rdmsr(kFixedMsr[i]);
  }
  uint32_t vcnt = static_cast<uint32_t>(cap & 0xFF);
  m->nvar = vcnt < mtrr_ram::kMaxVar ? vcnt : mtrr_ram::kMaxVar;
  for (uint32_t n = 0; n < m->nvar; ++n) {
    m->base[n] = rdmsr(kMtrrPhysBase0Msr + 2 * n);
    m->mask[n] = rdmsr(kMtrrPhysBase0Msr + 2 * n + 1);
  }
  return vcnt;
}

void MtrrRamVerdict(RamLine& l) {
#if KRAKEN_MTRR_REFUSE
  l.Out();
  PANIC("mtrr ram check: RAM the stub hands out is not WB or WT on this CPU");
#else
  Xadd64(&gRamRefusals, 1);
  l.S(": would refuse (report only)").Out();
#endif
}

void PatRamVerdict(RamLine& l) {
#if KRAKEN_MTRR_REFUSE
  l.Out();
  PANIC("pat ram check: a leaf over RAM the stub hands out is not identity WB");
#else
  Xadd64(&gRamRefusals, 1);
  l.S(": would refuse (report only)").Out();
#endif
}

void MtrrRamCheck(uint32_t cpu, bool bsp) {
  mtrr_ram::State m;
  uint32_t vcnt = ReadMtrrState(&m);
  RamLine l;
  l.S("mtrr ram check: cpu ").H(cpu).S(": ");
  if (!m.present) {
    if (bsp) l.S("no MTRRs (the PAT decides)").Out();
    return;
  }
  if (!m.enabled) {
    l.S("MTRRs disabled (all UC)");
    return MtrrRamVerdict(l);
  }
  if (vcnt > mtrr_ram::kMaxVar) {
    l.S("more than ").H(mtrr_ram::kMaxVar).S(" variable MTRRs (").H(vcnt).S(")");
    return MtrrRamVerdict(l);
  }
  uint32_t bad = mtrr_ram::FirstNonContiguous(m);
  if (bad != m.nvar) {
    l.S("variable MTRR ").H(bad).S(" has a non-contiguous mask");
    return MtrrRamVerdict(l);
  }
  uint32_t type;
  uint64_t start, pages, ranges = 0;
#if KRAKEN_MTRR_NEG == 2
  for (uint64_t i = 0; MemoryMapEntry(i, &type, &start, &pages); ++i) {
    if (!HandOutType(type) || pages == 0 || start < 0x100000) continue;
    m.base[m.nvar] = (start & m.phys_mask) | mtrr_ram::kUc;
    m.mask[m.nvar] = m.phys_mask | (1ULL << 11);  // one 4 KiB page
    ++m.nvar;
    break;
  }
#endif
  for (uint64_t i = 0; MemoryMapEntry(i, &type, &start, &pages); ++i) {
    if (!HandOutType(type)) continue;
    uint64_t end = start + pages * 4096, at, to;
    int t;
    if (!mtrr_ram::RangeOk(m, start, end, &at, &to, &t)) {
      l.S("map range ").H(start).S("-").H(end).S(" has ").H(at).S("-").H(to).S(" ");
      l.S(mtrr_ram::TypeName(t));
      return MtrrRamVerdict(l);
    }
    ++ranges;
  }
  if (bsp) l.S("ok, ").H(ranges).S(" map ranges WB or WT").Out();
}

// Whether IA32_PAT entry index selects WB (type 6).
bool PatEntryWb(uint64_t pat, unsigned index) {
#if KRAKEN_MTRR_NEG == 3
  if (index == 0) return false;
#endif
  return ((pat >> (8 * index)) & 0xFF) == mtrr_ram::kWb;
}

void PatRamCheck() {
  uint64_t pat = rdmsr(kPatMsr);
  RamLine l;
  l.S("pat ram check: ");
  uint32_t type;
  uint64_t start, pages, ranges = 0;
  for (uint64_t i = 0; MemoryMapEntry(i, &type, &start, &pages); ++i) {
    if (!HandOutType(type)) continue;
    uint64_t end = start + pages * 4096;
    for (uint64_t va = start; va < end;) {
      const char* why = nullptr;
      uint64_t size = 0, pa = 0;
      uint64_t e = LeafRaw(va, &size);
      bool large = size != 4096;
      if (e == 0) {
        why = "not mapped";
      } else {
        pa = (e & kAddressMask & ~(size - 1)) | (va & (size - 1));
      }
      if (why == nullptr && pa != va) why = "not identity";
      if (why == nullptr && !PatEntryWb(pat, PatIndex(e, large))) why = "its PAT entry is not WB";
      if (why != nullptr) {
        l.S("map range ").H(start).S("-").H(end).S(": va ").H(va).S(" ").S(why);
        return PatRamVerdict(l);
      }
      va = (va | (size - 1)) + 1;
    }
    ++ranges;
  }
  l.S("ok, ").H(ranges).S(" map ranges identity-mapped WB").Out();
}

}  // namespace

void CheckRamTypes(uint32_t cpu, bool bsp) {
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  bool hypervisor = ((ecx >> 31) & 1) != 0;
  Xadd64(&gRamCpus, 1);
  if (hypervisor && KRAKEN_MTRR_NEG != 1 && KRAKEN_MTRR_NEG != 2) {
    if (bsp) RamLine().S("mtrr ram check: skipped (hypervisor)").Out();
  } else {
    Xadd64(&gRamMtrrChecked, 1);
    MtrrRamCheck(cpu, bsp);
  }
  if (bsp) PatRamCheck();
}

void ReportRamTypes() {
  RamLine()
      .S("mtrr ram check: at the end: cpus ")
      .H(OrdLoad64(&gRamCpus))
      .S("/")
      .H(gCpuCount)
      .S(", mtrr checked ")
      .H(OrdLoad64(&gRamMtrrChecked))
      .S(", refusals ")
      .H(OrdLoad64(&gRamRefusals))
      .Out();
}
