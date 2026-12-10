// Kraken EFI stub: the 16-byte atomicity self-test (atomic16_selftest.h).

#include "atomic16_selftest.h"

#include <efimp.h>
#include <stdint.h>  // clang's own header

#include "acpi.h"
#include "debug.h"

#if !defined(KRAKEN_ATOMIC16_SELFTEST) || !KRAKEN_ATOMIC16_SELFTEST
#error "build with runtime/efi/build.sh ATOMIC16_SELFTEST=1"
#endif
#ifndef KRAKEN_ATOMIC16_MODE
#define KRAKEN_ATOMIC16_MODE 0
#endif
// 0: one writer, plain aligned 16-byte stores. 1: two writers, 16-byte
// compare-and-swap (x64 lock cmpxchg16b, A64 CASPAL). 2: the negative
// control, one writer that splits each store into two 8-byte stores; it must
// report TORN.
static_assert(KRAKEN_ATOMIC16_MODE >= 0 && KRAKEN_ATOMIC16_MODE <= 2);

namespace {

constexpr bool kCas = KRAKEN_ATOMIC16_MODE == 1;
constexpr bool kSplit = KRAKEN_ATOMIC16_MODE == 2;
constexpr uint32_t kWriters = kCas ? 2 : 1;
constexpr uint64_t kAtomic16Stores = 2000000;
constexpr uint64_t kCasOps = 1000000;  // per CAS writer
// Overlap evidence: every reader must see the cell change at least this
// often between two of its consecutive loads.
constexpr uint64_t kMinChanges = 1000;
// Contention evidence (mode 1): CAS attempts that lost to the other writer.
constexpr uint64_t kMinCasLosses = 100;
constexpr uint64_t kPatternA = 0xA5A5A5A5A5A5A5A5ULL;
constexpr uint64_t kPatternB = 0x5A5A5A5A5A5A5A5AULL;

// Its own cache line, away from the counters the participants update.
alignas(64) uint64_t gCell[8] = {kPatternA, kPatternA};
alignas(64) uint32_t gParticipants = 0;  // set by the BSP before any start
uint32_t gReady = 0;        // start barrier (atomic)
uint32_t gTicket = 0;       // tickets below kWriters write (atomic)
uint32_t gWritersDone = 0;  // atomic
uint64_t gLoads = 0, gTorn = 0, gReaders = 0;  // atomic sums
uint64_t gMinChanges = ~0ULL;                  // atomic min over readers
uint64_t gCasWins = 0, gCasLosses = 0, gCasTorn = 0;  // atomic sums (mode 1)
uint64_t gFirstTorn[2] = {0, 0};
uint32_t gFirstTornSet = 0;

inline void Relax() {
#if defined(__x86_64__)
  __asm__ volatile("pause" ::: "memory");
#else
  __asm__ volatile("yield" ::: "memory");
#endif
}

// ONE aligned 16-byte store of (v, v) into the cell; in mode 2 two 8-byte
// stores instead (the negative control).
inline void Store16(uint64_t v) {
#if defined(__x86_64__)
  if constexpr (kSplit) {
    __asm__ volatile("movq %0, (%1)\n\tmovq %0, 8(%1)" : : "r"(v), "r"(gCell) : "memory");
  } else {
    __asm__ volatile(
        "movq %0, %%xmm0\n\t"
        "punpcklqdq %%xmm0, %%xmm0\n\t"
        "movdqa %%xmm0, (%1)"
        :
        : "r"(v), "r"(gCell)
        : "xmm0", "memory");
  }
#elif defined(__aarch64__)
  if constexpr (kSplit) {
    __asm__ volatile("str %0, [%1]\n\tstr %0, [%1, #8]" : : "r"(v), "r"(gCell) : "memory");
  } else {
    // A pair of X registers, never a Q register (ldr/str q is two 8-byte
    // accesses, Arm ARM B2.2.1.1).
    __asm__ volatile("stp %0, %0, [%1]" : : "r"(v), "r"(gCell) : "memory");
  }
#else
#error "x86-64 or AArch64"
#endif
}

// ONE aligned 16-byte load of the cell into lo, hi.
inline void Load16(uint64_t* lo, uint64_t* hi) {
  uint64_t l, h;
#if defined(__x86_64__)
  __asm__ volatile(
      "movdqa (%2), %%xmm0\n\t"
      "movq %%xmm0, %0\n\t"
      "punpckhqdq %%xmm0, %%xmm0\n\t"
      "movq %%xmm0, %1"
      : "=r"(l), "=r"(h)
      : "r"(gCell)
      : "xmm0", "memory");
#else
  __asm__ volatile("ldp %0, %1, [%2]" : "=&r"(l), "=&r"(h) : "r"(gCell) : "memory");
#endif
  *lo = l;
  *hi = h;
}

// ONE 16-byte compare-and-swap of the cell: if it holds (*lo, *hi), store
// (nlo, nhi) and return true; otherwise return false. Either way *lo, *hi
// get the value the instruction read (one 16-byte access).
inline bool Cas16(uint64_t* lo, uint64_t* hi, uint64_t nlo, uint64_t nhi) {
#if defined(__x86_64__)
  bool ok;
  uint64_t l = *lo, h = *hi;
  __asm__ volatile("lock cmpxchg16b (%[p])"
                   : "=@ccz"(ok), "+a"(l), "+d"(h)
                   : [p] "r"(gCell), "b"(nlo), "c"(nhi)
                   : "memory");
  *lo = l;
  *hi = h;
  return ok;
#else
  register uint64_t x0 __asm__("x0") = *lo;
  register uint64_t x1 __asm__("x1") = *hi;
  register uint64_t x2 __asm__("x2") = nlo;
  register uint64_t x3 __asm__("x3") = nhi;
  uint64_t elo = *lo, ehi = *hi;
  __asm__ volatile(".arch_extension lse\n\tcaspal x0, x1, x2, x3, [%[p]]"
                   : "+r"(x0), "+r"(x1)
                   : "r"(x2), "r"(x3), [p] "r"(gCell)
                   : "memory");
  *lo = x0;
  *hi = x1;
  return x0 == elo && x1 == ehi;
#endif
}

void NoteTorn(uint64_t lo, uint64_t hi) {
  if (__atomic_exchange_n(&gFirstTornSet, 1, __ATOMIC_ACQ_REL) == 0) {
    gFirstTorn[0] = lo;
    gFirstTorn[1] = hi;
  }
}

bool IsPattern(uint64_t lo, uint64_t hi) {
  return lo == hi && (lo == kPatternA || lo == kPatternB);
}

// Mode 1 writer: flips the cell between (A, A) and (B, B) with 16-byte CAS
// against the other writer, counting wins and losses.
void CasWriter() {
  uint64_t lo = kPatternA, hi = kPatternA, wins = 0, losses = 0, torn = 0;
  for (uint64_t i = 0; i < kCasOps; ++i) {
    uint64_t n = lo == kPatternA ? kPatternB : kPatternA;
    if (Cas16(&lo, &hi, n, n)) {
      ++wins;
      lo = hi = n;
    } else {
      ++losses;
      if (!IsPattern(lo, hi)) {
        ++torn;
        NoteTorn(lo, hi);
      }
    }
  }
  __atomic_fetch_add(&gCasWins, wins, __ATOMIC_RELAXED);
  __atomic_fetch_add(&gCasLosses, losses, __ATOMIC_RELAXED);
  __atomic_fetch_add(&gCasTorn, torn, __ATOMIC_RELAXED);
}

// Each participant (on x64 no boot services and no output: UEFI 2.10,
// 13.4; on A64 started by PSCI CPU_ON, outside the firmware).
VOID EFIAPI ApProcedure(VOID*) {
  uint32_t k = __atomic_fetch_add(&gTicket, 1, __ATOMIC_ACQ_REL);
  // Start barrier: nobody starts before every participant has arrived.
  __atomic_fetch_add(&gReady, 1, __ATOMIC_ACQ_REL);
  while (__atomic_load_n(&gReady, __ATOMIC_ACQUIRE) != gParticipants) Relax();
  if (k < kWriters) {
    if constexpr (kCas) {
      CasWriter();
    } else {
      for (uint64_t i = 0; i < kAtomic16Stores; ++i) Store16((i & 1) ? kPatternB : kPatternA);
    }
    __atomic_fetch_add(&gWritersDone, 1, __ATOMIC_RELEASE);
    return;
  }
  uint64_t loads = 0, torn = 0, changes = 0, prev = kPatternA;
  for (;;) {
    bool last = __atomic_load_n(&gWritersDone, __ATOMIC_ACQUIRE) == kWriters;
    uint64_t lo, hi;
    Load16(&lo, &hi);
    ++loads;
    if (!IsPattern(lo, hi)) {
      ++torn;
      NoteTorn(lo, hi);
    }
    if (lo != prev) ++changes;
    prev = lo;
    if (last) break;
  }
  uint64_t m = __atomic_load_n(&gMinChanges, __ATOMIC_RELAXED);
  while (changes < m && !__atomic_compare_exchange_n(&gMinChanges, &m, changes, false,
                                                      __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
  }
  __atomic_fetch_add(&gLoads, loads, __ATOMIC_RELAXED);
  __atomic_fetch_add(&gTorn, torn, __ATOMIC_RELAXED);
  __atomic_fetch_add(&gReaders, 1, __ATOMIC_RELEASE);
}

void Out(EFI_SYSTEM_TABLE* st, const char16_t* s) { EFIConOut(st, s); }
void Out(EFI_SYSTEM_TABLE* st, uint64_t v) { EFIConOut(st, v); }

#if defined(__x86_64__)

bool HasCmpxchg16b() {
  uint32_t a = 1, b, c = 0, d;
  __asm__ volatile("cpuid" : "+a"(a), "=b"(b), "+c"(c), "=d"(d));
  return (c >> 13) & 1;  // CPUID.01H:ECX.CMPXCHG16B
}

// x64: the firmware's MP services start every enabled AP; the BSP waits in
// StartupAllAPs and does not take part.
bool StartParticipants(EFI_SYSTEM_TABLE* st) {
  if (kCas && !HasCmpxchg16b()) {
    Out(st, u"atomic16: refused: no CMPXCHG16B\r\n");
    return false;
  }
  EFI_GUID guid = EFI_MP_SERVICES_PROTOCOL_GUID;
  EFI_MP_SERVICES_PROTOCOL* mp = nullptr;
  if (EFI_ERROR(st->BootServices->LocateProtocol(&guid, nullptr, reinterpret_cast<VOID**>(&mp)))) {
    Out(st, u"atomic16: refused: no EFI MP services protocol\r\n");
    return false;
  }
  UINTN cpus = 0, enabled = 0;
  EFI_STATUS s = mp->GetNumberOfProcessors(mp, &cpus, &enabled);
  if (EFI_ERROR(s)) {
    Out(st, u"atomic16: refused: GetNumberOfProcessors failed, status ");
    Out(st, static_cast<uint64_t>(s));
    Out(st, u"\r\n");
    return false;
  }
  if (enabled < kWriters + 2 || enabled < 3) {
    Out(st, u"atomic16: refused: too few APs enabled, ");
    Out(st, static_cast<uint64_t>(enabled));
    Out(st, u" CPUs\r\n");
    return false;
  }
  gParticipants = static_cast<uint32_t>(enabled - 1);
  // Blocking (no event), all APs at once. TimeoutInMicroSeconds 60 s: an AP
  // that never returns ends the call with EFI_TIMEOUT (UEFI PI MP services)
  // and a refused line, instead of a hang.
  s = mp->StartupAllAPs(mp, &ApProcedure, FALSE, nullptr, 60000000, nullptr, nullptr);
  if (EFI_ERROR(s)) {
    Out(st, u"atomic16: refused: StartupAllAPs failed, status ");
    Out(st, static_cast<uint64_t>(s));
    Out(st, u"\r\n");
    return false;
  }
  return true;
}

#else  // __aarch64__

#define A16_SYSREG(name)                               \
  ({                                                   \
    uint64_t v_;                                       \
    __asm__ volatile("mrs %0, " #name : "=r"(v_));     \
    v_;                                                \
  })

constexpr uint32_t kMaxAps = 7;
constexpr uint64_t kApStack = 16384;
constexpr uint64_t kMpidrAff = 0xff00ffffffULL;  // Aff3 39:32, Aff2-0 23:0
// PSCI (Arm DEN0022) function IDs: VERSION and CPU_OFF are SMC32 calls,
// CPU_ON and AFFINITY_INFO SMC64 ones.
constexpr uint64_t kPsciVersion = 0x84000000;
constexpr uint64_t kPsciCpuOn = 0xC4000003;
constexpr uint64_t kPsciAffinityInfo = 0xC4000004;
// ACPI 6.x: FADT ARM_BOOT_ARCH (2 bytes at 129): bit 0 PSCI_COMPLIANT,
// bit 1 PSCI_USE_HVC. MADT GICC structure (type 0xB): Flags at +12 (bit 0
// Enabled), MPIDR at +68; length 76 (ACPI 5.1) or more.
constexpr uint32_t kFadtArmBootArch = 129;
constexpr uint8_t kMadtGicc = 0xB;
constexpr uint8_t kGiccMinLength = 76;

// What an AP reads with its MMU off (cleaned to the point of coherency).
// The offsets are used by Atomic16ApEntry below.
struct alignas(64) ApContext {
  uint64_t status;  // 0, 1 up, 2 done (stored by the AP with the MMU on)
  uint64_t sp;      // +8
  uint64_t mair;    // +16
  uint64_t tcr;     // +24
  uint64_t ttbr0;   // +32
  uint64_t sctlr;   // +40
  uint64_t cpacr;   // +48
  uint64_t fn;      // +56: ApProcedure
  uint64_t hvc;     // +64: 1 conduit HVC, 0 SMC
};
ApContext gAp[kMaxAps];
alignas(16) uint8_t gApStacks[kMaxAps][kApStack];
uint64_t gApMpidr[kMaxAps];
bool gHvc = true;

}  // namespace

extern "C" void Atomic16ApEntry();

// The AP's first instructions (PSCI CPU_ON entry; x0 = its ApContext). PSCI
// starts it at EL1 with the MMU and caches off. It takes the BSP's
// translation regime (MAIR, TCR, TTBR0, then SCTLR with M, C and I), so that
// every access of the test is to the BSP's Normal Write-Back map: the memory
// type under which an aligned LDP/STP of X registers is single-copy atomic
// with FEAT_LSE2 (Arm ARM B2.2.1.1). Then it runs the test on its own stack,
// marks itself done and calls CPU_OFF. Not at EL1: CPU_OFF without "up".
__asm__(
    ".text\n"
    ".balign 64\n"
    ".globl Atomic16ApEntry\n"
    "Atomic16ApEntry:\n"
    "  msr daifset, #0xf\n"
    "  mrs x1, CurrentEL\n"
    "  cmp x1, #4\n"
    "  b.ne 2f\n"
    "  ldr x1, [x0, #16]\n"
    "  msr mair_el1, x1\n"
    "  ldr x1, [x0, #24]\n"
    "  msr tcr_el1, x1\n"
    "  ldr x1, [x0, #32]\n"
    "  msr ttbr0_el1, x1\n"
    "  ldr x1, [x0, #48]\n"
    "  msr cpacr_el1, x1\n"
    "  isb\n"
    "  tlbi vmalle1\n"
    "  ic iallu\n"
    "  dsb nsh\n"
    "  isb\n"
    "  ldr x1, [x0, #40]\n"
    "  msr sctlr_el1, x1\n"
    "  isb\n"
    "  ldr x1, [x0, #8]\n"
    "  mov sp, x1\n"
    "  mov x19, x0\n"
    "  mov x1, #1\n"
    "  stlr x1, [x19]\n"
    "  mov x0, #0\n"
    "  ldr x1, [x19, #56]\n"
    "  blr x1\n"
    "  mov x1, #2\n"
    "  stlr x1, [x19]\n"
    "  dsb sy\n"
    "  mov x0, x19\n"
    "2:\n"
    "  ldr x1, [x0, #64]\n"
    "  movz x0, #0x0002\n"  // CPU_OFF 0x84000002
    "  movk x0, #0x8400, lsl #16\n"
    "  cbz x1, 3f\n"
    "  hvc #0\n"
    "  b 4f\n"
    "3:\n"
    "  smc #0\n"
    "4:\n"
    "  wfe\n"
    "  b 4b\n");

namespace {

// A PSCI call through the conduit the FADT names (SMC Calling Convention:
// x0-x3 in and out, x4-x17 may be corrupted).
int64_t Psci(uint64_t fn, uint64_t a1, uint64_t a2, uint64_t a3) {
  register uint64_t x0 __asm__("x0") = fn;
  register uint64_t x1 __asm__("x1") = a1;
  register uint64_t x2 __asm__("x2") = a2;
  register uint64_t x3 __asm__("x3") = a3;
  if (gHvc) {
    __asm__ volatile("hvc #0"
                     : "+r"(x0), "+r"(x1), "+r"(x2), "+r"(x3)
                     :
                     : "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
                       "x15", "x16", "x17", "memory");
  } else {
    __asm__ volatile("smc #0"
                     : "+r"(x0), "+r"(x1), "+r"(x2), "+r"(x3)
                     :
                     : "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
                       "x15", "x16", "x17", "memory");
  }
  return static_cast<int64_t>(x0);
}

void CleanToPoC(const void* p, uint64_t n) {
  // CTR_EL0.DminLine: log2 of the smallest data cache line, in words.
  uint64_t line = 4ULL << ((A16_SYSREG(ctr_el0) >> 16) & 0xF);
  uint64_t a = reinterpret_cast<uint64_t>(p) & ~(line - 1);
  for (uint64_t end = reinterpret_cast<uint64_t>(p) + n; a < end; a += line) {
    __asm__ volatile("dc cvac, %0" ::"r"(a) : "memory");
  }
  __asm__ volatile("dsb sy" ::: "memory");
}

uint64_t Now() {
  __asm__ volatile("isb" ::: "memory");
  return A16_SYSREG(cntpct_el0);
}

uint64_t Read64(const uint8_t* p) {
  uint64_t v = 0;
  for (int i = 7; i >= 0; --i) v = (v << 8) | p[i];
  return v;
}

// Waits up to 10 s for every started AP's status to reach want.
bool WaitStatus(EFI_SYSTEM_TABLE* st, uint32_t aps, uint64_t want, const char16_t* what) {
  uint64_t deadline = Now() + 10 * A16_SYSREG(cntfrq_el0);
  for (uint32_t i = 0; i < aps; ++i) {
    while (__atomic_load_n(&gAp[i].status, __ATOMIC_ACQUIRE) < want) {
      if (Now() > deadline) {
        Out(st, u"atomic16: refused: AP ");
        Out(st, gApMpidr[i]);
        Out(st, what);
        return false;
      }
      Relax();
    }
  }
  return true;
}

bool GuidIs(const EFI_GUID& a, const EFI_GUID& b) {
  const uint8_t* x = reinterpret_cast<const uint8_t*>(&a);
  const uint8_t* y = reinterpret_cast<const uint8_t*>(&b);
  for (int i = 0; i < 16; ++i) {
    if (x[i] != y[i]) return false;
  }
  return true;
}

// A64: the BSP starts the APs itself with PSCI CPU_ON (ArmVirtQemu has no EFI
// MP services) and then takes part as one more participant.
bool StartParticipants(EFI_SYSTEM_TABLE* st) {
  if (kCas && ((A16_SYSREG(id_aa64isar0_el1) >> 20) & 0xF) < 2) {
    Out(st, u"atomic16: refused: no FEAT_LSE (CASP)\r\n");
    return false;
  }
  EFI_GUID acpi20 = ACPI_20_TABLE_GUID;
  const XSDP* xsdp = nullptr;
  for (UINTN i = 0; i < st->NumberOfTableEntries; ++i) {
    if (GuidIs(st->ConfigurationTable[i].VendorGuid, acpi20)) {
      xsdp = static_cast<const XSDP*>(st->ConfigurationTable[i].VendorTable);
    }
  }
  if (xsdp == nullptr) {
    Out(st, u"atomic16: refused: no ACPI 2.0 tables\r\n");
    return false;
  }
  const uint8_t* xsdt = reinterpret_cast<const uint8_t*>(xsdp->xsdt);
  uint32_t xsdt_len = reinterpret_cast<const SDTHeader*>(xsdt)->length;
  const uint8_t* fadt = nullptr;
  const uint8_t* madt = nullptr;
  for (uint32_t o = sizeof(SDTHeader); o + 8 <= xsdt_len; o += 8) {
    const uint8_t* t = reinterpret_cast<const uint8_t*>(Read64(xsdt + o));
    const char* sig = reinterpret_cast<const char*>(t);
    if (FourCCMatch(sig, "FACP")) fadt = t;
    if (FourCCMatch(sig, "APIC")) madt = t;
  }
  if (fadt == nullptr || madt == nullptr) {
    Out(st, u"atomic16: refused: no FADT or MADT\r\n");
    return false;
  }
  if (reinterpret_cast<const SDTHeader*>(fadt)->length < kFadtArmBootArch + 2) {
    Out(st, u"atomic16: refused: FADT too short for ARM_BOOT_ARCH\r\n");
    return false;
  }
  uint16_t boot_arch = static_cast<uint16_t>(fadt[kFadtArmBootArch] |
                                             (fadt[kFadtArmBootArch + 1] << 8));
  if ((boot_arch & 1) == 0) {
    Out(st, u"atomic16: refused: firmware reports no PSCI\r\n");
    return false;
  }
  gHvc = (boot_arch & 2) != 0;
  // PSCI_VERSION is an SMC32 call: the result is W0.
  int32_t version = static_cast<int32_t>(Psci(kPsciVersion, 0, 0, 0));
  if (version < 0x2) {
    Out(st, u"atomic16: refused: PSCI version below 0.2, ");
    Out(st, static_cast<uint64_t>(static_cast<int64_t>(version)));
    Out(st, u"\r\n");
    return false;
  }
  uint64_t self = A16_SYSREG(mpidr_el1) & kMpidrAff;
  uint32_t madt_len = reinterpret_cast<const SDTHeader*>(madt)->length;
  uint32_t aps = 0;
  for (uint32_t o = sizeof(SDTHeader) + 8; o + 2 <= madt_len && madt[o + 1] != 0;
       o += madt[o + 1]) {
    if (o + madt[o + 1] > madt_len) break;
    if (madt[o] != kMadtGicc || madt[o + 1] < kGiccMinLength) continue;
    uint32_t flags = static_cast<uint32_t>(madt[o + 12] | (madt[o + 13] << 8) |
                                           (madt[o + 14] << 16) |
                                           (static_cast<uint32_t>(madt[o + 15]) << 24));
    uint64_t mpidr = Read64(madt + o + 68) & kMpidrAff;
    if ((flags & 1) == 0 || mpidr == self || aps == kMaxAps) continue;
    gApMpidr[aps++] = mpidr;
  }
  if (aps < 2 || aps + 1 < kWriters + 1) {
    Out(st, u"atomic16: refused: too few APs, ");
    Out(st, static_cast<uint64_t>(aps));
    Out(st, u"\r\n");
    return false;
  }
  gParticipants = aps + 1;
  for (uint32_t i = 0; i < aps; ++i) {
    ApContext& c = gAp[i];
    c.status = 0;
    c.sp = reinterpret_cast<uint64_t>(&gApStacks[i][kApStack]);
    c.mair = A16_SYSREG(mair_el1);
    c.tcr = A16_SYSREG(tcr_el1);
    c.ttbr0 = A16_SYSREG(ttbr0_el1);
    c.sctlr = A16_SYSREG(sctlr_el1);
    c.cpacr = A16_SYSREG(cpacr_el1);
    c.fn = reinterpret_cast<uint64_t>(&ApProcedure);
    c.hvc = gHvc ? 1 : 0;
  }
  // The APs read their contexts and their first instructions with the MMU
  // off. UEFI on ArmVirtQemu maps VA = PA, so the addresses are physical.
  CleanToPoC(gAp, sizeof(gAp));
  CleanToPoC(reinterpret_cast<const void*>(&Atomic16ApEntry), 256);
  for (uint32_t i = 0; i < aps; ++i) {
    int64_t r = Psci(kPsciCpuOn, gApMpidr[i], reinterpret_cast<uint64_t>(&Atomic16ApEntry),
                     reinterpret_cast<uint64_t>(&gAp[i]));
    if (r != 0) {
      Out(st, u"atomic16: refused: CPU_ON ");
      Out(st, gApMpidr[i]);
      Out(st, u" returned ");
      Out(st, static_cast<uint64_t>(r));
      Out(st, u"\r\n");
      return false;
    }
  }
  if (!WaitStatus(st, aps, 1, u" did not start\r\n")) return false;
  ApProcedure(nullptr);  // the BSP takes part
  if (!WaitStatus(st, aps, 2, u" did not finish\r\n")) return false;
  // AFFINITY_INFO(mpidr, level 0) is 1 (OFF) once CPU_OFF has completed.
  uint64_t deadline = Now() + 10 * A16_SYSREG(cntfrq_el0);
  for (uint32_t i = 0; i < aps; ++i) {
    while (Psci(kPsciAffinityInfo, gApMpidr[i], 0, 0) != 1) {
      if (Now() > deadline) {
        Out(st, u"atomic16: refused: AP ");
        Out(st, gApMpidr[i]);
        Out(st, u" did not turn off\r\n");
        return false;
      }
    }
  }
  return true;
}

#endif

}  // namespace

bool Atomic16SelfTest(EFI_SYSTEM_TABLE* st) {
  if (!StartParticipants(st)) return false;
  uint64_t readers = __atomic_load_n(&gReaders, __ATOMIC_ACQUIRE);
  uint64_t loads = __atomic_load_n(&gLoads, __ATOMIC_ACQUIRE);
  uint64_t torn = __atomic_load_n(&gTorn, __ATOMIC_ACQUIRE);
  uint64_t minchanges = __atomic_load_n(&gMinChanges, __ATOMIC_ACQUIRE);
  uint64_t wins = __atomic_load_n(&gCasWins, __ATOMIC_ACQUIRE);
  uint64_t losses = __atomic_load_n(&gCasLosses, __ATOMIC_ACQUIRE);
  uint64_t castorn = __atomic_load_n(&gCasTorn, __ATOMIC_ACQUIRE);
  uint64_t expected_readers = gParticipants - kWriters;
  // Mode 1: every win flipped the cell once, starting from (A, A).
  uint64_t final_want = (wins & 1) ? kPatternB : kPatternA;
  bool final_ok = !kCas || (gCell[0] == final_want && gCell[1] == final_want);
  if (torn > 0 || castorn > 0) {
    Out(st, u"atomic16: TORN ");
    Out(st, torn + castorn);
    Out(st, u" of ");
    Out(st, loads);
    Out(st, u" loads, first ");
    Out(st, gFirstTorn[0]);
    Out(st, u" ");
    Out(st, gFirstTorn[1]);
    Out(st, u", readers ");
    Out(st, readers);
    Out(st, u"\r\n");
    return false;
  }
  if (readers != expected_readers) {
    Out(st, u"atomic16: wrong reader count, ");
    Out(st, readers);
    Out(st, u" of ");
    Out(st, expected_readers);
    Out(st, u"\r\n");
    return false;
  }
  if (minchanges < kMinChanges) {
    Out(st, u"atomic16: too little overlap, min changes ");
    Out(st, minchanges);
    Out(st, u"\r\n");
    return false;
  }
  if (!final_ok) {
    Out(st, u"atomic16: cas WRONG final value ");
    Out(st, gCell[0]);
    Out(st, u" ");
    Out(st, gCell[1]);
    Out(st, u" after ");
    Out(st, wins);
    Out(st, u" wins\r\n");
    return false;
  }
  if (kCas && (losses < kMinCasLosses || wins + losses != kWriters * kCasOps)) {
    Out(st, u"atomic16: cas too little contention, ");
    Out(st, wins);
    Out(st, u" wins, ");
    Out(st, losses);
    Out(st, u" losses\r\n");
    return false;
  }
  Out(st, kCas ? u"atomic16: cas ok " : u"atomic16: ok ");
  Out(st, loads);
  Out(st, u" loads, ");
  Out(st, minchanges);
  Out(st, u" min changes, 0 torn, ");
  Out(st, readers);
  if (kCas) {
    Out(st, u" readers, ");
    Out(st, wins);
    Out(st, u" wins, ");
    Out(st, losses);
    Out(st, u" losses\r\n");
  } else {
    Out(st, u" readers\r\n");
  }
  return true;
}
