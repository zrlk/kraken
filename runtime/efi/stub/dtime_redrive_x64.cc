/*
 * Kraken EFI stub, x86-64: DTIME_REDRIVE (build.sh; with DRIVE_TIMING; a
 * diagnostic image; its times are those of DRIVE_TIMING, these
 * lines only say where the drives went). Per CPU, with interrupts masked
 * (the hooks run in the interrupt path and in Resume), printed by
 * DtReport at the unit's end after the other CPUs stopped:
 *
 * - The kind of the stop a drive armed: a call's return address (one stop,
 *   the 5 bytes before it a direct call, E8 rel32, whose target lies in the
 *   unit: the only call form SccGcSelfCheck admits at a call key,
 *   gctab_x64.h), morestack's ms_ret, or another block entry. Taken for
 *   the decision's stops (DriveStart, "first stop") and for every
 *   re-drive's (DriveContinue). Limits: a block entry that directly follows
 *   a call (a fall-through or jump target there) or whose 5th byte back is
 *   an E8 inside another instruction counts as a call's return address.
 * - The function the pc was in at a re-drive: coldSum, warmIn, work or
 *   other, by the unit's symbols, which build.sh reads from RAW_UNIT (nm)
 *   and passes as offsets (KRAKEN_DTR_FN_*); "fn none" when it has none.
 * - Chain lengths: re-drives per drive that reached its stop or a re-drive
 *   save (DtSwitch's two completions).
 * - Per CPU: the unit threads seen there (no thread migrates), each cold
 *   if an interrupt, a decision or a re-drive found it in coldSum, warm if
 *   in warmIn and never in coldSum, else other (a thread alone on its CPU
 *   with no interrupt there is never seen in either: it takes no decision
 *   and is not driven); its drives, re-driven drives and
 *   re-drives; APERF/MPERF (IA32_APERF E8H, IA32_MPERF E7H; CPUID.06H:
 *   ECX[0]) from its first switch in to its last.
 * - The SMI counter (MSR_SMI_COUNT, 34H; model-specific): read only on a
 *   GenuineIntel family 6 CPU and with #GP caught (db_selftest.asm's
 *   DbSafeRdmsr and DbGpEntry), on the boot CPU at its first switch in and
 *   at the report; "smi no" otherwise.
 * - A self-check of the stop kinds at the report: every byte offset of the
 *   three functions' ranges looked up as a pc (SccNextSafePoints, the
 *   drive's lookup without the frame) and its stops classified as above.
 *   It does not depend on where interrupts land (under an emulator nearly
 *   every decision finds its thread at a safe point already, so drives
 *   rarely arm a call's return address there); a unit with symbols must
 *   show some call's return address.
 * DTIME_PLACE (build.sh; a test image): the unit's own spawns (a unit
 * thread spawning) are placed by their order, not by the idle scan: in
 * dtime's spawnAll the k-th spawn (from 0) is warm for even k and cold for
 * odd k (main passes t = 1 first, then 1 - t; work: cold iff k = 0), so
 * odd spawns go to CPU 1 and even ones alternate over CPUs 2 and 3: the
 * cold threads together on one CPU, the warm ones on the others, main on
 * the boot CPU. Needs 4 CPUs or more (else the scan places them as
 * always); printed as "dtime: place ...".
 * DTIME_REDRIVE_NEG=no_kind, a negative control: every stop counts as
 * another block entry, so qemu_smoke.py --dtime-redrive must FAIL.
 */
#include "debug.h"
#include "gctab_x64.h"
#include "runtime_x64.h"
#include "thread_x64.h"
#include "x64.h"

#if defined(KRAKEN_DRIVE_TIMING) && KRAKEN_DRIVE_TIMING && defined(KRAKEN_DTIME_REDRIVE) && KRAKEN_DTIME_REDRIVE
extern Cpu gCpus[kMaxCpus];                 // stub_x64.cc
extern "C" uint32_t gCpuCount;              // stub_x64.cc
extern InterruptDescriptor64* gLongModeIDT; // stub_x64.cc
extern "C" {
extern volatile uint64_t gDbGpHit;          // db_selftest.asm
uint64_t DbSafeRdmsr(uint32_t msr);
void DbGpEntry();
}

#ifndef KRAKEN_DTR_FN_ENTRY  // no unit symbols (build.sh): every pc is "other"
#define KRAKEN_DTR_FN 0
#define KRAKEN_DTR_FN_ENTRY 0
#define KRAKEN_DTR_FN_COLD_LO 0
#define KRAKEN_DTR_FN_COLD_HI 0
#define KRAKEN_DTR_FN_WARM_LO 0
#define KRAKEN_DTR_FN_WARM_HI 0
#define KRAKEN_DTR_FN_WORK_LO 0
#define KRAKEN_DTR_FN_WORK_HI 0
#else
#define KRAKEN_DTR_FN 1
#endif

namespace {
constexpr uint32_t kDtrCpus = 8, kSeen = 16, kChains = 6;
enum Fn : uint32_t { kCold, kWarm, kWork, kOtherFn, kFns };
enum StopKind : uint32_t { kBlock, kCallRet, kMsRet, kNoStop, kKinds };  // kNoStop: a re-drive that armed nothing
const char* const kFnName[kFns] = {"coldSum", "warmIn", "work", "other"};

struct alignas(64) DtrCpu {
  uint32_t first;  // the current decision's first-stop kind
  uint32_t cur;    // the running thread's seen slot, or kSeen
  uint64_t drives, redriven, redrives, saves;
  uint64_t first_all[kKinds], first_re[kKinds];
  uint64_t re_kind[kFns][kKinds];
  uint64_t chain[kChains];
  SccTcb* seen[kSeen];
  uint32_t seen_fn[kSeen];
  uint32_t nseen;
  uint64_t seen_over;
  uint32_t freq;  // 1: aperf0/mperf0 taken
  uint64_t aperf0, mperf0, aperf1, mperf1;
};
DtrCpu gDtr[kDtrCpus];
uint64_t gDtrSkipped;            // hook calls on CPUs past kDtrCpus (counted loosely)
uint64_t gDtrMsRet;              // morestack's ms_ret in the unit (0: none or not read yet)
uint32_t gDtrMsRead;             // ms_ret read (every CPU writes the same value)
uint32_t gDtrFreq = 2;           // APERF/MPERF: 2 not asked yet, 1 yes, 0 no
uint32_t gDtrSmi;                // 1: the boot CPU's first read is in smi0
uint32_t gDtrSmi0;

DtrCpu* Dr(const Cpu& c) {
  if (c.index < kDtrCpus) return &gDtr[c.index];
  ++gDtrSkipped;
  return nullptr;
}

uint32_t FnOf(uint64_t pc) {
  if (!KRAKEN_DTR_FN || gRawUnitCode.desc == nullptr) return kOtherFn;
  const uint64_t base = gRawUnitCode.entry - KRAKEN_DTR_FN_ENTRY;
  if (pc < base) return kOtherFn;
  const uint64_t off = pc - base;
  if (off >= KRAKEN_DTR_FN_COLD_LO && off < KRAKEN_DTR_FN_COLD_HI) return kCold;
  if (off >= KRAKEN_DTR_FN_WARM_LO && off < KRAKEN_DTR_FN_WARM_HI) return kWarm;
  if (off >= KRAKEN_DTR_FN_WORK_LO && off < KRAKEN_DTR_FN_WORK_HI) return kWork;
  return kOtherFn;
}

uint32_t KindOf(const uint64_t* out, int n) {
#if defined(KRAKEN_DTIME_REDRIVE_NEG) && KRAKEN_DTIME_REDRIVE_NEG == 1
  (void)out;
  (void)gDtrMsRet;
  (void)gDtrMsRead;
  return n > 0 ? kBlock : kNoStop;  // no_kind
#else
  if (n <= 0) return kNoStop;
  if (n != 1) return kBlock;  // two successors: a branch's block entries
  if (gDtrMsRead == 0) {
    SccGcUnit u;
    gDtrMsRet = SccGcFindUnit(gRawUnitCode.entry, &u) >= 0 ? u.ms_ret : 0;
    gDtrMsRead = 1;
  }
  const uint64_t s = out[0];
  if (gDtrMsRet != 0 && s == gDtrMsRet) return kMsRet;
  const uint64_t lo = gRawUnitCode.code_lo, hi = gRawUnitCode.code_hi;
  if (s < lo + 5 || s > hi) return kBlock;
  const uint8_t* p = reinterpret_cast<const uint8_t*>(s - 5);
  if (p[0] != 0xE8) return kBlock;
  int32_t rel;
  __builtin_memcpy(&rel, p + 1, 4);
  const uint64_t target = s + static_cast<uint64_t>(static_cast<int64_t>(rel));
  return target >= lo && target < hi ? kCallRet : kBlock;
#endif
}

void Mark(DtrCpu* d, uint64_t pc) {
  if (d->cur < kSeen) d->seen_fn[d->cur] |= 1u << FnOf(pc);
}

bool FreqOk() {
  if (gDtrFreq == 2) {
    uint32_t a = 0, b = 0, c = 0, dx = 0;
    __cpuid(0, a, b, c, dx);
    uint32_t f = 0;
    if (a >= 6) {
      __cpuid(6, a, b, c, dx);
      f = c & 1;
    }
    gDtrFreq = f;
  }
  return gDtrFreq == 1;
}

// GenuineIntel family 6 (the CPUs whose SDM lists MSR_SMI_COUNT), then the
// read with vector 13 pointed at DbGpEntry; false when absent or faulted.
bool SmiRead(uint32_t* v) {
  uint32_t a = 0, b = 0, c = 0, dx = 0;
  __cpuid(0, a, b, c, dx);
  if (b != 0x756e6547 || dx != 0x49656e69 || c != 0x6c65746e) return false;  // "GenuineIntel"
  __cpuid(1, a, b, c, dx);
  if (((a >> 8) & 0xf) != 6) return false;
  InterruptDescriptor64 saved = gLongModeIDT[13];
  const uint64_t h = reinterpret_cast<uint64_t>(&DbGpEntry);
  InterruptDescriptor64& g = gLongModeIDT[13];
  g.offset_1 = h & 0xffff;
  g.offset_2 = (h >> 16) & 0xffff;
  g.offset_3 = static_cast<uint32_t>(h >> 32);
  const uint64_t x = DbSafeRdmsr(0x34);
  gLongModeIDT[13] = saved;
  if (gDbGpHit != 0) return false;
  *v = static_cast<uint32_t>(x);
  return true;
}

uint32_t ChainBin(uint64_t k) {
  return k <= 3 ? static_cast<uint32_t>(k - 1) : k < 8 ? 3 : k < 16 ? 4 : 5;
}

void Show(const char* name, uint64_t v) {
  DisplayString(name);
  DisplayUint64(v);
}
}  // namespace

void DtrDecide(Cpu& c, uint64_t pc, const uint64_t* out, int n) {
  DtrCpu* d = Dr(c);
  if (d == nullptr || c.current == nullptr || c.current->kernel_code != 0) return;
  if (n > 0) d->first = KindOf(out, n);
  Mark(d, pc);
}

void DtrRedrive(Cpu& c, uint64_t pc, const uint64_t* out, int n) {
  DtrCpu* d = Dr(c);
  if (d == nullptr) return;
  ++d->re_kind[FnOf(pc)][KindOf(out, n)];
  Mark(d, pc);
}

void DtrTick(Cpu& c, uint64_t pc) {
  if (DtrCpu* d = Dr(c)) Mark(d, pc);
}

#if defined(KRAKEN_DTIME_PLACE) && KRAKEN_DTIME_PLACE
uint64_t gDtrPlaced[4];  // spawns placed per CPU 0..3 (by the spawning CPU, main's; counted loosely)
uint64_t gDtrSpawnN;     // the unit's spawns seen

uint32_t DtrPlace(Cpu& c) {
  if (gCpuCount < 4 || c.current == nullptr || c.current->kernel_code != 0) return ~0u;
  const uint64_t k = gDtrSpawnN++;
  const uint32_t to = (k & 1) != 0 ? 1u : 2u + static_cast<uint32_t>((k >> 1) & 1);
  ++gDtrPlaced[to];
  return to;
}
#endif

void DtrChain(Cpu& c, uint64_t k, bool save) {
  DtrCpu* d = Dr(c);
  if (d == nullptr) return;
  ++d->drives;
  ++d->first_all[d->first];
  if (save) ++d->saves;
  if (k != 0) {
    ++d->redriven;
    d->redrives += k;
    ++d->first_re[d->first];
    ++d->chain[ChainBin(k)];
  }
}

void DtrSeen(Cpu& c, SccTcb* t) {
  DtrCpu* d = Dr(c);
  if (d == nullptr) return;
  if (FreqOk()) {
    const uint64_t a = rdmsr(0xe8), m = rdmsr(0xe7);
    if (d->freq == 0) {
      d->aperf0 = a;
      d->mperf0 = m;
      d->freq = 1;
    }
    d->aperf1 = a;
    d->mperf1 = m;
  }
  if (c.index == 0 && gDtrSmi == 0) gDtrSmi = SmiRead(&gDtrSmi0) ? 1 : 3;
  d->cur = kSeen;
  if (t == nullptr || t->kernel_code != 0) return;
  for (uint32_t i = 0; i < d->nseen; ++i) {
    if (d->seen[i] == t) {
      d->cur = i;
      return;
    }
  }
  if (d->nseen < kSeen) {
    d->seen[d->nseen] = t;
    d->seen_fn[d->nseen] = 0;
    d->cur = d->nseen++;
  } else {
    ++d->seen_over;
  }
}

void DtrReport() {
  uint64_t sc[kKinds] = {}, scn = 0;
  if (KRAKEN_DTR_FN && gRawUnitCode.desc != nullptr) {
    const uint64_t base = gRawUnitCode.entry - KRAKEN_DTR_FN_ENTRY;
    const uint64_t r[3][2] = {{KRAKEN_DTR_FN_COLD_LO, KRAKEN_DTR_FN_COLD_HI},
                              {KRAKEN_DTR_FN_WARM_LO, KRAKEN_DTR_FN_WARM_HI},
                              {KRAKEN_DTR_FN_WORK_LO, KRAKEN_DTR_FN_WORK_HI}};
    for (uint32_t i = 0; i < 3; ++i) {
      for (uint64_t off = r[i][0]; off < r[i][1]; ++off) {
        uint64_t out[2] = {0, 0};
        const int n = SccNextSafePoints(base + off, out, 2);
        ++sc[KindOf(out, n == 1 && out[0] == base + off ? 0 : n)];  // at a safe point: no stop armed
        ++scn;
      }
    }
  }
  const uint32_t ncpu = gCpuCount, rec = ncpu < kDtrCpus ? ncpu : kDtrCpus;
  uint64_t drives = 0, redriven = 0, redrives = 0, saves = 0, fa[kKinds] = {}, fr[kKinds] = {};
  uint64_t rk[kFns][kKinds] = {}, ch[kChains] = {}, all_redrives = 0;
  for (uint32_t j = 0; j < ncpu; ++j) all_redrives += gCpus[j].drive_redrives;
  for (uint32_t j = 0; j < rec; ++j) {
    const DtrCpu& d = gDtr[j];
    drives += d.drives;
    redriven += d.redriven;
    redrives += d.redrives;
    saves += d.saves;
    for (uint32_t k = 0; k < kKinds; ++k) {
      fa[k] += d.first_all[k];
      fr[k] += d.first_re[k];
      for (uint32_t f = 0; f < kFns; ++f) rk[f][k] += d.re_kind[f][k];
    }
    for (uint32_t k = 0; k < kChains; ++k) ch[k] += d.chain[k];
  }
  Show("dtime: redrive first stops: drives ", drives);
  Show(" (call-ret ", fa[kCallRet]);
  Show(", ms-ret ", fa[kMsRet]);
  Show(", block ", fa[kBlock]);
  Show("), re-driven ", redriven);
  Show(" (call-ret ", fr[kCallRet]);
  Show(", ms-ret ", fr[kMsRet]);
  Show(", block ", fr[kBlock]);
  Show("), re-drive saves ", saves);
  DisplayString(KRAKEN_DTR_FN ? ", fn yes" : ", fn none");
  DisplayString(
#if defined(KRAKEN_DTIME_REDRIVE_NEG) && KRAKEN_DTIME_REDRIVE_NEG == 1
      ", neg no_kind"
#else
      ""
#endif
  );
  DisplayString("\n");
  DisplayString("dtime: redrive kinds (call-ret/ms-ret/block/none):");
  for (uint32_t f = 0; f < kFns; ++f) {
    DisplayString(f == 0 ? " " : ", ");
    DisplayString(kFnName[f]);
    Show(" ", rk[f][kCallRet]);
    Show("/", rk[f][kMsRet]);
    Show("/", rk[f][kBlock]);
    Show("/", rk[f][kNoStop]);
  }
  Show("; re-drives on every CPU ", all_redrives);
  DisplayString("\n");
  static const char* const kBin[kChains] = {"1 ", ", 2 ", ", 3 ", ", 4-7 ", ", 8-15 ", ", 16+ "};
  DisplayString("dtime: chain lengths: ");
  for (uint32_t k = 0; k < kChains; ++k) Show(kBin[k], ch[k]);
  Show("; re-drives in them ", redrives);
  DisplayString("\n");
  for (uint32_t j = 0; j < rec; ++j) {
    const DtrCpu& d = gDtr[j];
    uint64_t cold = 0, warm = 0, other = 0;
    for (uint32_t i = 0; i < d.nseen; ++i) {
      const uint32_t m = d.seen_fn[i];
      if (m & (1u << kCold)) ++cold;
      else if (m & (1u << kWarm)) ++warm;
      else ++other;
    }
    Show("dtime: cpu ", j);
    Show(": threads cold ", cold);
    Show(", warm ", warm);
    Show(", other ", other);
    Show(", over ", d.seen_over);
    Show("; drives ", d.drives);
    Show(", re-driven ", d.redriven);
    Show(", re-drives ", d.redrives);
    if (d.freq != 0) {
      Show("; aperf ", d.aperf1 - d.aperf0);
      Show(", mperf ", d.mperf1 - d.mperf0);
    } else {
      DisplayString("; aperf no");
    }
    DisplayString("\n");
  }
  Show("dtime: redrive self-check: pcs ", scn);
  Show(", call-ret ", sc[kCallRet]);
  Show(", ms-ret ", sc[kMsRet]);
  Show(", block ", sc[kBlock]);
  Show(", none ", sc[kNoStop]);
  DisplayString("\n");
  DisplayString(gDtrFreq == 1 ? "dtime: freq aperf yes" : "dtime: freq aperf no");
  uint32_t smi1 = 0;
  if (gDtrSmi == 1 && SmiRead(&smi1)) {
    Show(", smi delta ", static_cast<uint32_t>(smi1 - gDtrSmi0));
  } else {
    DisplayString(", smi no");
  }
  Show(", skipped hooks ", gDtrSkipped);
  DisplayString("\n");
#if defined(KRAKEN_DTIME_PLACE) && KRAKEN_DTIME_PLACE
  Show("dtime: place spawns ", gDtrSpawnN);
  Show(", cpu 1 ", gDtrPlaced[1]);
  Show(", cpu 2 ", gDtrPlaced[2]);
  Show(", cpu 3 ", gDtrPlaced[3]);
  DisplayString("\n");
#endif
}
#endif  // KRAKEN_DTIME_REDRIVE
