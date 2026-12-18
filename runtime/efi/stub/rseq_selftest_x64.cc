/*
 * Kraken EFI stub, x86-64: the restartable sequences' self-test
 * (RSEQ_SELFTEST=1, build.sh; rseq_selftest_x64.h): the rewind's rows a-e
 * and the loader's refusals, on hand-built windows in the x64 shape the
 * compiler's checker admits (rseq_selftest.asm; scc does not emit one yet).
 *
 * The rows, in order, each "rseq: selftest: <what>: ok" or FAILED:
 * - layout: every offset the assembler uses (entry.asm gRseqAsmOffsets,
 *   ord_x64.asm gRseqFbActOrd) equals offsetof, the moved drive block
 *   included (1024, DRIVE_POLICY images), and the rseq lines sit at 896;
 * - the loader's refusals (RseqCheck on tables built here): unsorted,
 *   overlapping, restart not before start, fail inside [R, C], an address
 *   outside the text, more than kMaxRseq entries, an allocation block (not
 *   before RS-1), an unknown kind; the version rule (2, or 3 in this
 *   image only);
 * - the install: the test's table (66 windows: 64 in RseqWinLoop, then
 *   RseqIntRow's Y and X) passes RseqCheck and RseqInstall sets gRseqN,
 *   gRseqLo, gRseqHi;
 * - the INT rows (interrupts masked; kRseqTestIntVector): X, an interrupt
 *   whose return rip is inside [S, C), is rewound to R at each pass; Y, an
 *   interrupt whose return rip is C, is not;
 * - st_a, the storm: two window threads, both on CPU 1, run kStIters
 *   iterations of the 64 windows each over the seqlock word W and its cell;
 *   B (CPU 2) writes the cell under W (RseqWriteBurst: W odd, the cell,
 *   W even) and sends CPU 1 a wake IPI after every burst; CPU 1's slice
 *   timer preempts the one for the other. Checks (a) rewinds > 0; (b) no
 *   kSavedPreempted save inside a window's [S, C) (KRAKEN_RSEQ_TEST_PREEMPTED),
 *   with saves > 0; (c) no handler runs while the interrupted rip is inside
 *   [S, C) (KRAKEN_RSEQ_TEST_IRQ), with CPU 1's interrupts > 0; (d) no torn
 *   read: every commit with P even read D = ~P, B's f(P); (e) both window
 *   threads finish, with commits > 0, and the rewind/commit ratio printed;
 * - (d'): entry.asm's log (gRseqTestLog, every rewind): no rewind whose new
 *   rip is not its window's R, and every (rip before, rip after) pair in
 *   the rings agrees with this file's own bisect.
 * The negative controls (RSEQ_NEG, build.sh) each fail theirs: no_rewind
 * (b) and (c); restart_at_start (b) (the rewound rip is S, inside [S, C),
 * so a preemption that lands in a window saves it there; and (d')); late
 * (c) only; commit_incl the Y row. qemu_smoke.py --rseq-test checks which.
 */
#include "rseq_selftest_x64.h"

#include <stddef.h>  // offsetof

#include "debug.h"
#include "irq_x64.h"      // gIrqVectors
#include "ord_x64.h"      // OrdLoad64, OrdStore64, Xadd64, IrqSaveCli, IrqRestore
#include "rseq_x64.h"     // RseqCheck, RseqInstall, gRseqTab
#include "runtime_x64.h"  // KRAKEN_DRIVE_ACTIVE_OFF, gKabi
#include "thread_x64.h"   // TestThreadOn, SendIpi, KernelSpawn
#include "x64.h"

#if !defined(KRAKEN_RSEQ_SELFTEST) || !KRAKEN_RSEQ_SELFTEST
#error "build with runtime/efi/build.sh RSEQ_SELFTEST=1"
#endif

extern uint64_t gTicksPerSecond;   // stub_x64.cc (CalibrateTicks)
extern Cpu gCpus[kMaxCpus];        // stub_x64.cc
extern "C" uint32_t gCpuCount;     // stub_x64.cc: the CPUs started
[[noreturn]] KRAKEN_SCC_ABI void TestThreadEntry(uint64_t job);  // thread_x64.cc (KRAKEN_SMP_TEST_JOBS)

// rseq_selftest.asm (Microsoft convention).
extern "C" {
extern const uint64_t gRseqTestTab[];
extern const char gRseqTestBlk[], gRseqTestBlkEnd[];
void RseqWinLoop(uint64_t* w, uint64_t* b, uint64_t iterations, uint64_t* counts);
uint64_t RseqIntRow(uint64_t which);
uint64_t RseqWriteBurst(uint64_t* w, uint64_t* b, uint64_t s, uint64_t n);
// entry.asm and ord_x64.asm, RSEQ_SELFTEST only.
extern const uint64_t gRseqAsmOffsets[21];
extern const uint64_t gRseqFbActOrd;
extern uint64_t gRseqTestLog[];  // kLogCpus blocks of kLogWords
}

namespace {

constexpr uint32_t kLogCpus = 8;       // entry.asm RSEQ_TEST_CPUS
constexpr uint64_t kLogWords = 256;    // 2048 bytes per CPU
constexpr uint64_t kLogRing = 64;
constexpr uint64_t kTestWindows = 66;  // rseq_selftest.asm: 64 + X + Y
constexpr uint64_t kStIters = 1024;    // per thread: 1024 x 64 windows (10^7 on hardware; scaled for TCG)
constexpr uint64_t kStBoundMs = 20000; // st_a's bound (TSC), then FAILED, never a hang
constexpr uint64_t kBurst = 64;        // B's writes between two looks at the TSC
// B's wake IPIs to A's CPU, one per kIpiUs of TSC at most. Under TCG an
// entry costs hundreds of guest instructions, so an IPI after every burst
// keeps CPU 1 in its interrupt path and starves A (no progress, nothing
// about windows learnt); the slice timer comes on top.
constexpr uint64_t kIpiUs = 200;
constexpr uint32_t kCpuA = 1, kCpuB = 2;

#if defined(KRAKEN_RSEQ_NEG_NO_REWIND)
constexpr const char* kNeg = "no_rewind";
#elif defined(KRAKEN_RSEQ_NEG_RESTART_AT_START)
constexpr const char* kNeg = "restart_at_start";
#elif defined(KRAKEN_RSEQ_NEG_LATE)
constexpr const char* kNeg = "late";
#elif defined(KRAKEN_RSEQ_NEG_COMMIT_INCL)
constexpr const char* kNeg = "commit_incl";
#elif defined(KRAKEN_RSEQ_NEG_NO_FALLBACK)
constexpr const char* kNeg = "no_fallback";
#elif defined(KRAKEN_RSEQ_NEG_FB_NO_RESTORE)
constexpr const char* kNeg = "fb_no_restore";
#elif defined(KRAKEN_RSEQ_NEG_FB_TIMER_32)
constexpr const char* kNeg = "fb_timer_32";
#elif defined(KRAKEN_RSEQ_NEG_FB_ARM_THROUGH)
constexpr const char* kNeg = "fb_arm_through";
#elif defined(KRAKEN_RSEQ_NEG_FB_KICK_LOST)
constexpr const char* kNeg = "fb_kick_lost";
#elif defined(KRAKEN_RSEQ_NEG_FB_WRONG_THREAD)
constexpr const char* kNeg = "fb_wrong_thread";
#elif defined(KRAKEN_RSEQ_NEG_DRIVE_STEP_WINDOW)
constexpr const char* kNeg = "drive_step_window";
#else
constexpr const char* kNeg = "none";
#endif

// The hooks' counts, per CPU, written by that CPU with interrupts masked,
// read by the main thread after the storm's threads ended.
struct alignas(64) HookCounts {
  uint64_t saves;        // kSavedPreempted saves
  uint64_t saves_open;   // ... with rip in a window's [S, C): (b)
  uint64_t saves_at_r;   // ... with rip at a window's R (rewound, then preempted)
  uint64_t irqs;         // InterruptStub entries
  uint64_t irqs_open;    // ... with the interrupted rip in a window's [S, C): (c)
  uint64_t int_taken;    // the test vector's
};
HookCounts gHook[kLogCpus];

// The seqlock word and its cell (rseq_selftest.asm: W, and B + 8), each on
// its own line; f(P) = ~P, so the cell starts at ~0 with W = 0.
alignas(64) uint64_t gW = 0;
alignas(64) uint64_t gCell[8] = {0, ~uint64_t{0}};
// RseqWinLoop's counts, one line per window thread: commits with D = ~P,
// fails, torn reads, commits with P odd.
alignas(64) uint64_t gCounts[2][8];
uint64_t gDone = 0, gStop = 0, gWriterDone = 0, gWriterIpis = 0;
uint64_t gA1Tcb = 0, gGo = 0, gStarted = 0;  // the first's TCB; the second has started; RunWindows entered

uint64_t gFailures = 0;
void Check(bool ok, const char* what) {
  DisplayString("rseq: selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}

void Show(const char* what, uint64_t v) {
  DisplayString("rseq: selftest: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(v);
  DisplayString("\n");
}

uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }

bool Contains(const char* s, const char* key) {
  if (s == nullptr) return false;
  for (; *s != 0; ++s) {
    uint64_t k = 0;
    while (key[k] != 0 && s[k] == key[k]) ++k;
    if (key[k] == 0) return true;
  }
  return false;
}

// The installed window whose restart is the last at or below rip (this
// file's own bisect, not entry.asm's), or -1.
int64_t Floor(uint64_t rip) {
  const uint64_t n = OrdLoad64(&gRseqN);
  if (n == 0 || rip < gRseqTab.restart[0]) return -1;
  uint64_t lo = 0, hi = n;
  while (hi - lo > 1) {
    const uint64_t mid = (lo + hi) / 2;
    if (gRseqTab.restart[mid] <= rip) {
      lo = mid;
    } else {
      hi = mid;
    }
  }
  return static_cast<int64_t>(lo);
}

// The window whose [start, commit) holds rip, or -1.
int64_t OpenAt(uint64_t rip) {
  const int64_t i = Floor(rip);
  if (i < 0 || rip < gRseqTab.start[i] || rip >= gRseqTab.commit[i]) return -1;
  return i;
}

uint64_t* LogOf(uint32_t cpu) { return gRseqTestLog + cpu * kLogWords; }

void LayoutRow() {
  const uint64_t want[21] = {
      offsetof(Cpu, rseq_fb_r), offsetof(Cpu, rseq_fb_c), offsetof(Cpu, rseq_fb_n),
      offsetof(Cpu, rseq_fb_due), offsetof(Cpu, rseq_fb_t), offsetof(Cpu, rseq_fb_act),
      offsetof(Cpu, rseq_fb_l), offsetof(Cpu, rseq_rewinds),
      offsetof(Cpu, rseq_fb), offsetof(Cpu, rseq_fb_overrun), offsetof(Cpu, rseq_fb_skipped),
      offsetof(Cpu, rseq_drive_hits),
      offsetof(RseqTable, restart), offsetof(RseqTable, start), offsetof(RseqTable, commit),
      offsetof(RseqTable, fail), offsetof(RseqTable, kind), offsetof(Cpu, current), offsetof(Cpu, index),
#if KRAKEN_DRIVE_POLICY
      offsetof(Cpu, drive_active), offsetof(Cpu, drive_dr7),
#else
      0, 0,
#endif
  };
  bool ok = true;
  for (uint64_t i = 0; i < 21; ++i) {
    if (gRseqAsmOffsets[i] == want[i]) continue;
    ok = false;
    DisplayString("rseq: selftest: layout: word ");
    DisplayUint64(i);
    DisplayString(": the assembler's ");
    DisplayUint64(gRseqAsmOffsets[i]);
    DisplayString(", offsetof ");
    DisplayUint64(want[i]);
    DisplayString("\n");
  }
  ok = ok && gRseqFbActOrd == offsetof(Cpu, rseq_fb_act) && offsetof(Cpu, rseq_fb_r) == 896 &&
       offsetof(Cpu, rseq_fb) == 960;
#if KRAKEN_DRIVE_POLICY
  ok = ok && KRAKEN_DRIVE_ACTIVE_OFF == 1024 && gRseqAsmOffsets[19] == KRAKEN_DRIVE_ACTIVE_OFF;
#endif
  Show("layout: rseq_fb_r at", offsetof(Cpu, rseq_fb_r));
  Show("layout: drive_active at (0: no DRIVE_POLICY)", gRseqAsmOffsets[19]);
  Check(ok, "layout: the assembler's offsets (entry.asm, ord_x64.asm) equal offsetof, rseq lines at 896, drive at 1024");
}

// The refusal rows' table: offsets from gRseqTestBlk (start, commit, restart,
// fail, kind), the text [gRseqTestBlk, gRseqTestBlkEnd).
uint64_t gRows[2 * kRseqEntryWords];
void Entry(uint64_t i, uint64_t s, uint64_t c, uint64_t r, uint64_t f, uint64_t k) {
  uint64_t* e = gRows + i * kRseqEntryWords;
  e[0] = s;
  e[1] = c;
  e[2] = r;
  e[3] = f;
  e[4] = k;
}
void Good() {
  Entry(0, 8, 16, 4, 40, kRseqKindWindow);
  Entry(1, 28, 36, 24, 48, kRseqKindWindow);
}
void Refuse(const char* key, uint64_t q, const char* what) {
  const uint64_t base = reinterpret_cast<uint64_t>(gRseqTestBlk);
  const uint64_t end = reinterpret_cast<uint64_t>(gRseqTestBlkEnd);
  const char* why = RseqCheck(gRows, q, base, base, end);
  if (why != nullptr) {
    DisplayString("rseq: selftest: refused: ");
    DisplayString(why);
    DisplayString("\n");
  }
  Check(key == nullptr ? why == nullptr : Contains(why, key), what);
}

void RefusalRows() {
  const uint64_t span = reinterpret_cast<uint64_t>(gRseqTestBlkEnd) - reinterpret_cast<uint64_t>(gRseqTestBlk);
  Good();
  Refuse(nullptr, 2, "loader: a good table of two windows is accepted");
  Good();
  Entry(0, 28, 36, 24, 48, kRseqKindWindow);
  Entry(1, 8, 16, 4, 40, kRseqKindWindow);
  Refuse("not sorted", 2, "loader: refuses an unsorted table");
  Good();
  Entry(1, 28, 36, 12, 48, kRseqKindWindow);
  Refuse("overlap", 2, "loader: refuses two overlapping windows (commit > next restart)");
  Good();
  Entry(0, 8, 16, 8, 40, kRseqKindWindow);
  Refuse("restart < start < commit", 2, "loader: refuses a restart not before its start");
  Good();
  Entry(0, 8, 16, 4, 10, kRseqKindWindow);
  Refuse("fail target", 2, "loader: refuses a fail target inside [restart, commit]");
  Good();
  Entry(1, 28, span + 8, 24, 48, kRseqKindWindow);
  Refuse("outside its text", 2, "loader: refuses an address outside the text");
  Good();
  Refuse("kMaxRseq", kMaxRseq + 1, "loader: refuses more than kMaxRseq entries");
  Good();
  Entry(1, 28, 36, 24, 48, kRseqKindAlloc);
  Refuse("allocation block", 2, "loader: refuses an allocation block (not before RS-1)");
  Good();
  Entry(1, 28, 36, 24, 48, 2);
  Refuse("unknown kind", 2, "loader: refuses an unknown kind");
  Check(RseqDescVersionOk(2) && RseqDescVersionOk(kSccGcDescVersionRseq) && !RseqDescVersionOk(4),
        "loader: descriptor versions 2 and 3 (this image only) accepted, 4 not");
}

bool InstallRow() {
  const uint64_t base = reinterpret_cast<uint64_t>(gRseqTestBlk);
  const uint64_t end = reinterpret_cast<uint64_t>(gRseqTestBlkEnd);
  const uint64_t q = gRseqTestTab[0];
  const char* why = RseqCheck(gRseqTestTab + 1, q, base, base, end);
  if (why != nullptr) {
    DisplayString("rseq: selftest: refused: ");
    DisplayString(why);
    DisplayString("\n");
  }
  if (q == kTestWindows && why == nullptr) RseqInstall(gRseqTestTab + 1, q, base);
  const uint64_t* last = gRseqTestTab + 1 + (q - 1) * kRseqEntryWords;
  const bool ok = q == kTestWindows && why == nullptr && OrdLoad64(&gRseqN) == q &&
                  OrdLoad64(&gRseqLo) == base + gRseqTestTab[1 + 2] && OrdLoad64(&gRseqHi) == base + last[1];
  Show("install: windows", q);
  Check(ok, "install: the test's 66 windows pass the loader's check; gRseqN, gRseqLo, gRseqHi set");
  Check(gIrqVectors[kRseqTestIntVector].handler == nullptr, "install: the test vector is not a device's");
  return ok;
}

void IntRows() {
  const uint64_t f = IrqSaveCli();  // on this CPU throughout
  const uint32_t cpu = ThisCpuIndex();
  const uint64_t taken0 = cpu < kLogCpus ? gHook[cpu].int_taken : 0;
  const uint64_t x = RseqIntRow(0);
  const uint64_t y = RseqIntRow(1);
  const uint64_t taken = cpu < kLogCpus ? gHook[cpu].int_taken - taken0 : 0;
  IrqRestore(f);
  Show("int X: passes", x);
  Show("int Y: passes", y);
  Show("int X and Y: test-vector interrupts taken", taken);
  Check(x == 3 && taken >= 2,
        "int X: an interrupt whose return rip is inside [S, C) resumes at R: 3 passes, then F");
  Check(y == 1, "int Y: an interrupt whose return rip is C is not rewound");
}

void RunWindows(uint64_t k) {
  Xadd64(&gStarted, 1);
  RseqWinLoop(&gW, gCell, kStIters, gCounts[k]);
  Xadd64(&gDone, 1);
}

// The two window threads both run on CPU 1, so that the slice timer
// preempts the one for the other. The first is a test thread there
// (TestThreadOn); it spawns the second, a kernel thread homed where it is
// queued (KernelSpawn), as a test thread: TestThreadEntry, which parks for
// good after its job. The second stays counted live; the self-test ends
// with the exit routine, which does not wait for it.
void WindowJobA2() {
  IrqRestore(IrqSaveCli() | kRflagsIf);  // TestThreadEntry masked them
  OrdStore64(&gGo, 1);
  RunWindows(1);
}

void WindowJobA1() {
  IrqRestore(IrqSaveCli() | kRflagsIf);
  OrdStore64(&gA1Tcb, readgsqword(offsetof(Cpu, current)));
  KernelSpawn(reinterpret_cast<const void*>(&TestThreadEntry), reinterpret_cast<uint64_t>(&WindowJobA2));
  RunWindows(0);
}

void WriterJob() {
  IrqRestore(IrqSaveCli() | kRflagsIf);
  const uint64_t period = gTicksPerSecond / 1000000 * kIpiUs;
  uint64_t s = 1, ipis = 0, next = rdtsc();
  while (OrdLoad64(&gStop) == 0) {
    s = RseqWriteBurst(&gW, gCell, s, kBurst);
    if (rdtsc() >= next) {
      if (SendIpi(kCpuA, 0)) ++ipis;
      next = rdtsc() + period;
    }
  }
  OrdStore64(&gWriterIpis, ipis);
  OrdStore64(&gWriterDone, s);
}

uint64_t SumRewinds() {
  uint64_t n = 0;
  for (uint32_t i = 0; i < gCpuCount; ++i) n += OrdLoad64(&gCpus[i].rseq_rewinds);
  return n;
}

void StormRow() {
  if (gCpuCount < 3) {
    Check(false, "st_a: needs 3 CPUs (A on CPU 1, B on CPU 2)");
    return;
  }
  const uint64_t rew0 = SumRewinds();
  HookCounts a0 = gHook[kCpuA];
  const uint64_t t0 = rdtsc();
  const uint64_t end = t0 + Ms(kStBoundMs);
  TestThreadOn(kCpuB, &WriterJob);
  TestThreadOn(kCpuA, &WindowJobA1);
  while (OrdLoad64(&gDone) < 2 && rdtsc() < end) __asm__ volatile("pause" ::: "memory");
  const uint64_t done = OrdLoad64(&gDone);
  const uint64_t ms = (rdtsc() - t0) / (gTicksPerSecond / 1000);
  OrdStore64(&gStop, 1);
  const uint64_t wend = rdtsc() + Ms(1000);
  while (OrdLoad64(&gWriterDone) == 0 && rdtsc() < wend) __asm__ volatile("pause" ::: "memory");
  uint64_t c[4] = {};
  for (uint64_t k = 0; k < 2; ++k) {
    for (uint64_t j = 0; j < 4; ++j) c[j] += OrdLoad64(&gCounts[k][j]);
  }
  const uint64_t rewinds = SumRewinds() - rew0;
  HookCounts a;
  a.saves = OrdLoad64(&gHook[kCpuA].saves) - a0.saves;
  a.saves_open = OrdLoad64(&gHook[kCpuA].saves_open) - a0.saves_open;
  a.saves_at_r = OrdLoad64(&gHook[kCpuA].saves_at_r) - a0.saves_at_r;
  a.irqs = OrdLoad64(&gHook[kCpuA].irqs) - a0.irqs;
  a.irqs_open = OrdLoad64(&gHook[kCpuA].irqs_open) - a0.irqs_open;
  uint64_t fb = 0, overrun = 0, skipped = 0;
  for (uint32_t i = 0; i < gCpuCount; ++i) {
    fb += OrdLoad64(&gCpus[i].rseq_fb);
    overrun += OrdLoad64(&gCpus[i].rseq_fb_overrun);
    skipped += OrdLoad64(&gCpus[i].rseq_fb_skipped);
  }
  Show("st_a: ms", ms);
  Show("st_a: threads started", OrdLoad64(&gStarted));
  Show("st_a: A2 ran (A1 unparked)", OrdLoad64(&gGo));
  Show("st_a: threads done", done);
  Show("st_a: commits", c[0]);
  Show("st_a: fails", c[1]);
  Show("st_a: torn", c[2]);
  Show("st_a: commits with W odd", c[3]);
  Show("st_a: rewinds", rewinds);
  Show("st_a: rewinds per 1000 commits", c[0] == 0 ? 0 : rewinds * 1000 / c[0]);
  Show("st_a: CPU 1 preempted saves", a.saves);
  Show("st_a: CPU 1 preempted saves at R", a.saves_at_r);
  Show("st_a: CPU 1 preempted saves in [S, C)", a.saves_open);
  Show("st_a: CPU 1 interrupts", a.irqs);
  Show("st_a: CPU 1 interrupts in [S, C)", a.irqs_open);
  Show("st_a: writer's seqlock writes", OrdLoad64(&gWriterDone));
  Show("st_a: writer's wake IPIs", OrdLoad64(&gWriterIpis));
  Show("st_a: fallback passes", fb);
  Show("st_a: fallback overruns", overrun);
  Show("st_a: fallback skipped", skipped);
  Check(rewinds > 0, "st_a (a): rewinds > 0");
  Check(a.saves > 0 && a.saves_open == 0, "st_a (b): preempted saves > 0, none with rip in [S, C)");
  Check(a.irqs > 0 && a.irqs_open == 0, "st_a (c): no handler runs while the interrupted rip is in [S, C)");
  Check(c[0] > 0 && c[2] == 0, "st_a (d): no torn read (every commit with P even read D = f(P))");
  Check(done == 2 && c[0] > 0 && OrdLoad64(&gWriterDone) != 0, "st_a (e): A1 and A2 finish, commits > 0");
}

void LogRows() {
  uint64_t count = 0, bad = 0, pairs = 0, pairs_bad = 0;
  for (uint32_t cpu = 0; cpu < kLogCpus && cpu < gCpuCount; ++cpu) {
    const uint64_t* l = LogOf(cpu);
    count += OrdLoad64(&l[0]);
    bad += OrdLoad64(&l[1]);
    const uint64_t n = OrdLoad64(&l[2]);
    for (uint64_t k = 0; k < kLogRing && k < n; ++k) {
      const uint64_t before = OrdLoad64(&l[4 + 2 * k]), after = OrdLoad64(&l[5 + 2 * k]);
      const int64_t i = OpenAt(before);
      ++pairs;
      if (i < 0 || after != gRseqTab.restart[i]) ++pairs_bad;
    }
  }
  Show("(d'): rewinds logged", count);
  Show("(d'): rewinds to a rip not R", bad);
  Show("(d'): ring pairs checked", pairs);
  Show("(d'): ring pairs wrong", pairs_bad);
  Check(count > 0 && bad == 0 && pairs > 0 && pairs_bad == 0,
        "(d'): every rewind logged went from inside [S, C) to its window's R");
}

using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);

}  // namespace

void RseqTestPreempted(uint64_t rip) {
  const uint32_t cpu = ThisCpuIndex();
  if (cpu >= kLogCpus) return;
  HookCounts& h = gHook[cpu];
  ++h.saves;
  if (OpenAt(rip) >= 0) {
    ++h.saves_open;
  } else {
    const int64_t i = Floor(rip);
    if (i >= 0 && gRseqTab.restart[i] == rip) ++h.saves_at_r;
  }
}

bool RseqTestIrq(uint64_t vector) {
  const uint32_t cpu = ThisCpuIndex();
  if (cpu < kLogCpus) {
    HookCounts& h = gHook[cpu];
    ++h.irqs;
    if (OpenAt(LogOf(cpu)[3]) >= 0) ++h.irqs_open;  // the rip entry.asm published
    if (vector == kRseqTestIntVector) ++h.int_taken;
  }
  return vector == kRseqTestIntVector;
}

KRAKEN_SCC_ABI void RseqSelfTestMain(SccTcb*, const SccStartBlock*) {
  DisplayString("rseq: selftest: negative control ");
  DisplayString(kNeg);
  DisplayString("\n");
  LayoutRow();
  RefusalRows();
  if (InstallRow()) {
    IntRows();
    StormRow();
    LogRows();
  }
  DisplayString("rseq: selftest done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
  reinterpret_cast<ExitFn>(const_cast<void*>(gKabi.routine[kSccRtExitProcess]))(0);
}
