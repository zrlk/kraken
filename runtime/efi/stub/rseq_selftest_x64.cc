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
 *   outside the text, an allocation block with its restart past its start,
 *   an allocation block with its restart before its start, an allocation
 *   block whose fail word is not its commit, an unknown kind;
 *   a table of 300 entries accepted (no bound on N); an allocation block in
 *   the compiler's shape (restart == start, fail == commit) accepted; the
 *   version rule (2 or 3);
 * - the install: the test's table (67 windows: 64 in RseqWinLoop, then
 *   RseqIntRow's Y and X, RseqPassRow's) passes RseqCheck and RseqInstall sets gRseqN,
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
#include "irq_x64.h"      // IrqEntry
#include "ord_x64.h"      // OrdLoad64, OrdStore64, Xadd64, IrqSaveCli, IrqRestore
#include "ord_cpu_x64.h"  // X2apicIpiSend (RSEQ_STORM)
#include "rseq_x64.h"     // RseqCheck, RseqInstall, RseqRestart
#include "smp_ord_x64.h"  // XapicIpiSend, ThreadUnparkTcb (RSEQ_STORM)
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
uint64_t RseqPassRow(uint64_t n);
extern const uint64_t gRseqTestFbActOff;
// entry.asm and ord_x64.asm, RSEQ_SELFTEST only.
extern const uint64_t gRseqAsmOffsets[21];
extern const uint64_t gRseqFbActOrd;
extern uint64_t gRseqTestLog[];  // kLogCpus blocks of kLogWords
}

namespace {

constexpr uint32_t kLogCpus = 8;       // entry.asm RSEQ_TEST_CPUS
constexpr uint64_t kLogWords = 256;    // 2048 bytes per CPU
constexpr uint64_t kLogRing = 64;
constexpr uint64_t kTestWindows = 67;  // rseq_selftest.asm: 64 + Y + X + the pass row's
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
#elif defined(KRAKEN_RSEQ_NEG_STORM_G)
constexpr const char* kNeg = "storm_g";
#elif defined(KRAKEN_RSEQ_NEG_STORM_LATE)
constexpr const char* kNeg = "storm_late";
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
  if (n == 0 || rip < RseqRestart(0)) return -1;
  uint64_t lo = 0, hi = n;
  while (hi - lo > 1) {
    const uint64_t mid = (lo + hi) / 2;
    if (RseqRestart(mid) <= rip) {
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
  if (i < 0 || rip < RseqStart(i) || rip >= RseqCommit(i)) return -1;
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
      8 * kRseqERestart, 8 * kRseqEStart, 8 * kRseqECommit,
      8 * kRseqEFail, 8 * kRseqEKind, offsetof(Cpu, current), offsetof(Cpu, index),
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
  ok = ok && gRseqFbActOrd == offsetof(Cpu, rseq_fb_act) && gRseqTestFbActOff == offsetof(Cpu, rseq_fb_act) && offsetof(Cpu, rseq_fb_r) == 896 &&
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
  Entry(1, 28, 36, 30, 36, kRseqKindAlloc);
  Refuse("allocation block entry without", 2, "loader: refuses an allocation block whose restart is past its start");
  Good();
  Entry(1, 28, 36, 24, 36, kRseqKindAlloc);
  Refuse("restart == start", 2, "loader: refuses an allocation block whose restart is before its start");
  Good();
  Entry(1, 28, 36, 28, 48, kRseqKindAlloc);
  Refuse("fail word is not its commit", 2, "loader: refuses an allocation block whose fail word is not its commit");
  Good();
  Entry(1, 28, 36, 28, 36, kRseqKindAlloc);
  Refuse(nullptr, 2, "loader: accepts an allocation block in the compiler's shape (restart == start, fail == commit)");
  {
    // No bound on N: 300 one-byte windows (restart 1 + 3i, start 2 + 3i, commit 3 + 3i, fail 0) in a text of 4096.
    static uint64_t big[300 * kRseqEntryWords];
    for (uint64_t i = 0; i < 300; ++i) {
      uint64_t* e = big + i * kRseqEntryWords;
      e[kRseqEStart] = 2 + 3 * i, e[kRseqECommit] = 3 + 3 * i, e[kRseqERestart] = 1 + 3 * i, e[kRseqEFail] = 0;
      e[kRseqEKind] = kRseqKindWindow;
    }
    const uint64_t base = reinterpret_cast<uint64_t>(gRseqTestBlk);
    Check(RseqCheck(big, 300, base, base, base + 4096) == nullptr, "loader: accepts a table of 300 entries (no bound)");
  }
  Good();
  Entry(1, 28, 36, 24, 48, 2);
  Refuse("unknown kind", 2, "loader: refuses an unknown kind");
  Check(RseqDescVersionOk(2) && RseqDescVersionOk(kSccGcDescVersionRseq) && !RseqDescVersionOk(4),
        "loader: descriptor versions 2 and 3 accepted, 4 not");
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
  Check(ok, "install: the test's 67 windows pass the loader's check; gRseqN, gRseqLo, gRseqHi set");
  Check(IrqEntry(ThisCpuIndex(), kRseqTestIntVector).handler == nullptr, "install: the test vector is not a device's");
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
      if (i < 0 || after != RseqRestart(i)) ++pairs_bad;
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

#if defined(KRAKEN_RSEQ_STORM) && KRAKEN_RSEQ_STORM
/* RSEQ_STORM=1 (build.sh): the fallback's storm rows, after the install and
 * the INT rows, in place of st_a. Thread A is the main thread, on the BSP;
 * the stream is the BSP's own: a deadline-queue entry (StormFire, in the
 * timer interrupt) that sends the BSP a self-IPI on the storm vector
 * (StormRun, a kernel handler), so every shot is two entries (vector 32,
 * then the storm vector), and the next shot is one period after the last
 * deadline (a period that has passed unseen is skipped and counted, never
 * caught up). Under QEMU's icount (shift 0) one instruction is one
 * nanosecond, so periods and costs are exact instruction counts there.
 *
 * Calibration: I, TSC per window (A's loop, interrupts masked); H, TSC per
 * shot (a spin loop's loss under a slow stream). Rows, each
 * kStormIters iterations of the 64 windows:
 * - base P: the table emptied (no window: no rewind, no pass), period
 *   P = H + M instructions: the latency baseline (h0) and the commit rate;
 * - fix M: the table installed, P rounded up to a multiple of I (the shot
 *   lands at one offset); sweep M: P + 1 (the offset walks);
 * - pend: fix with gRseqTestFbDelay > the longest pass (each pass's
 *   deadline passes before R runs: a descheduled vCPU), at the period of
 *   the fix row with the most passes among those whose base row grows.
 * Per row: shots, skipped, entries, rewinds, passes (gRseqFb), overruns,
 * passes per 10^6 windows, the held-back interval (entry.asm: pass start to
 * its end; count, max, p99.9 from the log2 bins), the stream's latency
 * (deadline to handler; max, p99.9), the landing histogram's spread, and
 * CPU 1's call latency (CpuCall to the BSP from a test thread on CPU 1,
 * sampled while the row runs; max overall and max while a pass was live).
 * Checks: (f) passes > 0 on fix rows at the smallest M; (g) the commits
 * grow in every bin of 4 periods (wider than the longest pass, so no pass
 * window is left out), counted from A's first commit, on a fix row whose
 * base row grows and on pend_d3 where its base row grows and a pass ran
 * (the negative controls: storm_g stops A halfway in the table rows,
 * storm_late starts it halfway); at most 2 leading bins are skipped; (h) the added latency over the base row
 * (p99.9 <= L + pass, max <= 8 us + pass) and the absolute p99.9 <= 7 us,
 * max <= 20 us; (i) no entry with CR8 != 0 outside a pass; (j) at the end
 * fb_act = 0, CR8 = 0 and the LVT timer on vector 32 on every CPU. A row
 * whose run outlives kStormBoundMs is stopped (the stream ends, so A
 * finishes) and fails (g). */
namespace {

extern "C" uint32_t gTimerMode;                 // stub_x64.cc
extern "C" uint64_t gRseqTestFbDelay;           // entry.asm (RSEQ_SELFTEST)

constexpr uint64_t kRowMs = 600;                // per row, TSC: A runs the 64 windows over and over for this long
constexpr uint64_t kStormBoundMs = 6000;        // per row (TSC), then the stream stops
constexpr uint64_t kBins = 1024;                // 4 periods each
constexpr uint64_t kHist = 64;                  // log2 bins

struct Storm {
  uint64_t period, binw, on, stamp, t0, bound, stopped;
  uint64_t shots, skipped, runs, max;
  uint64_t hist[kHist];
  uint64_t bin[kBins];
  uint32_t vector;
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
  uint64_t fine[kHist * 8];  // the stream's latency in finer bins (FineBin), for the board page's p99.9
#endif
};
Storm gS;
TimerEntry gStormEntry;
uint64_t gCr8Bad = 0;      // (i): entries with CR8 != 0 and no pass live (BSP)
// CPU 1's probe: a wake IPI to the BSP stamped with CPU 1's TSC; the BSP's
// hook (RseqTestIrq, vector kProbeVector) records the delay. Never waits
// unbounded (a NEG that never ends a pass must not trip a call's bound).
constexpr uint64_t kProbeVector = 0x30;  // smp_x64.cc, kVecWake
uint64_t gProbeOn = 0, gProbeStop = 0, gProbeStamp = 0, gProbeFb = 0, gProbeAck = 0;
uint64_t gProbeMax = 0, gProbeMaxFb = 0, gProbeN = 0, gProbeNFb = 0, gProbeLost = 0;
uint64_t gLanded[8192];    // the landing histogram: entries per byte offset in the block (BSP)
uint64_t gLandedOut = 0, gLandedOutRip[4];  // the first rips outside the block (diagnostic)

uint64_t Log2(uint64_t v) { return v == 0 ? 0 : 63 - static_cast<uint64_t>(__builtin_clzll(v)); }

#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
// Finer bins than log2, so that the board page's p99.9 is within 1/8 of
// the value rather than within a factor of 2: v < 8 has its own bin; above,
// bin 8k + s holds [(8 + s) << (k - 3), (9 + s) << (k - 3)), k = Log2(v),
// s the three bits below the top one.
uint64_t FineBin(uint64_t v) { return v < 8 ? v : 8 * Log2(v) + ((v >> (Log2(v) - 3)) & 7); }
uint64_t FineTop(uint64_t i) { return i < 8 ? i + 1 : (9 + i % 8) << (i / 8 - 3); }
#endif

void StormWake(uint32_t vector) {
  const uint32_t low = vector | (1u << 14) | (1u << 18);  // fixed, assert, self
  gApic.ipi(gCpus[ThisCpuIndex()].lapic, 0, low);
}

// The stream's shot (ThreadTimerExpire, the BSP's timer interrupt): the
// stamp and the self-IPI. The next shot is armed by StormRun, at the end of
// the shot's second entry, one period later: A gets about a period, less
// the rest of that entry's exit path, between shots, whatever the host's
// speed (QEMU's TCG timing varies by orders of magnitude), and no shot is
// ever skipped.
void StormFire(TimerEntry* e) {
  gS.stamp = e->deadline;
  ++gS.shots;
  StormWake(gS.vector);
}

KRAKEN_SCC_ABI void StormRun(uint64_t, uint64_t) {
  const uint64_t now = rdtsc();
  const uint64_t lat = now - gS.stamp;
  ++gS.runs;
  ++gS.hist[Log2(lat)];
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
  ++gS.fine[FineBin(lat)];
#endif
  if (lat > gS.max) gS.max = lat;
  const uint64_t b = (now - gS.t0) / gS.binw;
  if (b < kBins) gS.bin[b] = gCounts[0][0] + gCounts[0][3];  // the row's commits (P even and odd)
  if (now > gS.bound) {
    gS.on = 0;
    gS.stopped = 1;
  }
  if (gS.on != 0) TimerInsert(&gStormEntry, rdtsc() + gS.period);
}

void StormStart(uint64_t period) {
  gS.period = period;
  gS.binw = 4 * period;
  gS.on = 1;
  gS.stopped = 0;
  gS.t0 = rdtsc();
  gS.bound = gS.t0 + Ms(kStormBoundMs);
  gStormEntry = TimerEntry{};
  gStormEntry.fire = &StormFire;
  TimerInsert(&gStormEntry, gS.t0 + period);
}

void StormStop() {
  const uint64_t f = IrqSaveCli();
  gS.on = 0;
  TimerRemove(&gStormEntry);
  IrqRestore(f);
}

// p99.9 of a log2 histogram: the upper edge (2^(k+1)) of the bin holding it.
uint64_t P999(const uint64_t* h) {
  uint64_t n = 0;
  for (uint64_t k = 0; k < kHist; ++k) n += h[k];
  if (n == 0) return 0;
  const uint64_t want = n - n / 1000;
  uint64_t c = 0;
  for (uint64_t k = 0; k < kHist; ++k) {
    c += h[k];
    if (c >= want) return uint64_t{2} << k;
  }
  return ~uint64_t{0};
}

uint64_t Ns(uint64_t ticks) { return ticks * 1000 / (gTicksPerSecond / 1000000); }

#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
// p99.9 of the fine bins: the upper edge of the bin holding it.
uint64_t P999Fine(const uint64_t* h) {
  uint64_t n = 0;
  for (uint64_t i = 0; i < kHist * 8; ++i) n += h[i];
  if (n == 0) return 0;
  const uint64_t want = n - n / 1000;
  uint64_t c = 0;
  for (uint64_t i = 0; i < kHist * 8; ++i) {
    c += h[i];
    if (c >= want) return FineTop(i);
  }
  return ~uint64_t{0};
}
#endif

// The spin loop of H's calibration: iterations in ticks of TSC.
uint64_t SpinCount(uint64_t ticks) {
  const uint64_t end = rdtsc() + ticks;
  uint64_t n = 0;
  while (rdtsc() < end) ++n;
  return n;
}

// The probe sleeps between probes (parked, woken by its own deadline-queue
// entry on CPU 1), never spins: under icount the virtual clock counts every
// CPU's instructions, so a spinning CPU 1 would take the BSP's time.
TimerEntry gProbeTick;
SccTcb* gProbeTcb = nullptr;
void ProbeWake(TimerEntry*) { ThreadUnparkTcb(gProbeTcb); }
void ProbeJob() {
  IrqRestore(IrqSaveCli() | kRflagsIf);
  gProbeTcb = reinterpret_cast<SccTcb*>(readgsqword(offsetof(Cpu, current)));
  gProbeTick = TimerEntry{};
  gProbeTick.fire = &ProbeWake;
  uint64_t last = 0;
  while (OrdLoad64(&gProbeStop) == 0) {
    if (OrdLoad64(&gProbeOn) != 0) {
      if (last != 0 && OrdLoad64(&gProbeAck) != last) Xadd64(&gProbeLost, 1);
      const uint64_t t = rdtsc();
      OrdStore64(&gProbeFb, OrdLoad64(&gCpus[0].rseq_fb_act));
      OrdStore64(&gProbeStamp, t);
      SendIpi(0, 0);
      last = t;
    } else {
      last = 0;
    }
    TimerInsert(&gProbeTick, rdtsc() + Ms(1) / 20);  // one probe per 50 us
    SccRtPark();
  }
}

// The BSP's hook (RseqTestIrq): the probe's delay, (i), the landing slot.
void StormHook(uint64_t vector) {
  if (vector == kProbeVector) {
    const uint64_t t = OrdLoad64(&gProbeStamp);
    if (t != 0 && OrdLoad64(&gProbeAck) != t) {
      const uint64_t d = rdtsc() - t;
      ++gProbeN;
      if (d > gProbeMax) gProbeMax = d;
      if (OrdLoad64(&gProbeFb) != 0) {
        ++gProbeNFb;
        if (d > gProbeMaxFb) gProbeMaxFb = d;
      }
      OrdStore64(&gProbeAck, t);
    }
  }
  uint64_t cr8;
  __asm__ volatile("mov %%cr8, %0" : "=r"(cr8));
  if (cr8 != 0 && readgsqword(offsetof(Cpu, rseq_fb_act)) == 0) ++gCr8Bad;
  const uint64_t rip = LogOf(0)[132];
  const uint64_t off = rip - reinterpret_cast<uint64_t>(gRseqTestBlk);
  if (off < 8192) {
    ++gLanded[off];
  } else if (gLandedOut < 4) {
    gLandedOutRip[gLandedOut++] = rip;
  }
}

struct RowOut {
  uint64_t commits, rewinds, fb, overrun, held_n, held_max, held_p999, lat_max, lat_p999, grow_ok, bins;
  uint64_t landed_slots, landed_top2;
};

#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
/* The board page's record (BSP only, as the rows): every storm row and
   every mechanism row, kept for BoardPage at the end. Ticks of TSC. */
struct BoardRow {
  char name[12];
  uint64_t kind;  // 0 base, 1 fix, 2 pend
  RowOut o;
  uint64_t lat_p999, ipi_fb_n, ipi_fb_max;
};
struct BoardMech {
  const char* name;
  uint64_t reached, passes, overruns, held_max, ipi_fb_n, ipi_fb_max;
};
constexpr uint64_t kBoardRows = 10;  // base and fix at 4 periods, pend_d3, pend_d12
BoardRow gBoardRow[kBoardRows];
uint64_t gBoardRows = 0;
BoardMech gBoardMech[4];
uint64_t gBoardMechs = 0;
uint64_t gBoardPasses = 0;  // (f): the fix rows' passes
uint64_t gBoardPendG = 0;   // pend_d3's (g): 1 checked; not exercised: 0 no pass, 2 its base row does not grow, 3 starved

void BoardKeepRow(const char* name, bool table, uint64_t delay, const RowOut& o) {
  if (gBoardRows == kBoardRows) return;
  BoardRow& r = gBoardRow[gBoardRows++];
  uint64_t k = 0;
  for (; k + 1 < sizeof(r.name) && name[k] != 0; ++k) r.name[k] = name[k];
  r.name[k] = 0;
  r.kind = !table ? 0 : delay == 0 ? 1 : 2;
  r.o = o;
  r.lat_p999 = P999Fine(gS.fine);
  r.ipi_fb_n = OrdLoad64(&gProbeNFb);
  r.ipi_fb_max = OrdLoad64(&gProbeMaxFb);
}
#endif

uint64_t SumCpu(uint64_t Cpu::*f) {
  uint64_t n = 0;
  for (uint32_t i = 0; i < gCpuCount; ++i) n += OrdLoad64(&(gCpus[i].*f));
  return n;
}


RowOut Row(const char* name, uint64_t period, bool table, uint64_t delay) {
  const uint64_t base = reinterpret_cast<uint64_t>(gRseqTestBlk);
  const uint64_t end = reinterpret_cast<uint64_t>(gRseqTestBlkEnd);
  RseqInstall(gRseqTestTab + 1, table ? gRseqTestTab[0] : 0, base);
  for (auto& v : gCounts[0]) v = 0;
  for (auto& v : gLanded) v = 0;
  gS.shots = gS.skipped = gS.runs = gS.max = 0;
  for (auto& v : gS.hist) v = 0;
  for (auto& v : gS.bin) v = ~uint64_t{0};
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
  for (auto& v : gS.fine) v = 0;
#endif
  uint64_t* log = LogOf(0);
  for (uint64_t k = 133; k < 217; ++k) log[k] = 0;
  gProbeMax = gProbeMaxFb = gProbeN = gProbeNFb = 0;
  OrdStore64(&gProbeLost, 0);
  gRseqTestFbDelay = delay;
  const uint64_t rew0 = SumCpu(&Cpu::rseq_rewinds), fb0 = SumCpu(&Cpu::rseq_fb), ov0 = SumCpu(&Cpu::rseq_fb_overrun);
  const uint64_t irq0 = gHook[0].irqs;
  OrdStore64(&gProbeOn, 1);
  StormStart(period);
  const uint64_t row_end = gS.t0 + Ms(kRowMs);
#if defined(KRAKEN_RSEQ_NEG_STORM_G)
  // storm_g: in the table rows A stops committing (spins) halfway through
  // the span the bins cover, so (g) must fail wherever it is checked.
  const uint64_t span = kBins * gS.binw / 2 < Ms(kRowMs) / 2 ? kBins * gS.binw / 2 : Ms(kRowMs) / 2;
  const uint64_t stall = table ? gS.t0 + span : row_end;
  while (rdtsc() < stall) RseqWinLoop(&gW, gCell, 1, gCounts[0]);
  while (rdtsc() < row_end) {}
#elif defined(KRAKEN_RSEQ_NEG_STORM_LATE)
  // storm_late: in the table rows A commits nothing (spins) for the first
  // half of the span the bins cover, then runs: (g) must fail wherever it
  // is checked (the leading-zero skip is bounded).
  const uint64_t span = kBins * gS.binw / 2 < Ms(kRowMs) / 2 ? kBins * gS.binw / 2 : Ms(kRowMs) / 2;
  const uint64_t stall = table ? gS.t0 + span : gS.t0;
  while (rdtsc() < stall) {}
  while (rdtsc() < row_end) RseqWinLoop(&gW, gCell, 1, gCounts[0]);
#else
  while (rdtsc() < row_end) RseqWinLoop(&gW, gCell, 1, gCounts[0]);
#endif
  const uint64_t ms = (rdtsc() - gS.t0) / (gTicksPerSecond / 1000);
  StormStop();
  OrdStore64(&gProbeOn, 0);
  gRseqTestFbDelay = 0;
  RowOut o{};
  o.commits = gCounts[0][0] + gCounts[0][3];
  o.rewinds = SumCpu(&Cpu::rseq_rewinds) - rew0;
  o.fb = SumCpu(&Cpu::rseq_fb) - fb0;
  o.overrun = SumCpu(&Cpu::rseq_fb_overrun) - ov0;
  o.held_n = log[135];
  o.held_max = log[134];
  o.held_p999 = P999(log + 136);
  o.lat_max = gS.max;
  o.lat_p999 = P999(gS.hist);
  // (g): every full bin (4 periods) before the last grows.
  uint64_t prev = 0, bins = 0, lead = 0;
  bool grow = true;
  for (uint64_t b = 0; b + 1 < kBins && (b + 1) * gS.binw < Ms(ms); ++b) {
    if (gS.bin[b] == ~uint64_t{0}) continue;  // no shot in that ms
    // Before A's first commit (the row's start-up): at most 2 bins are
    // skipped; a later zero bin counts (and the row does not grow).
    if (bins == 0 && gS.bin[b] == 0 && lead < 2) {
      ++lead;
      continue;
    }
    ++bins;
    if (bins > 1 && gS.bin[b] <= prev) grow = false;
    prev = gS.bin[b];
  }
  o.grow_ok = grow && !gS.stopped && bins > 0;
  o.bins = bins;
  // The landing histogram: the share of the two busiest offsets, and the
  // windows with an entry inside [S, C).
  uint64_t all = 0, top1 = 0, top2 = 0, open = 0;
  for (uint64_t v : gLanded) {
    all += v;
    if (v > top1) { top2 = top1; top1 = v; } else if (v > top2) { top2 = v; }
  }
  for (uint64_t i = 0; i < 64; ++i) {
    const uint64_t* e = gRseqTestTab + 1 + i * kRseqEntryWords;
    bool hit = false;
    for (uint64_t b = e[0]; b < e[1] && b < 8192; ++b) hit = hit || gLanded[b] != 0;
    open += hit;
  }
  o.landed_slots = open;
  o.landed_top2 = all == 0 ? 0 : (top1 + top2) * 100 / all;
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
  BoardKeepRow(name, table, delay, o);
#endif
  DisplayString("rseq: storm ");
  DisplayString(name);
  DisplayString(": period ");
  DisplayUint64(period);
  DisplayString(" ms ");
  DisplayUint64(ms);
  DisplayString(" shots ");
  DisplayUint64(gS.shots);
  DisplayString(" skipped ");
  DisplayUint64(gS.skipped);
  DisplayString(" entries ");
  DisplayUint64(gHook[0].irqs - irq0);
  DisplayString(" windows ");
  DisplayUint64(o.commits);
  DisplayString(" rewinds ");
  DisplayUint64(o.rewinds);
  DisplayString(" passes ");
  DisplayUint64(o.fb);
  DisplayString(" overruns ");
  DisplayUint64(o.overrun);
  DisplayString(" passes_per_1e6_windows ");
  DisplayUint64(o.commits == 0 ? 0 : o.fb * 1000000 / o.commits);
  DisplayString("\nrseq: storm ");
  DisplayString(name);
  DisplayString(": held_ns n ");
  DisplayUint64(o.held_n);
  DisplayString(" max ");
  DisplayUint64(Ns(o.held_max));
  DisplayString(" p999_le ");
  DisplayUint64(Ns(o.held_p999));
  DisplayString(" stream_ns max ");
  DisplayUint64(Ns(o.lat_max));
  DisplayString(" p999_le ");
  DisplayUint64(Ns(o.lat_p999));
  DisplayString(" ipi_ns n ");
  DisplayUint64(OrdLoad64(&gProbeN));
  DisplayString(" max ");
  DisplayUint64(Ns(OrdLoad64(&gProbeMax)));
  DisplayString(" in_pass n ");
  DisplayUint64(OrdLoad64(&gProbeNFb));
  DisplayString(" max ");
  DisplayUint64(Ns(OrdLoad64(&gProbeMaxFb)));
  DisplayString(" lost ");
  DisplayUint64(OrdLoad64(&gProbeLost));
  DisplayString(" landed windows_in_SC ");
  DisplayUint64(o.landed_slots);
  DisplayString(" top2_pct ");
  DisplayUint64(o.landed_top2);
  DisplayString(" bins ");
  DisplayUint64(o.bins);
  DisplayString(o.grow_ok ? " grow yes" : " grow no");
  DisplayString(gS.stopped ? " STOPPED\n" : "\n");
  (void)end;
  return o;
}

void CheckKind(const char* kind, const char* name, const char* what, bool ok) {
  DisplayString("rseq: selftest: ");
  DisplayString(kind);
  DisplayString(" ");
  DisplayString(name);
  DisplayString(" ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}
void CheckRow(const char* name, const char* what, bool ok) { CheckKind("storm", name, what, ok); }

void EndState(const uint64_t*, uint64_t out[3]) {
  uint64_t cr8;
  __asm__ volatile("mov %%cr8, %0" : "=r"(cr8));
  volatile uint32_t* lapic = gCpus[ThisCpuIndex()].lapic;
  out[0] = readgsqword(offsetof(Cpu, rseq_fb_act));
  out[1] = cr8;
  out[2] = ApicRead(lapic, kLapicLvtTimer) & 0xFF;
}

// The storm and mechanism rows' setup: the storm vector and CPU 1's probe
// thread. False (and FAILED) without 2 CPUs and a one-shot timer.
bool StormSetup() {
  if (gCpuCount < 2 || gTimerMode == 0) {
    Check(false, "storm: needs 2 CPUs and a one-shot timer mode");
    return false;
  }
  gS.vector = IrqAllocate(ThisCpuIndex(), &StormRun, 0);
  TestThreadOn(1, &ProbeJob);
  return true;
}

void StormRows() {
  // I: TSC per window, interrupts masked.
  uint64_t f = IrqSaveCli();
  uint64_t t = rdtsc();
  RseqWinLoop(&gW, gCell, 64, gCounts[1]);
  const uint64_t win = (rdtsc() - t) / (64 * 64);
  IrqRestore(f);
  // One instruction in TSC ticks: a window iteration is 12 instructions.
  const uint64_t insn = win / 12 == 0 ? 1 : win / 12;
  // H: TSC per shot,
  // measured as a spin loop's loss under a slow stream (one shot
  // per 10 ms for 100 ms): H = lost share x span / shots.
  const uint64_t span = Ms(100);
  const uint64_t n0 = SpinCount(span);
  gS.shots = gS.runs = 0;
  StormStart(Ms(10));
  const uint64_t n1 = SpinCount(span);
  StormStop();
  const uint64_t shots = gS.shots == 0 ? 1 : gS.shots;
  const uint64_t h = n1 >= n0 ? 0 : span / shots * (n0 - n1) / n0;
  Show("storm: calibration spins without the stream", n0);
  Show("storm: calibration spins with the stream", n1);
  Show("storm: calibration shots", gS.shots);
  Show("storm: block", reinterpret_cast<uint64_t>(gRseqTestBlk));
  for (uint64_t k = 0; k < gLandedOut; ++k) Show("storm: an entry's rip outside the block", gLandedOutRip[k]);
  Show("storm: TSC per window (I)", win);
  Show("storm: TSC per instruction", insn);
  Show("storm: TSC per shot (H)", h);
  Show("storm: TSC per second", gTicksPerSecond);
  // Periods in instructions (one = I / 12 ticks) from the end of a shot to
  // the next: the smallest leaves A less than a window between shots (the
  // 10 GbE-like row), the largest several windows. (h) is printed only
  // (QEMU's TCG time is not hardware time).
  const uint64_t ps[4] = {64, 256, 1024, 4096};
  RowOut base[4], fix[4];
  uint64_t any_fb = 0;
  for (uint64_t i = 0; i < 4; ++i) {
    char nb[] = "base_p0000", nf[] = "fix_p0000";
    for (int d = 0; d < 4; ++d) {
      const char c = static_cast<char>('0' + ps[i] / (d == 0 ? 1000 : d == 1 ? 100 : d == 2 ? 10 : 1) % 10);
      nb[6 + d] = c;
      nf[5 + d] = c;
    }
    base[i] = Row(nb, ps[i] * insn, false, 0);
    fix[i] = Row(nf, ps[i] * insn, true, 0);
    any_fb += fix[i].fb;
    // (g) where the window-free control progresses (st_ctl): then the
    // windows must too, which is what the fallback is for.
    if (base[i].grow_ok) CheckRow(nf, "(g) commits grow in every 4 periods (its base row does)", fix[i].grow_ok);
  }
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
  // On the board (f) is reported, not checked: with an entry and exit far
  // longer than the period no window takes K shots in a row, and no pass is
  // then the right outcome (the mechanism rows show that the pass works).
  gBoardPasses = any_fb;
  Show("storm: (f) passes in the fix rows (board: reported, not checked)", any_fb);
#else
  CheckRow("fix", "(f) passes > 0 in some row", any_fb > 0);
#endif
  // The forced-pending rows: the CPU stops (spins, masked) for d after each
  // pass's arm, so the pass's deadline is past when R runs, as for a vCPU
  // descheduled there. d = 3 us: the first pass (L = 2) overruns, the next
  // (L = 4) holds, so the window completes after one doubling. d = 12 us,
  // past the cap (8): every pass overruns; the row reports whether the
  // windows still complete (between shots), which is not checked: past the
  // cap a descheduled vCPU has no progress bound (the fallback's stated limit for virtualised CPUs).
  // Their period: the fix row with the most passes among the periods whose
  // base row grows (with no pass anywhere, the smallest such period; with
  // none growing, the smallest period).
  uint64_t pi = 4;
  for (uint64_t i = 0; i < 4; ++i) {
    if (base[i].grow_ok && (pi == 4 || fix[i].fb > fix[pi].fb)) pi = i;
  }
  if (pi == 4) pi = 0;
  const uint64_t pp = ps[pi] * insn;
  Show("storm: pend rows' period (instructions)", ps[pi]);
  RowOut pd3 = Row("pend_d3", pp, true, Ms(1) / 1000 * 3);
  // (g) where the row is exercised: its base row grows (as for the fix
  // rows) and a pass ran (the delay follows a pass's arm; with none the
  // row is the fix row at that period, which the gate above excuses).
#if defined(KRAKEN_RSEQ_NEG_STORM_G) || defined(KRAKEN_RSEQ_NEG_STORM_LATE)
  const bool pend_g = base[pi].grow_ok;  // storm_g/late: no pass needed (QEMU's storm rows take none); the check must fire
#else
  const bool pend_g = base[pi].grow_ok && pd3.fb > 0;
#endif
  // Not exercised: the row starved (no window completed: the stream
  // takes the CPU), its base row does not grow, or no pass ran.
  const uint64_t pend_why = pend_g ? 1 : pd3.commits == 0 ? 3 : !base[pi].grow_ok ? 2 : 0;
  if (pend_g) {
    CheckRow("pend_d3", "(g) commits grow in every 4 periods (completes after the doubling)", pd3.grow_ok);
  } else {
    DisplayString(pend_why == 3   ? "rseq: storm pend_d3: (g) not exercised (pp row starved: windows 0; not checked)\n"
                  : pend_why == 2 ? "rseq: storm pend_d3: (g) not exercised (its base row does not grow; not checked)\n"
                                  : "rseq: storm pend_d3: (g) not exercised (no pass; not checked)\n");
  }
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
  gBoardPendG = pend_why;
#endif
  CheckRow("pend_d3", "overruns < passes (a pass at a doubled L holds)", pd3.fb == 0 || pd3.overrun < pd3.fb);
  RowOut pd12 = Row("pend_d12", pp, true, Ms(1) / 1000 * 12);
  Show("storm pend_d12: overruns", pd12.overrun);
  Show("storm pend_d12: passes", pd12.fb);
  DisplayString(pd12.grow_ok ? "rseq: storm pend_d12: progress in every 4 periods: yes\n"
                             : "rseq: storm pend_d12: progress in every 4 periods: no (past the cap; not checked)\n");
  RseqInstall(gRseqTestTab + 1, gRseqTestTab[0], reinterpret_cast<uint64_t>(gRseqTestBlk));
}

// After the storm and mechanism rows: (i) over all of them, (j) on every
// CPU, then CPU 1's probe stops.
void StormEnd() {
  Show("end: (i) entries with CR8 != 0 and no pass", gCr8Bad);
  CheckKind("end", "(i)", "no entry with CR8 != 0 outside a pass", gCr8Bad == 0);
  bool j = true;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    uint64_t out[3];
    CpuCall(c, &EndState, 0, 0, 0, out);
    if (out[0] != 0 || out[1] != 0 || out[2] != 32) {
      j = false;
      DisplayString("rseq: end: (j) CPU ");
      DisplayUint64(c);
      DisplayString(" fb_act ");
      DisplayUint64(out[0]);
      DisplayString(" CR8 ");
      DisplayUint64(out[1]);
      DisplayString(" LVT vector ");
      DisplayUint64(out[2]);
      DisplayString("\n");
    }
  }
  CheckKind("end", "(j)", "fb_act 0, CR8 0, LVT timer on 32 on every CPU", j);
  OrdStore64(&gProbeStop, 1);
}

/* The mechanism rows (forced rewinds, not a storm): RseqPassRow's window
   takes a software interrupt inside [S, C) on every pass while no pass is
   live, so K rewinds in a row make a pass due; in the pass it runs on to C.
   d: the forced-pending delay (gRseqTestFbDelay) after each pass's arm,
   as a vCPU stopped there. Per run: whether the window reached C, the
   passes through S, the passes and overruns, the pass length at the end,
   the held-back interval (arm to the pass's end), and CPU 1's wake IPIs
   (vector 0x30, held back by CR8 14) sent while a pass was live. Each row
   runs kMechReps times. Rates are QEMU's (TCG), not hardware's. */
constexpr uint64_t kMechReps = 3;
constexpr uint64_t kMechN = 2000;  // passes through S before F

void MechRow(const char* name, uint64_t delay_us, bool want_c) {
  uint64_t reached = 0;
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
  BoardMech m{name, 0, 0, 0, 0, 0, 0};
#endif
  for (uint64_t rep = 0; rep < kMechReps; ++rep) {
    uint64_t* log = LogOf(0);
    for (uint64_t k = 133; k < 217; ++k) log[k] = 0;
    gProbeMax = gProbeMaxFb = gProbeN = gProbeNFb = 0;
    const uint64_t fb0 = OrdLoad64(&gCpus[0].rseq_fb), ov0 = OrdLoad64(&gCpus[0].rseq_fb_overrun);
    gRseqTestFbDelay = Ms(1) / 1000 * delay_us;
    OrdStore64(&gProbeOn, 1);
    const uint64_t r = RseqPassRow(kMechN);
    OrdStore64(&gProbeOn, 0);
    gRseqTestFbDelay = 0;
    const bool c = (r >> 63) != 0;
    reached += c;
    DisplayString("rseq: mech ");
    DisplayString(name);
    DisplayString(" run ");
    DisplayUint64(rep);
    DisplayString(c ? ": reached C" : ": went to F");
    DisplayString(" s_passes ");
    DisplayUint64(r & ~(uint64_t{1} << 63));
    DisplayString(" passes ");
    DisplayUint64(OrdLoad64(&gCpus[0].rseq_fb) - fb0);
    DisplayString(" overruns ");
    DisplayUint64(OrdLoad64(&gCpus[0].rseq_fb_overrun) - ov0);
    DisplayString(" L_us_end ");
    DisplayUint64(OrdLoad64(&gCpus[0].rseq_fb_l));
    DisplayString(" L_us_seq");  // entry.asm's ring of 16 pass lengths: in order up to 16 passes, then ring order
    for (uint64_t k = 0; k < log[216] && k < 16; ++k) {
      DisplayString(" ");
      DisplayUint64(log[200 + k]);
    }
    DisplayString(" held_ns n ");
    DisplayUint64(log[135]);
    DisplayString(" max ");
    DisplayUint64(Ns(log[134]));
    DisplayString(" p999_le ");
    DisplayUint64(Ns(P999(log + 136)));
    DisplayString(" ipi_ns n ");
    DisplayUint64(gProbeN);
    DisplayString(" max ");
    DisplayUint64(Ns(gProbeMax));
    DisplayString(" in_pass n ");
    DisplayUint64(gProbeNFb);
    DisplayString(" max ");
    DisplayUint64(Ns(gProbeMaxFb));
    DisplayString("\n");
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
    m.passes += OrdLoad64(&gCpus[0].rseq_fb) - fb0;
    m.overruns += OrdLoad64(&gCpus[0].rseq_fb_overrun) - ov0;
    if (log[134] > m.held_max) m.held_max = log[134];
    m.ipi_fb_n += gProbeNFb;
    if (gProbeMaxFb > m.ipi_fb_max) m.ipi_fb_max = gProbeMaxFb;
#endif
  }
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
  m.reached = reached;
  if (gBoardMechs < 4) gBoardMech[gBoardMechs++] = m;
#endif
  if (want_c) {
    CheckKind("mech", name, "the window reaches C in every run (after the doubling, if any)", reached == kMechReps);
  } else {
    DisplayString("rseq: mech ");
    DisplayString(name);
    DisplayString(reached == kMechReps ? ": reached C in every run (past the cap; not checked)\n"
                                       : ": did not reach C in every run (past the cap; not checked)\n");
  }
}

void MechRows() {
  MechRow("d0", 0, true);
  MechRow("d3", 3, true);
  MechRow("d6", 6, true);
  MechRow("d12", 12, false);
}

#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
/* RSEQ_BOARD=1: the board page, one screen read off a photo (a board
   without a serial port). Decimal, nanoseconds. Verdicts:
   - mechanism: every check of the run but (f) is ok (gFailures == 0);
   - (h), the latency bound of the fallback's design (the evidence owed
     before version 3 descriptors are accepted in production): on the fix
     rows, the deadline-to-handler p99.9 <= 7 us and max <= 20 us, and over
     the same period's base row at most 8 us (L's cap) plus the row's
     longest pass added to each. A wake IPI held back by a pass (fix rows
     and mech d0) is judged against 20 us only when one was sampled (the
     probe runs every 50 us and a pass lasts 2-8 us, so most runs sample
     none); the page prints the count. The pend rows (a forced delay, a
     descheduled vCPU) and mech d3/d6/d12 are shown, not judged.
   A failed (h) is a finding about the board, not a broken image. */
uint64_t gBoardT0 = 0;  // the main thread's start (TSC)

void Txt(const char* t) { DisplayString(t); }
// v in decimal, right-aligned in `width` columns (0: as long as it is).
void Dec(uint64_t v, int width = 0) {
  char st[24];
  char* q = &st[23];
  *q = 0;
  do {
    *--q = static_cast<char>('0' + v % 10);
    v /= 10;
  } while (v != 0);
  for (int pad = width - static_cast<int>(&st[23] - q); pad > 0; --pad) Txt(" ");
  Txt(q);
}
void Name(const char* n, int width) {
  int k = 0;
  for (; n[k] != 0; ++k) {}
  Txt(n);
  for (; k < width; ++k) Txt(" ");
}
uint64_t Above(uint64_t a, uint64_t b) { return a > b ? a - b : 0; }

void BoardPage() {
  DisplayClear(DisplayRows(2) >= 30 ? 2 : 1);
  Txt("KRAKEN RS-0 BOARD SUMMARY  (control: ");
  Txt(kNeg);
  Txt(")\nTSC ");
  Dec(gTicksPerSecond);
  Txt("/s  timer ");
  Txt(gTimerMode == 1 ? "TSC-deadline" : gTimerMode == 2 ? "LAPIC one-shot" : "tick");
  Txt("  CPUs ");
  Dec(gCpuCount);
  Txt("  K 8  L 2-8 us  run ");
  Dec((rdtsc() - gBoardT0) / (gTicksPerSecond / 1000));
  Txt(" ms\nrow         pass/1e6w  ovr  lat p99.9<=  lat max  held max  ipi-pass max (ns)  (g) grows\n");
  // (h) over the fix rows, each against the base row just before it.
  uint64_t w_p = 0, w_max = 0, w_ipi = 0, ipi_n = 0, add_p = 0, add_p_b = 0, add_m = 0, add_m_b = 0;
  bool h = true;
  for (uint64_t i = 0; i < gBoardRows; ++i) {
    const BoardRow& r = gBoardRow[i];
    Name(r.name, 12);
    Dec(r.o.commits == 0 ? 0 : r.o.fb * 1000000 / r.o.commits, 9);
    Dec(r.o.overrun, 5);
    Dec(Ns(r.lat_p999), 13);
    Dec(Ns(r.o.lat_max), 9);
    Dec(Ns(r.o.held_max), 10);
    Dec(Ns(r.ipi_fb_max), 14);
    Txt(r.ipi_fb_n == 0 ? " (n 0)" : "");
    Txt(r.o.grow_ok ? "  g yes\n" : "  g no\n");
    if (r.kind != 1 || i == 0 || gBoardRow[i - 1].kind != 0) continue;
    const BoardRow& b = gBoardRow[i - 1];
    const uint64_t p = Ns(r.lat_p999), m = Ns(r.o.lat_max), ip = Ns(r.ipi_fb_max);
    const uint64_t ap = Above(p, Ns(b.lat_p999)), am = Above(m, Ns(b.o.lat_max)), bound = 8000 + Ns(r.o.held_max);
    h = h && p <= 7000 && m <= 20000 && ip <= 20000 && ap <= bound && am <= bound;
    if (p > w_p) w_p = p;
    if (m > w_max) w_max = m;
    if (ip > w_ipi) w_ipi = ip;
    if (ap >= add_p) { add_p = ap; add_p_b = bound; }
    if (am >= add_m) { add_m = am; add_m_b = bound; }
    ipi_n += r.ipi_fb_n;
  }
  for (uint64_t i = 0; i < gBoardMechs; ++i) {
    const BoardMech& m = gBoardMech[i];
    Txt("mech ");
    Name(m.name, 4);
    Txt(" C ");
    Dec(m.reached);
    Txt("/3  passes ");
    Dec(m.passes);
    Txt("  ovr ");
    Dec(m.overruns);
    Txt("  held max ");
    Dec(Ns(m.held_max));
    Txt("  ipi-pass max ");
    Dec(Ns(m.ipi_fb_max));
    Txt(" n ");
    Dec(m.ipi_fb_n);
    Txt(" (ns)\n");
    if (i != 0) continue;  // mech d0 only: no forced delay
    h = h && Ns(m.ipi_fb_max) <= 20000;
    if (Ns(m.ipi_fb_max) > w_ipi) w_ipi = Ns(m.ipi_fb_max);
    ipi_n += m.ipi_fb_n;
  }
  h = h && gBoardRows == kBoardRows && gBoardMechs == 4;
  Txt("(f) fix-row passes ");
  Dec(gBoardPasses);
  Txt(": reported only (0 expected when entry/exit >> period)\n");
  Txt(gBoardPendG == 1   ? "(g) pend_d3: checked\n"
      : gBoardPendG == 3 ? "(g) pend_d3: not exercised (pp row starved: windows 0)\n"
      : gBoardPendG == 2 ? "(g) pend_d3: not exercised (its base row does not grow)\n"
                         : "(g) pend_d3: not exercised (no pass at its period)\n");
  Txt("(h) worst: p99.9<= ");
  Dec(w_p);
  Txt("/7000  max ");
  Dec(w_max);
  Txt("/20000  ipi-pass ");
  Dec(w_ipi);
  Txt(ipi_n == 0 ? "/20000 (none sampled) ns" : "/20000 n ");
  if (ipi_n != 0) {
    Dec(ipi_n);
    Txt(" ns");
  }
  Txt("\n(h) added over base: p99.9 ");
  Dec(add_p);
  Txt(" (<= ");
  Dec(add_p_b);
  Txt(")  max ");
  Dec(add_m);
  Txt(" (<= ");
  Dec(add_m_b);
  Txt(") ns, worst rows\n(h): ");
  Txt(h ? "PASS\n" : "FAIL\n");
  Txt("mechanism: ");
  Txt(gFailures == 0 ? "PASS" : "FAIL");
  Txt(" (failures ");
  Dec(gFailures);
  Txt("; every check but (f) and (h))\nRS-0 BOARD: mechanism ");
  Txt(gFailures == 0 ? "PASS" : "FAIL");
  Txt(", (h) ");
  Txt(h ? "PASS\n" : "FAIL\n");
}
#endif
}  // namespace
#endif  // KRAKEN_RSEQ_STORM

void RseqTestPreempted(uint64_t rip) {
  const uint32_t cpu = ThisCpuIndex();
  if (cpu >= kLogCpus) return;
  HookCounts& h = gHook[cpu];
  ++h.saves;
  if (OpenAt(rip) >= 0) {
    ++h.saves_open;
  } else {
    const int64_t i = Floor(rip);
    if (i >= 0 && RseqRestart(i) == rip) ++h.saves_at_r;
  }
}

bool RseqTestIrq(uint64_t vector) {
  const uint32_t cpu = ThisCpuIndex();
  if (cpu < kLogCpus) {
    HookCounts& h = gHook[cpu];
    ++h.irqs;
    if (OpenAt(LogOf(cpu)[3]) >= 0) ++h.irqs_open;  // the rip entry.asm published
    if (vector == kRseqTestIntVector) ++h.int_taken;
#if defined(KRAKEN_RSEQ_STORM) && KRAKEN_RSEQ_STORM
    if (cpu == 0) StormHook(vector);
#endif
  }
  return vector == kRseqTestIntVector;
}

KRAKEN_SCC_ABI void RseqSelfTestMain(SccTcb*, const SccStartBlock*) {
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
  gBoardT0 = rdtsc();
#endif
  DisplayString("rseq: selftest: negative control ");
  DisplayString(kNeg);
  DisplayString("\n");
  LayoutRow();
  RefusalRows();
  if (InstallRow()) {
    IntRows();
#if defined(KRAKEN_RSEQ_STORM) && KRAKEN_RSEQ_STORM
    if (StormSetup()) {
#if KRAKEN_RSEQ_STORM == 1
      StormRows();
#endif
      MechRows();
      StormEnd();
    }
#else
    StormRow();
#endif
    LogRows();
  }
#if defined(KRAKEN_RSEQ_BOARD) && KRAKEN_RSEQ_BOARD
  BoardPage();
#endif
  DisplayString("rseq: selftest done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
  reinterpret_cast<ExitFn>(const_cast<void*>(gKabi.routine[kSccRtExitProcess]))(0);
}
