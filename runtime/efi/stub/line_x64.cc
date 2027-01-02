// Kraken EFI stub, x86-64: interrupt lines (line_x64.h).

#include "line_x64.h"

#include "debug.h"
#include "gctab_x64.h"  // gRawUnitCode: the unit's executable segment
#include "frame_alloc_x64.h"  // BootCarvePages: the APs' XSAVE areas
#include "irq_x64.h"
#include "line_cap_selftest_x64.h"  // kLineCapTestLines: LineTestLines
#include "pci.h"  // kPCIMSIXVectorMasked: a held line's entry
#include "thread_x64.h"  // TimerInsert, TimerRemove
#include "x64.h"
#include "heap_x64.h"  // HeapSBase, HeapSBytes: LineSlotsHeapCheck
#include "windows_x64.h"  // kColourMask: LineSlotsHeapCheck
#include "ord_x64.h"  // SpinTryIrq64, SpinTry64, SpinRelease64, IrqRestore: the bind lock
#include "smp_ord_x64.h"  // PreemptHoldEnter, PreemptHoldExit: the bind lock's count
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "domain_x64.h"  // DomRecordOfName, DomDeadAtStart, DomCycleStarts, DomInSubtree: LineSlot::rec
#include "runtime_x64.h"  // SccTcb (home, acting)
#if defined(KRAKEN_LINE_REC_TEST) && KRAKEN_LINE_REC_TEST
#include "marker_dom_x64.h"  // MarkDomReached: Phase 2's check (LinePhase2Words)
#endif
#endif

// LINE_CAP_NEG (build.sh, with LINE_CAP_TEST=1; line_cap_selftest_x64.h):
// 2 (no_free): a move does not free its old vector; 3 (no_key):
// LineCreateFor ignores its key.
#ifndef KRAKEN_LINE_CAP_NEG
#define KRAKEN_LINE_CAP_NEG 0
#endif
// IR_LINE_MOVE_NEG (build.sh, with IR_LINE_MOVE=1; ir_selftest_x64.h): 1
// (free_before_drain): the move's old vector freed in MoveOutFn, before
// the drain.
#ifndef KRAKEN_IR_LINE_MOVE_NEG
#define KRAKEN_IR_LINE_MOVE_NEG 0
#endif
// IR_LINE_TORN (build.sh, with IR_LINE_MOVE=1; ir_selftest_x64.h): 2
// (keep_vector): the torn path keeps the binder's vector.
#ifndef KRAKEN_IR_LINE_TORN
#define KRAKEN_IR_LINE_TORN 0
#endif
#if defined(KRAKEN_IR_LINE_MOVE) && KRAKEN_IR_LINE_MOVE
void (*gLineMoveOutHook)(LineSlot*) = nullptr;
uint64_t gLineMoveSeq = 0, gLineMoveDrainSeq = 0, gLineMoveFreeSeq = 0;
// free_before_drain: 1 while a move's old vector was freed in MoveOutFn
// (only while the hook is set, so only the row's own move); its binder
// then skips the free.
uint64_t gLineMoveFreedEarly = 0;
#define KRAKEN_LINE_MOVE_FREE_EARLY(s)                                       \
  if (KRAKEN_IR_LINE_MOVE_NEG == 1 && gLineMoveOutHook != nullptr) {         \
    IrqFree(ThisCpuIndex(), static_cast<uint32_t>((s)->vector));             \
    KRAKEN_LINE_MOVE_MARK(gLineMoveFreeSeq)                                  \
    OrdStore64(&gLineMoveFreedEarly, 1);                                     \
  }
#define KRAKEN_LINE_MOVE_FREED_EARLY() \
  (KRAKEN_IR_LINE_MOVE_NEG == 1 && Xchg64(&gLineMoveFreedEarly, 0) != 0)
#define KRAKEN_LINE_MOVE_OUT_HOOK(s) \
  if (gLineMoveOutHook != nullptr) gLineMoveOutHook(s);
#define KRAKEN_LINE_MOVE_MARK(w) OrdStore64(&(w), Xadd64(&gLineMoveSeq, 1) + 1);
uint64_t gLineMoveRetries = 0, gLineMoveWaitSpins = 0;
#define KRAKEN_LINE_MOVE_COUNT(w) Xadd64(&(w), 1);
void (*gLineMoveTornHook)(LineSlot*, uint32_t) = nullptr;
#define KRAKEN_LINE_MOVE_TORN(s, cpu) \
  if (gLineMoveTornHook != nullptr) gLineMoveTornHook(s, cpu);
void (*gLineMoveStepHook)(LineSlot*, uint32_t step) = nullptr;
#define KRAKEN_LINE_MOVE_STEP(s, step) \
  if (auto* step_hook = gLineMoveStepHook) step_hook(s, step);  // one read: the row clears it
#else
#define KRAKEN_LINE_MOVE_STEP(s, step)
#define KRAKEN_LINE_MOVE_COUNT(w)
#define KRAKEN_LINE_MOVE_OUT_HOOK(s)
#define KRAKEN_LINE_MOVE_TORN(s, cpu)
#define KRAKEN_LINE_MOVE_MARK(w)
#define KRAKEN_LINE_MOVE_FREE_EARLY(s)
#define KRAKEN_LINE_MOVE_FREED_EARLY() false
#endif

// entry.asm: the interrupt-time call (an IrqHandler: env = the slot).
extern "C" KRAKEN_SCC_ABI void LineEntry(uint64_t slot, uint64_t vector);
uint64_t LineXchg(uint64_t* closure, uint64_t code, uint64_t env, uint64_t* old) {
  const uint64_t n = LineXchgClosure(closure, code, env, old);
  if (n == 0) PANIC("line: closure exchange lost 3 times");
  return n;
}

#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
namespace {
uint64_t gLineHeal[5];  // HealLineEnv's answers (no write, recoloured, lost), the walk's (recoloured, lost); Xadd64
}  // namespace
void LineHealCount(uint64_t r) {
  if (r > 4) PANIC("line: a line env heal answered no known value");
  Xadd64(&gLineHeal[r], 1);
}
void LineHealReport() {
  DisplayString("line heal: recoloured ");
  DisplayUint64(OrdLoad64(&gLineHeal[kHealLineRecoloured]));
  DisplayString(", lost ");
  DisplayUint64(OrdLoad64(&gLineHeal[kHealLineLost]));
  DisplayString(", no write ");
  DisplayUint64(OrdLoad64(&gLineHeal[kHealLineNoWrite]));
  DisplayString("; walk recoloured ");
  DisplayUint64(OrdLoad64(&gLineHeal[kLineHealWalkRecoloured]));
  DisplayString(", lost ");
  DisplayUint64(OrdLoad64(&gLineHeal[kLineHealWalkLost]));
  DisplayString("\n");
}
#endif

// entry.asm: LineEntry's XSAVE area (64-byte aligned) and its size.
extern "C" uint8_t* gLineXsave;
extern "C" uint8_t gLineXsaveArea[];
extern "C" const uint64_t gLineXsaveAreaBytes;
uint64_t XsaveAreaBytes();  // runtime_x64.cc

extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

static LineSlot* gLineSlots = nullptr;  // LineSlotsSize's, from the boot carve
static uint64_t gLineSlotsSized = 0;
static uint64_t gLineCount = 0;
static uint64_t gLineCodeLo = 0, gLineCodeHi = 0;

// The timer line (line_x64.h): its slot, its deadline-queue entry and its
// period in TSC ticks.
static LineSlot* gTimerLine = nullptr;
static TimerEntry gTimerLineEntry;
static uint64_t gTimerLinePeriod = 0;

// The wake of a line: a self-IPI on its vector (fixed, edge, shorthand
// self; SDM Vol. 3A 13.6.1), taken once interrupts are unmasked. The
// caller's stores are ordered before the ICR write by the IPI routine's
// MFENCE; LFENCE, called directly in the mode gX2apic names (gApic.ipi's
// two forms, without its table load and indirect call): X2apicIpiSend
// (ord_x64.asm) or XapicIpiSend (smp_ord_x64.asm; destination 0).
static void LineWake(const LineSlot* s) {
  if (s->owner != ThisCpuIndex()) PANIC("line: a wake off the line's CPU (its vector is its owner's)");
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  const uint32_t low = static_cast<uint32_t>(s->vector) | (1u << 14) | (1u << 18);
  if (gX2apic) {
    X2apicIpiSend(lapic, 0, low);
  } else {
    XapicIpiSend(lapic, 0, low);
  }
}

// The timer line's expiry (ThreadTimerExpire, in the timer interrupt,
// interrupts masked): the line's wake, and the entry again one period
// after its deadline, or one period from now when that has passed too.
static void TimerLineFire(TimerEntry* e) {
  LineWake(gTimerLine);
  uint64_t now = rdtsc(), next = e->deadline + gTimerLinePeriod;
  TimerInsert(e, next > now ? next : now + gTimerLinePeriod);
}

LineSlot* TimerLine(uint32_t owner) {
  if (kTimerLineUs == 0 || gTimerLine != nullptr) return gTimerLine;
  gTimerLinePeriod = gTicksPerSecond / 1000000 * kTimerLineUs;
  if (gTimerLinePeriod == 0) PANIC("TimerLine: the TSC rate is not known");
  gTimerLineEntry = TimerEntry{};
  gTimerLineEntry.fire = &TimerLineFire;
  gTimerLine = LineCreate("timer", owner); KRAKEN_LINE_TIMER_NO_DEVICE(gTimerLine)
  return gTimerLine;
}

extern volatile uint64_t gAwakeCpus;  // stub_x64.cc: CPUs awake (WakeupAPs)
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs of the census

// Every census CPU has started (WakeupAPs waits for all).
static bool AllStarted() { return gAwakeCpus >= gCpuCount; }

// kLineAnyCpu's and kLineAnyCpuHeld's choice (line_x64.h).
static uint32_t LinePlace(uint32_t owner) {
  if (owner != kLineAnyCpu && owner != kLineAnyCpuHeld) return owner;
  const uint32_t n = owner == kLineAnyCpuHeld || AllStarted() ? gCpuCount : 1;
  uint32_t best = 0;
  for (uint32_t c = 1; c < n; ++c) {
    if (IrqUsed(c) < IrqUsed(best)) best = c;
  }
  return best;
}

bool LineOwnerWaits(const LineSlot* s) { return s->owner != 0 && !AllStarted(); }

void LineHold(LineSlot* s, volatile uint32_t* ctl) { s->held = ctl; }

void LineUnmaskHeld() {
  uint64_t n = 0;
  for (uint64_t i = 0, m = OrdLoad64(&gLineCount); i < m; ++i) {
    LineSlot* s = &gLineSlots[i];
    if (s->held == nullptr) continue;
    MmioWrite32(s->held, MmioRead32(s->held) & ~kPCIMSIXVectorMasked);
    MmioRead32Drain(s->held);
    s->held = nullptr;
    ++n;
  }
  if (n == 0) return;
  DisplayString("line: unmasked ");
  DisplayUint64(n);
  DisplayString(" lines on joined CPUs\n");
}

LineSlot* LineCreate(const char* name, uint32_t owner) {
  owner = LinePlace(owner);
  if (gLineXsave == nullptr) {
    // XSAVE writes XSTATE_BV and XRSTOR needs the rest of the header zero;
    // the area is in .bss, zeroed here once.
    if (XsaveAreaBytes() > gLineXsaveAreaBytes) PANIC("LineCreate: the XSAVE area is too small");
    for (uint64_t i = 0; i < gLineXsaveAreaBytes; ++i) gLineXsaveArea[i] = 0;
    gLineXsave = gLineXsaveArea;
  }
  if (gLineSlots == nullptr) PANIC("LineCreate before the slots are sized");
  if (gLineCount == gLineSlotsSized) {
    DisplayString("line: ");
    DisplayString(name);
    DisplayString(": more lines than the census counted\n");
    return nullptr;
  }
  LineSlot* s = &gLineSlots[gLineCount];
  // The closure is (0, 0) before the vector is wired, so a run of the line
  // reads no closure that creation made: the first live one is a rebind's.
  { uint64_t was[2]; LineXchg(s->closure, 0, 0, was); }
  uint32_t vector = IrqAllocate(owner, &LineEntry, reinterpret_cast<uint64_t>(s), name);
  if (vector == 0) {
    DisplayString("line: ");
    DisplayString(name);
    DisplayString(": no device vector left on CPU ");
    DisplayUint64(owner);
    DisplayString("\n");
    return nullptr;
  }
  ++gLineCount;
  s->lock = 0;
  s->vector = vector;
  s->owner = owner;
  s->line = kLineWordBase + (gLineCount - 1);
  s->name = name;
  s->held = nullptr;
  s->runs = 0;
  s->keyed = false;
  OrdStore64(&s->magic, kLineSlotMagic);
  DisplayString("line: ");
  DisplayString(name);
  DisplayString(", vector ");
  DisplayUint64(vector);
  DisplayString(", slot ");
  DisplayUint64(reinterpret_cast<uint64_t>(s));
  DisplayString(", CPU ");
  DisplayUint64(owner);
  DisplayString(", line ");
  DisplayUint64(s->line);
  DisplayString("\n");
  return s;
}

LineSlot* LineCreateFor(const char* name, uint32_t owner, const PciFunctionId& f, uint8_t index) {
  // LINE_CAP_NEG=no_key: the negative control, the key ignored.
  for (uint64_t i = 0; i < (KRAKEN_LINE_CAP_NEG == 3 ? 0 : gLineCount); ++i) {
    LineSlot* s = &gLineSlots[i];
    if (!s->keyed || s->route_index != index || s->route_f.segment != f.segment || s->route_f.bus != f.bus ||
        s->route_f.dev != f.dev || s->route_f.fn != f.fn)
      continue;
    DisplayString("line: ");
    DisplayString(name);
    if (s->closure[0] != 0 || s->closure[1] != 0) {
      DisplayString(": set up again while still bound: refused\n");
      return nullptr;
    }
    DisplayString(": set up again, slot ");
    DisplayUint64(reinterpret_cast<uint64_t>(s));
    DisplayString("\n");
    return s;
  }
  LineSlot* s = LineCreate(name, owner);
  if (s == nullptr) return nullptr;
  s->route_f = f;
  s->route_index = index;
  s->keyed = true;
  return s;
}

uint64_t LineIndex(const LineSlot* s) { return static_cast<uint64_t>(s - gLineSlots); }

uint64_t LineTestLines() {
  uint64_t n = 0;
#if KRAKEN_LINE_SELFTEST
  ++n;  // line_selftest_x64.cc: the test line
#endif
#if defined(KRAKEN_DTIME_LINE_TEST) && KRAKEN_DTIME_LINE_TEST
  ++n;  // drive_timing_x64.cc: the dtime line
#endif
#if defined(KRAKEN_LINE_REC_TEST) && KRAKEN_LINE_REC_TEST
  n += 1 + kLineHealTestSpares;  // dom_pub_selftest_x64.cc: the line rec test's line (+ bs2's spares)
#endif
#if KRAKEN_DEVMEM_SELFTEST && defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
  ++n;  // devmem_selftest_x64.cc: K6b's line
#endif
#if defined(KRAKEN_LINE_CAP_TEST) && KRAKEN_LINE_CAP_TEST
  n += kLineCapTestLines;  // line_cap_selftest_x64.cc: the many row's lines and the keyed one
#endif
#if defined(KRAKEN_IR_LINE_MOVE) && KRAKEN_IR_LINE_MOVE
  ++n;  // ir_selftest_x64.cc: the line move row's line
#endif
#if defined(KRAKEN_LINE_ENV_SELFTEST) && KRAKEN_LINE_ENV_SELFTEST
  n += kLineEnvTestLines;  // line_env_selftest_x64.cc
#endif
  return n;
}

void LineSlotsSize(uint64_t n) {
  if (gLineSlots != nullptr) PANIC("LineSlotsSize: sized already");
  // Zeroed, identity-mapped, 4 KiB-aligned (so 64-aligned) pages; at least
  // one, so that the array exists with n = 0.
  const uint64_t pages = (n * sizeof(LineSlot) + 4095) / 4096;
  gLineSlots = reinterpret_cast<LineSlot*>(BootCarvePages(pages != 0 ? pages : 1));
  gLineSlotsSized = n; KRAKEN_LINE_STORM_SIZE(n)
  KRAKEN_LINE_SLOTS_PUBLISH(gLineSlots, n)
}

uint64_t LineSlotCount() { return gLineSlotsSized; }

LineSlot* LineSlotOf(uint64_t v) {
  // A slot of the array, at a slot's start, among those made (gLineCount
  // only grows; a slot's magic is stored last).
  const uint64_t off = v - reinterpret_cast<uint64_t>(gLineSlots);
  LineSlot* s = off % sizeof(LineSlot) == 0 && off / sizeof(LineSlot) < OrdLoad64(&gLineCount)
                    ? &gLineSlots[off / sizeof(LineSlot)]
                    : nullptr;
  return s != nullptr && OrdLoad64(&s->magic) == kLineSlotMagic ? s : nullptr;
}

void LineSlotsHeapCheck() {
  const uint64_t lo = reinterpret_cast<uint64_t>(gLineSlots);
  const uint64_t pages = (gLineSlotsSized * sizeof(LineSlot) + 4095) / 4096;
  const uint64_t hi = lo + (pages != 0 ? pages : 1) * 4096;  // the carve's end
  if (hi - 1 >= (kColourMask & -kColourMask)) PANIC("line slots: the array reaches the colour bits");
  const uint64_t s = HeapSBase();
  if (lo < s + HeapSBytes() && s < hi) PANIC("line slots: the array overlaps the heap's S");
}

uint64_t LineSlotsMade() { return OrdLoad64(&gLineCount); }

void LineAllowCode(uint64_t lo, uint64_t hi) {
  gLineCodeLo = lo;
  gLineCodeHi = hi;
}

// A broken contract of rebind: a fault frame naming slot 17, the unit ends.
[[noreturn]] static void refuse(const char* why) {
  UnitFault(kSccRtRebind, UnitReturnAddress(), why);
}

KRAKEN_SCC_ABI LineClosure SccRtRebind(uint64_t slot, uint64_t line, uint64_t code,
                                       uint64_t env) {
  LineSlot* s = LineSlotOf(slot);
  if (s == nullptr) refuse("the slot is not a line slot");
  if (line != s->line) refuse("the line is not the slot's line"); KRAKEN_K6_LINE_GATE(s)
  KRAKEN_LINE_OWNER_CHECK(s) KRAKEN_LINE_STRIP63(code)
  bool in_unit = code >= gRawUnitCode.code_lo && code < gRawUnitCode.code_hi;
  bool allowed = code >= gLineCodeLo && code < gLineCodeHi;
  if (code != 0 && !in_unit && !allowed) refuse("the code is not in the unit's text");
  // A thread that binds a handler is a driver (thread_x64.h).
  if (code != 0) ThreadMarkDriver(); KRAKEN_DT_NIC_BIND(s, code) KRAKEN_LINE_REBIND_SMP(s, code, env)
}

// DOMAINS K6b and the unit-end quiesce (line_x64.h): at the file's end.
// Every image: the quiesce at the unit's end unbinds the lines it stops.
void LineUnbind(LineSlot* s) {
#if defined(KRAKEN_LINE_STOP_TEST) && KRAKEN_LINE_STOP_TEST == 2
  { uint64_t was[2]; LineXchg(s->closure, 0, 0, was); return; }  // the negative control: no bind lock
#endif
  // The bind lock's holder is a rebind on the line's CPU with interrupts
  // masked, a few instructions (line_x64.h), so the spin ends. No time
  // bound in production: a bound would only detect a broken kernel
  // invariant. DEBUG_ASSERT=1 images (test only) assert it: 1 s held, and
  // at least kLineUnbindMinSpins failed attempts (CalibrateTicks's last
  // fallback, EFI Stall, has no floor, so the TSC deadline alone could
  // be now), PANIC.
#if defined(KRAKEN_DEBUG_ASSERT) && KRAKEN_DEBUG_ASSERT
  constexpr uint64_t kLineUnbindMinSpins = uint64_t{1} << 24;
  uint64_t spins = 0, until = rdtsc() + gTicksPerSecond;
#endif
  PreemptHoldEnter();  // counted before the take: never 0 while the lock is held
  while (SpinTry64(&s->lock) == 0) {
#if defined(KRAKEN_DEBUG_ASSERT) && KRAKEN_DEBUG_ASSERT
    if (++spins >= kLineUnbindMinSpins && rdtsc() > until) {
      PANIC("line: LineUnbind: the bind lock held for 1 s (K6b O2)");
    }
#endif
    __asm__ volatile("pause");
  }
  LineClosure old;
  LineXchg(s->closure, 0, 0, &old.code);
  OrdStore64(&s->rec, 0);  // after the closure's {0, 0} (LineSlot::rec)
  SpinRelease64(&s->lock);
  PreemptHoldExit();  // after the release
}

// At the file's end: lines follow their binder (line_x64.h).
// Each CPU's LineEntry record (entry.asm), kLineCpuStride bytes: its XSAVE
// area's address, the handler's saved rsp, the running slot (heal_x64.h).
extern "C" uint64_t gLineCpu[kLineCpuStride / 8 * kMaxCpus];
extern Cpu gCpus[kMaxCpus];     // stub_x64.cc: lapic_id, a move's destination

void LineCpusSetup() {
  const uint64_t bytes = XsaveAreaBytes();
  if (bytes > gLineXsaveAreaBytes) PANIC("LineCpusSetup: the XSAVE area is too small");
  // The BSP's record holds gLineXsaveArea (entry.asm). Each AP gets zeroed,
  // identity-mapped pages of the boot carve (BootCarvePages: from frames,
  // or the bump if none), written here before WakeupAPs, as the gCpus
  // records are.
  for (uint32_t i = 1; i < gCpuCount; ++i) gLineCpu[i * (kLineCpuStride / 8)] = BootCarvePages((bytes + 4095) / 4096);
}

void LineSetIrte(LineSlot* s, const PciFunctionId& f, uint32_t handle) {
  s->route_f = f;
  s->route_handle = handle;
  s->route = kLineIrte;
}

void LineSetNoDevice(LineSlot* s) { s->route = kLineNoDevice; }

// The timer line's entry and the wake, after a rebind's swap on the line's
// CPU with interrupts masked (SccRtRebind's tail).
static void LineRebound(const LineSlot* s, uint64_t code) {
  if (s == gTimerLine) {
    if (code == 0) {
      TimerRemove(&gTimerLineEntry);
    } else if (gTimerLineEntry.queued == 0) {
      TimerInsert(&gTimerLineEntry, rdtsc() + gTimerLinePeriod);
    }
  }
  LineWake(s);
}

// Takes s's bind lock with interrupts masked (SpinTryIrq64: CLI, then
// XCHG) and returns the RFLAGS from before. Between tries interrupts are as
// they were. The holders are a rebind's or a move's sections on the line's
// CPU or the binder's, interrupts masked, a few instructions plus
// LineAfterSwap's configuration accesses, and LineUnbind (line_x64.h), so
// the spin ends. DEBUG_ASSERT=1 images (test only) bound it as LineUnbind
// does.
static uint64_t BindLockIrq(LineSlot* s) {
#if defined(KRAKEN_DEBUG_ASSERT) && KRAKEN_DEBUG_ASSERT
  constexpr uint64_t kBindMinSpins = uint64_t{1} << 24;
  uint64_t spins = 0, until = rdtsc() + gTicksPerSecond;
#endif
  uint64_t rflags;
  while (SpinTryIrq64(&s->lock, &rflags) == 0) {
    IrqRestore(rflags);
#if defined(KRAKEN_DEBUG_ASSERT) && KRAKEN_DEBUG_ASSERT
    if (++spins >= kBindMinSpins && rdtsc() > until) PANIC("line: rebind: the bind lock held for 1 s");
#endif
    __asm__ volatile("pause");
  }
  return rflags;
}

// Under s's bind lock, interrupts masked, on the line's CPU: the closure
// := (code, env), the storm and K6 part, the lock's release. *old is the
// closure replaced: the swap's, or with moved the one a move took out
// (MoveOutFn), already in *old. Returns whether LineAfterSwap saw TORN.
static bool SwapHeld(LineSlot* s, uint64_t code, uint64_t env, uint64_t rec, LineClosure* old, bool moved) {
  LineClosure was;
  OrdStore64(&s->rec, rec);  // before the closure (LineSlot::rec)
  LineXchg(s->closure, code, env, &was.code);
  KRAKEN_LINE_HEAL_ENV(s)
  if (!moved) *old = was;
  const bool torn = KRAKEN_LINE_AFTER_SWAP_TORN(s, code, old);
  SpinRelease64(&s->lock);
  return torn;
}

// A call to the line's CPU (CpuCall: in its handler, interrupts masked). It
// takes no lock it would wait for: when the bind lock is held, or the line
// is no longer this CPU's or is moving, it answers kRetry and the binder
// calls again.
enum : uint64_t { kRetry, kDone, kTorn };

// A CpuCall's in is {slot, code, env} (RebindThereFn's: {slot, &RebindIn, 0});
// its out is {status, old code, old env}.
static bool TakeAsOwner(LineSlot* s, uint64_t out[3], uint64_t* rflags) {
  out[0] = kRetry;
  if (SpinTryIrq64(&s->lock, rflags) == 0) return false;
  if (s->owner == ThisCpuIndex() && s->moving == 0) return true;
  SpinRelease64(&s->lock);
  return false;
}

// Step 1 of a move (line_x64.h).
static void MoveOutFn(const uint64_t in[3], uint64_t out[3]) {
  auto* s = reinterpret_cast<LineSlot*>(in[0]);
  uint64_t rflags;
  if (!TakeAsOwner(s, out, &rflags)) return;
  LineXchg(s->closure, 0, 0, &out[1]);  // runs nothing until the install
  OrdStore64(&s->rec, 0);  // after the closure's {0, 0} (LineSlot::rec)
  if (s == gTimerLine && gTimerLineEntry.queued != 0) TimerRemove(&gTimerLineEntry);
#if !(defined(KRAKEN_LINE_PLACE_TEST) && KRAKEN_LINE_PLACE_TEST == 2)  // no_moving: the negative control
  OrdStore64(&s->moving, 1);  // a routine: LineStormCount reads it without the lock
#endif
  SpinRelease64(&s->lock);
  KRAKEN_LINE_MOVE_OUT_HOOK(s)  // IR_LINE_MOVE: still masked here
  KRAKEN_LINE_MOVE_FREE_EARLY(s)  // IR_LINE_MOVE_NEG=free_before_drain: the negative control
  IrqRestore(rflags);
  out[0] = kDone;
}

// The binder's block, on its stack: CpuCall returns only after the answer
// (smp_x64.cc CallBounded: the request is on the caller's stack, preemption
// held until done), so the block outlives RebindThereFn's read.
struct RebindIn {
  uint64_t code, env, rec;
};

// A kLineFixed line's rebind, on its CPU: as SccRtRebind's
// tail; the wake is taken after this handler's end.
static void RebindThereFn(const uint64_t in[3], uint64_t out[3]) {
  auto* s = reinterpret_cast<LineSlot*>(in[0]);
  const RebindIn b = *reinterpret_cast<const RebindIn*>(in[1]);
  uint64_t rflags;
  if (!TakeAsOwner(s, out, &rflags)) return;
  LineClosure old{0, 0};
  if (SwapHeld(s, b.code, b.env, b.rec, &old, false)) {
    out[0] = kTorn;  // the binder ends the unit
  } else {
    LineRebound(s, b.code);
    out[0] = kDone;
  }
  out[1] = old.code;
  out[2] = old.env;
  IrqRestore(rflags);
}

// Step 3 of a move: runs nothing. Its call returns only after every
// interrupt the old remapping entry sent has run on the old CPU.
static void DrainFn(const uint64_t[3], uint64_t[3]) {}

// A kLineFixed line's rebind, or a move's when this CPU has no vector free
// (counted, Cpu::line_moves_full): on its CPU by CpuCall, as the in-place
// rebind. Returns the closure replaced, or false to try again.
static bool RebindThere(LineSlot* s, uint64_t owner, uint64_t code, uint64_t env, uint64_t rec, LineClosure* old) {
  const RebindIn blk{code, env, rec};
  uint64_t out[3] = {kRetry, 0, 0};
  CpuCall(static_cast<uint32_t>(owner), &RebindThereFn, reinterpret_cast<uint64_t>(s),
          reinterpret_cast<uint64_t>(&blk), 0, out);
  if (out[0] == kTorn) refuse("the device was torn down during the rebind");
  *old = LineClosure{out[1], out[2]};
  return out[0] == kDone;
}

// SccRtRebind, after its checks (KRAKEN_LINE_REBIND_SMP): on the line's CPU in place,
// else the move (line_x64.h) or, for a kLineFixed line, the
// rebind on its CPU by CpuCall. owner and moving are read under the lock;
// route is set at boot. A move's target vector tv is this CPU's, taken
// (and its entry published) before the move starts; it is freed or becomes
// the line's before this returns, on every path.
LineClosure LineRebindSmp(LineSlot* s, uint64_t code, uint64_t env, uint64_t rec) {
  uint32_t tv = 0;  // this CPU's vector for the move, once taken
  for (;;) {
    const uint32_t self = ThisCpuIndex();
    uint64_t rflags = BindLockIrq(s);
    const uint64_t owner = s->owner, moving = s->moving;
    const uint64_t a0 = reinterpret_cast<uint64_t>(s);
    uint64_t out[3] = {kRetry, 0, 0};
    LineClosure old{0, 0};
    bool moved = false;
    if (owner != self || moving != 0) {
      SpinRelease64(&s->lock);
      IrqRestore(rflags);
      if (moving != 0) {  // another binder's move: wait for its install (tv kept)
        KRAKEN_LINE_MOVE_COUNT(gLineMoveWaitSpins)
        __asm__ volatile("pause");
        continue;
      }
      if (s->route == kLineFixed) {
        if (RebindThere(s, owner, code, env, rec, &old)) return old;
        __asm__ volatile("pause");
        continue;
      }
      if (tv == 0) tv = IrqAllocate(self, &LineEntry, a0, s->name);  // step 0: published here
      if (tv == 0) {  // no vector free here: the line stays on its owner
        if (RebindThere(s, owner, code, env, rec, &old)) {
          const uint64_t f = IrqSaveCli();  // this CPU's threads are its only writers
          writegsqword(offsetof(Cpu, line_moves_full), readgsqword(offsetof(Cpu, line_moves_full)) + 1);
          IrqRestore(f);
          return old;
        }
        __asm__ volatile("pause");
        continue;
      }
      KRAKEN_LINE_MOVE_STEP(s, kLineMoveStepCall)
      CpuCall(static_cast<uint32_t>(owner), &MoveOutFn, a0, code, env, out);
      if (out[0] != kDone) {  // tv kept for the next try
        KRAKEN_LINE_MOVE_COUNT(gLineMoveRetries)
        __asm__ volatile("pause");
        continue;
      }
      KRAKEN_LINE_MOVE_STEP(s, kLineMoveStepOut)
      old = LineClosure{out[1], out[2]};  // MoveOutFn's swap out, before DrainFn's answer
      const uint32_t old_vector = static_cast<uint32_t>(s->vector);
      if (s->route == kLineIrte) {
        if (!DevMemRetargetIrte(s->route_f, s->route_handle, gCpus[self].lapic_id, static_cast<uint8_t>(tv))) {
          // A teardown cleared the entry: the line is dead. It stays on its
          // owner with its vector; tv goes back, and the move ends.
          if (KRAKEN_IR_LINE_TORN != 2) IrqFree(self, tv);  // keep_vector: the negative control
          rflags = BindLockIrq(s);
          OrdStore64(&s->moving, 0);
          SpinRelease64(&s->lock);
          IrqRestore(rflags);
          KRAKEN_LINE_MOVE_TORN(s, self)  // IR_LINE_TORN: the row, before the unit ends
          refuse("the device was torn down during the rebind");
        }
        CpuCall(static_cast<uint32_t>(owner), &DrainFn, 0, 0, 0, out);
        KRAKEN_LINE_MOVE_MARK(gLineMoveDrainSeq)
      }
      // Nothing more arrives on the old vector, which goes back: a
      // kLineIrte line's is drained; a kLineNoDevice line's only sender is
      // its owner's LineWake, whose self-IPI (a device vector, above the call
      // vector) ran before MoveOutFn, and the timer entry is out since.
      const uint64_t taken = OrdLoad64(&IrqEntry(static_cast<uint32_t>(owner), old_vector).count);
      if (KRAKEN_LINE_MOVE_FREED_EARLY()) {
        // free_before_drain: freed in MoveOutFn already
      } else if (KRAKEN_LINE_CAP_NEG != 2) {  // no_free: the negative control
        IrqFree(static_cast<uint32_t>(owner), old_vector);
        KRAKEN_LINE_MOVE_MARK(gLineMoveFreeSeq)
      }
      rflags = BindLockIrq(s);
      IrqAddCount(self, tv, taken);  // the line's count goes with it (masked here)
      s->vector = tv;
      s->owner = self;
      OrdStore64(&s->moving, 0);
      tv = 0;  // the line's now
      moved = true;
    } else if (tv != 0) {  // another binder moved the line here: tv is not needed
      SpinRelease64(&s->lock);
      IrqRestore(rflags);
      IrqFree(self, tv);
      tv = 0;
      continue;
    }
    const bool torn = SwapHeld(s, code, env, rec, &old, moved);
    if (torn) refuse("the device was torn down during the rebind");
    LineRebound(s, code);
    IrqRestore(rflags);
    return old;
  }
}
#if defined(KRAKEN_SMP_ROUNDS_NEG) && KRAKEN_SMP_ROUNDS_NEG
// SMP_ROUNDS_NEG=prod_caller (build.sh): a production caller of CpuRound,
// which must not compile (the round is in test images only).
void SmpRoundsNegCaller() { CpuRound(nullptr, nullptr); }
#endif

#if defined(KRAKEN_MARKER) && KRAKEN_MARKER
// The marker's kernel roots (marker_roots_x64.cc): line i's slot, or null
// past the lines made so far.
LineSlot* LineSlotAt(uint64_t i) { return i < OrdLoad64(&gLineCount) ? &gLineSlots[i] : nullptr; }
#endif

// The binder's record name (line_x64.h, LineSlot::rec): the thread path's
// record (heal_x64.cc's: ACTING if alive, else HOME; HOME dead too: none),
// read in the binder's thread context, dead_at_start against the cycle
// starts (domain_x64.h). 0 means the root's name to every reader.
uint64_t LineBinderRec(uint64_t code) {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  if (code == 0) return 0;
  const SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));  // read only (thread context)
  if (t == nullptr) return 0;
  const DomRecord* h = DomRecordOfName(OrdLoad64(&t->home));
  if (h == nullptr) return 0;
  const uint64_t a = OrdLoad64(&t->acting);
  const DomRecord* ar = a != 0 ? DomRecordOfName(a) : h;
  if (ar == nullptr) return 0;
  const uint64_t start = DomCycleStarts();
  if (!DomDeadAtStart(ar, start)) return DomNameOf(ar);
  return DomDeadAtStart(h, start) ? 0 : DomNameOf(h);
#else
  (void)code;
  return 0;
#endif
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
static uint64_t gLineRecP2Roots = 0, gLineRecP2Clears = 0, gLineRecSweeps = 0;  // Xadd64 only

void LineRecCounts(uint64_t out[3]) {
  out[0] = OrdLoad64(&gLineRecP2Roots);
  out[1] = OrdLoad64(&gLineRecP2Clears);
  out[2] = OrdLoad64(&gLineRecSweeps);
}

void LineKillSweep(const DomRecord* d) {
#if defined(KRAKEN_LINE_REC_NEG) && KRAKEN_LINE_REC_NEG == 2  // LINE_REC_NEG=no_sweep: the negative control
  (void)d;
  return;
#endif
  // No bind lock: a rebind's store before the CAS makes it fail, one after
  // it overwrites the 0; a rebind naming the subtree after the sweep is
  // Phase 2's (LinePhase2Words).
  const uint64_t n = OrdLoad64(&gLineCount);
  for (uint64_t i = 0; i < n; ++i) {
    uint64_t* w = &gLineSlots[i].rec;
    const uint64_t r = OrdLoad64(w);
    if (r != 0 && DomInSubtree(d, r) && Cas64(w, r, 0) == r) Xadd64(&gLineRecSweeps, 1);
  }
}

void LinePhase2Words(uint64_t start, void (*root)(uint64_t)) {
  (void)start, (void)root;  // each unused in one negative control
  const uint64_t n = OrdLoad64(&gLineCount);
  for (uint64_t i = 0; i < n; ++i) {
    uint64_t* w = &gLineSlots[i].rec;
    const uint64_t r = OrdLoad64(w);
    if (r == 0) continue;
    // No reused-record check: a record is never freed while a slot names it
    // (nothing frees a record yet; a record's free must keep it so).
    const DomRecord* x = DomRecordOfName(r);
    (void)x;
#if !(defined(KRAKEN_LINE_REC_NEG) && KRAKEN_LINE_REC_NEG == 4)  // LINE_REC_NEG=no_p2clear: the negative control
    if (x == nullptr || DomDeadAtStart(x, start)) {  // dead: cleared, never rooted (no hold)
      if (Cas64(w, r, 0) == r) Xadd64(&gLineRecP2Clears, 1);
      continue;
    }
#endif
#if !(defined(KRAKEN_LINE_REC_NEG) && KRAKEN_LINE_REC_NEG == 3)  // LINE_REC_NEG=no_p2word: the negative control
    root(r);
    Xadd64(&gLineRecP2Roots, 1);
#endif
#if defined(KRAKEN_LINE_REC_TEST) && KRAKEN_LINE_REC_TEST
    // LINE_REC_TEST (a test build): the record of the word read above is reached by now (a later
    // rebind's word is the next Phase 2's), else a PANIC naming the slot.
    if (!MarkDomReached(r)) {
      DisplayString("line: slot ");
      DisplayUint64(i);
      DisplayString(", record word ");
      DisplayUint64(r);
      DisplayString(": not reached after Phase 2\n");
      PANIC("line: Phase 2: a slot's record word names a record not reached");
    }
#endif
  }
}
#endif
