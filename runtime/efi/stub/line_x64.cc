// Kraken EFI stub, x86-64: interrupt lines (line_x64.h).

#include "line_x64.h"

#include "debug.h"
#include "gctab_x64.h"  // gRawUnitCode: the unit's executable segment
#include "frame_alloc_x64.h"  // BootCarvePages: the APs' XSAVE areas
#include "irq_x64.h"
#include "thread_x64.h"  // TimerInsert, TimerRemove
#include "x64.h"
#include "ord_x64.h"  // SpinTryIrq64, SpinTry64, SpinRelease64, IrqRestore: the bind lock
#include "smp_ord_x64.h"  // PreemptHoldEnter, PreemptHoldExit: the bind lock's count

// entry.asm: the interrupt-time call (an IrqHandler: env = the slot).
extern "C" KRAKEN_SCC_ABI void LineEntry(uint64_t slot, uint64_t vector);
// entry.asm: one aligned 16-byte load of closure[0..1] into old[0..1] and
// one aligned 16-byte store of (code, env) into closure.
extern "C" KRAKEN_SCC_ABI void LineSwapClosure(uint64_t* closure, uint64_t code, uint64_t env,
                                               uint64_t* old);
// entry.asm: LineEntry's XSAVE area (64-byte aligned) and its size.
extern "C" uint8_t* gLineXsave;
extern "C" uint8_t gLineXsaveArea[];
extern "C" const uint64_t gLineXsaveAreaBytes;
uint64_t XsaveAreaBytes();  // runtime_x64.cc

extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

static LineSlot gLineSlots[kLines];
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

LineSlot* LineCreate(const char* name, uint32_t owner) {
  if (gLineXsave == nullptr) {
    // XSAVE writes XSTATE_BV and XRSTOR needs the rest of the header zero;
    // the area is in .bss, zeroed here once.
    if (XsaveAreaBytes() > gLineXsaveAreaBytes) PANIC("LineCreate: the XSAVE area is too small");
    for (uint64_t i = 0; i < gLineXsaveAreaBytes; ++i) gLineXsaveArea[i] = 0;
    gLineXsave = gLineXsaveArea;
  }
  if (gLineCount == kLines) return nullptr;
  LineSlot* s = &gLineSlots[gLineCount];
  // The closure is (0, 0) before the vector is wired, so a run of the line
  // reads no closure that creation made: the first live one is a rebind's.
  { uint64_t was[2]; LineSwapClosure(s->closure, 0, 0, was); }  // one 16-byte store
  uint32_t vector = IrqAllocate(&LineEntry, reinterpret_cast<uint64_t>(s), name);
  if (vector == 0) return nullptr;
  ++gLineCount;
  s->lock = 0;
  s->vector = vector;
  s->owner = owner;
  s->line = vector;
  s->runs = 0;
  OrdStore64(&s->magic, kLineSlotMagic);
  DisplayString("line: ");
  DisplayString(name);
  DisplayString(", vector ");
  DisplayUint64(vector);
  DisplayString(", slot ");
  DisplayUint64(reinterpret_cast<uint64_t>(s));
  DisplayString(", CPU ");
  DisplayUint64(owner);
  DisplayString("\n");
  return s;
}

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
  LineSlot* s = nullptr;
  for (uint64_t i = 0; i < gLineCount; ++i) {
    if (slot == reinterpret_cast<uint64_t>(&gLineSlots[i])) s = &gLineSlots[i];
  }
  if (s == nullptr || OrdLoad64(&s->magic) != kLineSlotMagic) {
    refuse("the slot is not a line slot");
  }
  if (line != s->line) refuse("the line is not the slot's line"); KRAKEN_K6_LINE_GATE(s)
  KRAKEN_LINE_OWNER_CHECK(s) KRAKEN_LINE_STRIP63(code)
  bool in_unit = code >= gRawUnitCode.code_lo && code < gRawUnitCode.code_hi;
  bool allowed = code >= gLineCodeLo && code < gLineCodeHi;
  if (code != 0 && !in_unit && !allowed) refuse("the code is not in the unit's text");
  // A thread that binds a handler is a driver (thread_x64.h).
  if (code != 0) ThreadMarkDriver(); KRAKEN_DT_NIC_BIND(s, code) KRAKEN_LINE_REBIND_SMP(s, code, env)
  // Interrupts masked and the lock tried in one routine (ord_x64.asm:
  // CLI, then XCHG).
  uint64_t rflags;
  if (SpinTryIrq64(&s->lock, &rflags) == 0) {
    // On the owner CPU with interrupts masked nothing else can hold it.
    refuse("the bind lock is held");
  }
  LineClosure old;
  LineSwapClosure(s->closure, code, env, &old.code); KRAKEN_LINE_AFTER_SWAP(s, code, &old)
  SpinRelease64(&s->lock); KRAKEN_LINE_TORN_FAULT()
  // The timer line runs only while bound: its entry is queued by the first
  // rebind with code != 0 (a later one keeps its period going) and taken
  // out by one with code 0. On the owner, interrupts masked, as the queue
  // wants.
  if (s == gTimerLine) {
    if (code == 0) {
      TimerRemove(&gTimerLineEntry);
    } else if (gTimerLineEntry.queued == 0) {
      TimerInsert(&gTimerLineEntry, rdtsc() + gTimerLinePeriod);
    }
  }
  // The wake, after the closure's store and the lock's release: taken
  // below, before rebind returns, if interrupts were unmasked at the call.
  LineWake(s);
  IrqRestore(rflags);
  return old;
}

// DOMAINS K6b and the unit-end quiesce (line_x64.h): at the file's end.
// Every image: the quiesce at the unit's end unbinds the lines it stops.
void LineUnbind(LineSlot* s) {
#if defined(KRAKEN_LINE_STOP_TEST) && KRAKEN_LINE_STOP_TEST == 2
  { uint64_t was[2]; LineSwapClosure(s->closure, 0, 0, was); return; }  // the negative control: a bare swap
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
  LineSwapClosure(s->closure, 0, 0, &old.code);
  SpinRelease64(&s->lock);
  PreemptHoldExit();  // after the release
}

// At the file's end: lines follow their binder (line_x64.h).
// Each CPU's LineEntry record (entry.asm): its XSAVE area's address, then
// the handler's saved rsp.
extern "C" uint64_t gLineCpu[2 * kMaxCpus];
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
extern Cpu gCpus[kMaxCpus];     // stub_x64.cc: lapic_id, a move's destination

void LineCpusSetup() {
  const uint64_t bytes = XsaveAreaBytes();
  if (bytes > gLineXsaveAreaBytes) PANIC("LineCpusSetup: the XSAVE area is too small");
  // The BSP's record holds gLineXsaveArea (entry.asm). Each AP gets zeroed,
  // identity-mapped pages of the boot carve (BootCarvePages: from frames,
  // or the bump if none), written here before WakeupAPs, as the gCpus
  // records are.
  for (uint32_t i = 1; i < gCpuCount; ++i) gLineCpu[2 * i] = BootCarvePages((bytes + 4095) / 4096);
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
static bool SwapHeld(LineSlot* s, uint64_t code, uint64_t env, LineClosure* old, bool moved) {
  LineClosure was;
  LineSwapClosure(s->closure, code, env, &was.code);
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

// A CpuCall's in is {slot, code, env}; its out is {status, old code, old env}.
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
  LineSwapClosure(s->closure, 0, 0, &out[1]);  // runs nothing until the install
  if (s == gTimerLine && gTimerLineEntry.queued != 0) TimerRemove(&gTimerLineEntry);
#if !(defined(KRAKEN_LINE_PLACE_TEST) && KRAKEN_LINE_PLACE_TEST == 2)  // no_moving: the negative control
  OrdStore64(&s->moving, 1);  // a routine: LineStormCount reads it without the lock
#endif
  SpinRelease64(&s->lock);
  IrqRestore(rflags);
  out[0] = kDone;
}

// A kLineFixed line's rebind, on its CPU: as SccRtRebind's
// tail; the wake is taken after this handler's end.
static void RebindThereFn(const uint64_t in[3], uint64_t out[3]) {
  auto* s = reinterpret_cast<LineSlot*>(in[0]);
  uint64_t rflags;
  if (!TakeAsOwner(s, out, &rflags)) return;
  LineClosure old{0, 0};
  if (SwapHeld(s, in[1], in[2], &old, false)) {
    out[0] = kTorn;  // the binder ends the unit
  } else {
    LineRebound(s, in[1]);
    out[0] = kDone;
  }
  out[1] = old.code;
  out[2] = old.env;
  IrqRestore(rflags);
}

// Step 3 of a move: runs nothing. Its call returns only after every
// interrupt the old remapping entry sent has run on the old CPU.
static void DrainFn(const uint64_t[3], uint64_t[3]) {}

// SccRtRebind, after its checks (KRAKEN_LINE_REBIND_SMP): on the line's CPU in place,
// else the move (line_x64.h) or, for a kLineFixed line, the
// rebind on its CPU by CpuCall. owner and moving are read under the lock;
// route is set at boot.
LineClosure LineRebindSmp(LineSlot* s, uint64_t code, uint64_t env) {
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
      if (moving != 0) {  // another binder's move: wait for its install
        __asm__ volatile("pause");
        continue;
      }
      if (s->route == kLineFixed) {
        CpuCall(static_cast<uint32_t>(owner), &RebindThereFn, a0, code, env, out);
        if (out[0] == kTorn) refuse("the device was torn down during the rebind");
        if (out[0] == kDone) return LineClosure{out[1], out[2]};
        __asm__ volatile("pause");
        continue;
      }
      CpuCall(static_cast<uint32_t>(owner), &MoveOutFn, a0, code, env, out);
      if (out[0] != kDone) {
        __asm__ volatile("pause");
        continue;
      }
      old = LineClosure{out[1], out[2]};  // MoveOutFn's swap out, before DrainFn's answer
      if (s->route == kLineIrte) {
        DevMemRetargetIrte(s->route_f, s->route_handle, gCpus[self].lapic_id);
        CpuCall(static_cast<uint32_t>(owner), &DrainFn, 0, 0, 0, out);
      }
      rflags = BindLockIrq(s);
      s->owner = self;
      OrdStore64(&s->moving, 0);
      moved = true;
    }
    const bool torn = SwapHeld(s, code, env, &old, moved);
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

#if defined(KRAKEN_GC_MARKER_TEST) && KRAKEN_GC_MARKER_TEST == 2
// The marker's kernel roots (marker_roots_x64.cc): line i's slot, or null
// past the lines made so far.
LineSlot* LineSlotAt(uint64_t i) { return i < OrdLoad64(&gLineCount) ? &gLineSlots[i] : nullptr; }
#endif
