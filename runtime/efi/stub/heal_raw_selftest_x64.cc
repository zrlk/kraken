/*
 * Kraken EFI stub, x86-64: the heal self-test without DOMAINS (build.sh COLOURS=1 HEAL_SELFTEST=1;
 * qemu_smoke.py --colours --heal-test), in place of the raw unit's main thread. Slot 38 is not in
 * a non-DOMAINS unit's table, so the probe calls the leaf's routine word, SccKabiLeaf38, itself,
 * as a unit's call through its table would: an assembler probe (RawHealProbe) that masks
 * interrupts, paints 1 KiB below the stack pointer, makes the call with rsp 16-aligned, and
 * measures how deep the call wrote and where rsp came back. The cycle is a C-built heap published
 * by HealCycleBegin in count mode, with no bitmaps and no logs (null pointers: count mode never
 * reads them); its colour is the phase's, PhaseGood(). One line per check,
 * "heal raw: <check>: ok" or ": FAILED", then "heal raw self-test ok" or "... FAILED (n)", and the
 * exit status (the failures). Built without GC_VERIFY: t18 changes this thread's bad mask, and
 * t19 flips the phase, each with interrupts masked and undone before they are unmasked.
 * HEAL_FAULT=n: then one call that must end the unit with slot 38's fault frame from the probe's
 * call site (printed first): 1 kind 3, 5 the cycle closed (colour nonzero, open bit clear), 6 a
 * slot outside the heap, 7 kind 1, 8 kind 2, 9 a nonzero record argument; or one HealCycleBegin
 * that must PANIC (10, begun while open) or be refused (11, a colour that is not the phase's).
 * HEAL_NEG=fs_colour: t18 and t19 FAIL (the thread's colour is neither the phase's nor the flip's). HEAL_NEG=open_ignored: with HEAL_FAULT=5 the slot returns.
 */
#include "debug.h"
#include "heal_x64.h"
#include "runtime_x64.h"
#include "stub.h"         // memset
#include "windows_x64.h"  // kColourMask, kColourShift
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages
#include "ord_x64.h"  // IrqSaveCli, IrqRestore

#if defined(KRAKEN_HEAL_SELFTEST) && KRAKEN_HEAL_SELFTEST

// The probe's words (RawHealProbe below).
extern "C" {
const void* gRawProbeFn;
uint64_t gRawProbeArgs[5];
uint64_t gRawProbeRes[2];
uint64_t gRawProbeStack;  // 0: this stack; else the stack top to run the call on
uint64_t gRawProbeDepth, gRawProbeRspDiff;
// sysv (KRAKEN_SCC_ABI): the probe and the leaf clobber rdi and rsi, callee-saved under the target's default ABI.
KRAKEN_SCC_ABI void RawHealProbe();
void RawHealProbeSite();  // the probe's return address (a label)
}
__asm__(".text\n.globl RawHealProbe\nRawHealProbe:\n"
        "  pushq %rbx\n  pushq %rbp\n  pushfq\n  cli\n  movq %rsp, %rbx\n"
        "  movq gRawProbeStack(%rip), %rax\n  testq %rax, %rax\n  jz 1f\n  movq %rax, %rsp\n"
        "1:\n  andq $-16, %rsp\n  movq %rsp, %rbp\n  leaq -1024(%rsp), %rdi\n"
        "  movabsq $0x5A5A5A5A5A5A5A5A, %rax\n"
        "2:\n  movq %rax, (%rdi)\n  addq $8, %rdi\n  cmpq %rbp, %rdi\n  jb 2b\n"
        "  movq gRawProbeArgs(%rip), %rdi\n  movq gRawProbeArgs+8(%rip), %rsi\n  movq gRawProbeArgs+16(%rip), %rdx\n"
        "  movq gRawProbeArgs+24(%rip), %rcx\n  movq gRawProbeArgs+32(%rip), %r8\n  movq gRawProbeFn(%rip), %r10\n"
        "  call *%r10\n.globl RawHealProbeSite\nRawHealProbeSite:\n"
        "  movq %rax, gRawProbeRes(%rip)\n  movq %rdx, gRawProbeRes+8(%rip)\n"
        "  movq %rsp, %r11\n  subq %rbp, %r11\n  movq %r11, gRawProbeRspDiff(%rip)\n"
        "  leaq -1024(%rbp), %rdi\n  movabsq $0x5A5A5A5A5A5A5A5A, %rax\n"
        "3:\n  cmpq %rbp, %rdi\n  jae 4f\n  cmpq %rax, (%rdi)\n  jne 4f\n  addq $8, %rdi\n  jmp 3b\n"
        "4:\n  movq %rbp, %r11\n  subq %rdi, %r11\n  movq %r11, gRawProbeDepth(%rip)\n"
        "  movq %rbx, %rsp\n  popfq\n  popq %rbp\n  popq %rbx\n  ret\n");

namespace {
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
constexpr uint64_t kHeapPages = 4;
constexpr uint64_t kCanary = 0xC3C3C3C3C3C3C3C3ull;

uint32_t gFailed = 0;
void Check(const char* what, bool ok) {
  DisplayString("heal raw: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  return t;
}

uint64_t gLo, gHi;
HealLogEntry* gNoLogs[kHealCpus];  // all null: count mode reads no log
uint64_t gBadColour;               // a colour that is not the phase's (the word's stale colour)

bool Publish(uint64_t good) {
  HealCycleDesc d;
  d.lo = gLo;
  d.hi = gHi;
  d.bases = nullptr;
  d.marks = nullptr;
  d.grey = nullptr;
  d.start = 0;
  d.good = good;
  d.push = kHealPushCount;
  d.cap = 0;
  d.logs = gNoLogs;
  HealRoundWitness();  // this thread is the only healer: no heal of an ended cycle runs
  return HealCycleBegin(d);
}
// One call of slot 38's routine word; the slot is base - 16, base carries a stale colour.
SccRtPair Heal(uint64_t kind, uint64_t slot, uint64_t w0, uint64_t w1, uint64_t stack = 0) {
  gRawProbeFn = reinterpret_cast<const void*>(&SccKabiLeaf38);
  gRawProbeArgs[0] = kind;
  gRawProbeArgs[1] = (slot + 16) | gBadColour;
  gRawProbeArgs[2] = 16;
  gRawProbeArgs[3] = w0;
  gRawProbeArgs[4] = w1;
  gRawProbeStack = stack;
  RawHealProbe();
  return SccRtPair{gRawProbeRes[0], gRawProbeRes[1]};
}
uint64_t Obj(uint64_t i) { return gLo + 16 + 32 * i; }  // the i-th object's base (every 32 bytes)
}  // namespace

KRAKEN_SCC_ABI void HealRawSelfTestMain(uint64_t, const SccStartBlock*) {
  DisplayString("heal raw: checks start\n");
  const uint64_t good = PhaseGood();
  const uint64_t other = good == (uint64_t{1} << kColourShift) ? uint64_t{2} << kColourShift : uint64_t{1} << kColourShift;
  for (uint64_t c = 1; c <= 4; c <<= 1)  // a stale colour: neither the phase's nor the flip's
    if ((c << kColourShift) != good && (c << kColourShift) != other) gBadColour = c << kColourShift;
  gLo = AllocatePages(kHeapPages);
  gHi = gLo + kHeapPages * 4096;
  memset(reinterpret_cast<void*>(gLo), 0, kHeapPages * 4096);
  for (auto& l : gNoLogs) l = nullptr;
  uint64_t cells = gLo + (kHeapPages - 1) * 4096;  // the slots healed (16-aligned granules), in the heap
  auto cell = [&](uint64_t i) { return cells + 16 * i; };
  auto at = [](uint64_t s) { return HealLoad64(reinterpret_cast<const uint64_t*>(s)); };
  auto put = [](uint64_t s, uint64_t v) { HealStore64(reinterpret_cast<uint64_t*>(s), v); };
  const uint64_t bad = gBadColour;

  Check("t0 before the first begin the phase word is closed with a nonzero colour (rule C0)",
        !PhaseOpen() && good != 0);
  Publish(good);
  Check("t0b after begin the phase word is open, its colour unchanged", PhaseOpen() && PhaseGood() == good);
  // t1: kind 0, rec 0: v' = a | PhaseGood(), one count push, one write.
  uint64_t o1 = Obj(1), s1 = cell(1);
  put(s1, o1 | bad);
  SccRtPair r1 = Heal(0, s1, o1 | bad, 0);
  HealCounts c1 = HealCountsNow();
  Check("t1 kind 0 rec 0: v' = a | PhaseGood(), the slot written, one count push",
        r1.a == (o1 | good) && r1.b == 0 && at(s1) == (o1 | good) && c1.calls == 1 && c1.pushes == 1 &&
            c1.writes == 1 && c1.outside == 0);
  // t11 (stack bound): measured on t1's call.
  Check("t11 the call wrote at most 8 + 256 bytes below the caller's rsp, and rsp came back unchanged",
        gRawProbeDepth <= 8 + kHealLeafStack && gRawProbeDepth >= 8 && gRawProbeRspDiff == 0);
  // t6: a lost cmpxchg returns the slot's current word, nothing written.
  uint64_t o6 = Obj(6), s6 = cell(6);
  put(s6, o1 | good);
  SccRtPair r6 = Heal(0, s6, o6 | bad, 0);
  HealCounts c6 = HealCountsNow();
  Check("t6 a lost cmpxchg returns the slot's word; nothing written",
        r6.a == (o1 | good) && at(s6) == (o1 | good) && c6.cas_lost == 1 && c6.writes == 1);
  // t7: a misaligned word and a word outside the heap are healed and written, not pushed (counted
  // outside); a null word stays null, no push.
  uint64_t s7 = cell(7), s7b = cell(8), s7c = cell(9);
  uint64_t outside = reinterpret_cast<uint64_t>(&gFailed) & ~uint64_t{7};
  put(s7, (o1 + 4) | bad);
  put(s7b, outside | bad);
  put(s7c, bad);
  SccRtPair r7 = Heal(0, s7, (o1 + 4) | bad, 0);
  SccRtPair r7b = Heal(0, s7b, outside | bad, 0);
  SccRtPair r7c = Heal(0, s7c, bad, 0);
  HealCounts c7 = HealCountsNow();
  Check("t7 a misaligned word and a word outside the heap: healed, written, counted outside; a null word stays 0",
        r7.a == ((o1 + 4) | good) && at(s7) == ((o1 + 4) | good) && r7b.a == (outside | good) &&
            at(s7b) == (outside | good) && r7c.a == 0 && at(s7c) == 0 && c7.outside == c6.outside + 2 &&
            c7.pushes == c6.pushes);
  // t13: handler context (rsp on this CPU's interrupt stack, IST 1): no fault (nothing read from %fs).
  uint64_t ist = readgsqword(offsetof(Cpu, isr_stack_top));
  uint64_t o13 = Obj(13), s13 = cell(13);
  put(s13, o13 | bad);
  SccRtPair r13 = Heal(0, s13, o13 | bad, 0, ist - 2048);
  Check("t13 on the interrupt stack a heal is served: healed, written",
        r13.a == (o13 | good) && at(s13) == (o13 | good));
  // t12: the leaf is no scheduling point: the reschedule flag stays as it was.
  uint64_t o12 = Obj(12), s12 = cell(12);
  put(s12, o12 | bad);
  uint64_t parks = readgsqword(offsetof(Cpu, park_calls));
  uint64_t f12 = IrqSaveCli();
  writegsqword(offsetof(Cpu, resched), 1);
  SccRtPair r12 = Heal(0, s12, o12 | bad, 0);
  uint64_t still = readgsqword(offsetof(Cpu, resched));
  writegsqword(offsetof(Cpu, resched), 0);
  IrqRestore(f12);
  Check("t12 with the reschedule flag set the heal returns with it still set, no park, the slot healed",
        still == 1 && readgsqword(offsetof(Cpu, park_calls)) == parks && r12.a == (o12 | good) &&
            at(s12) == (o12 | good));
  // t17: the heap's first and last slots are healable (the slot test is [lo, hi)).
  uint64_t o17 = Obj(17), o18 = Obj(18);
  put(gLo, o17 | bad);
  SccRtPair r17 = Heal(0, gLo, o17 | bad, 0);
  put(gHi - 8, o18 | bad);
  SccRtPair r18 = Heal(0, gHi - 8, o18 | bad, 0);
  Check("t17 the heap's first and last slots are healed and written",
        r17.a == (o17 | good) && at(gLo) == (o17 | good) && r18.a == (o18 | good) && at(gHi - 8) == (o18 | good));
  // t18: the colour is the phase's, never the running thread's (its bad mask set to another colour).
  uint64_t o18b = Obj(19), s18 = cell(18);
  put(s18, o18b | bad);
  SccTcb* me = Self();
  uint64_t f18 = IrqSaveCli();
  const uint64_t mask = me->bad_mask;
  me->bad_mask = kColourMask & ~other;  // this thread's good colour: other
  const uint64_t thread_good = GoodColourOf(me->bad_mask);
  SccRtPair r18b = Heal(0, s18, o18b | bad, 0);
  me->bad_mask = mask;  // restored before interrupts are unmasked (no dispatch saw it)
  IrqRestore(f18);
  Check("t18 with the thread's good colour not the phase's the heal colours with PhaseGood()",
        thread_good != good && r18b.a == (o18b | good) && at(s18) == (o18b | good));
  // t19: a flip while the cycle is open keeps it open; the heal takes the new colour; flipped back.
  uint64_t o19 = Obj(20), s19 = cell(19);
  put(s19, o19 | bad);
  uint64_t f19 = IrqSaveCli();
  PhasePublish(other);
  const bool open19 = PhaseOpen(), good19 = PhaseGood() == other, prev19 = PhasePrevGood() == good;
  SccRtPair r19 = Heal(0, s19, o19 | bad, 0);
  PhasePublish(good);  // back, before interrupts are unmasked (no dispatch saw the flip)
  IrqRestore(f19);
  Check("t19 a flip while open: the open bit kept, the previous colour recorded, the heal colours with the new phase",
        open19 && good19 && prev19 && r19.a == (o19 | other) && at(s19) == (o19 | other) && PhaseOpen() &&
            PhaseGood() == good);
  // t20: count mode touches no memory outside the slot (null bitmaps and logs; canaries around it).
  uint64_t o20 = Obj(21), s20 = cell(24);
  for (uint64_t i = 0; i < 16; ++i) put(s20 - 64 + 8 * i, kCanary);
  put(s20, o20 | bad);
  HealCounts c20a = HealCountsNow();
  SccRtPair r20 = Heal(0, s20, o20 | bad, 0);
  HealCounts c20 = HealCountsNow();
  bool canaries = true;
  for (uint64_t i = 0; i < 16; ++i)
    if (s20 - 64 + 8 * i != s20) canaries = canaries && at(s20 - 64 + 8 * i) == kCanary;
  Check("t20 count mode: the slot healed, one push counted, the 15 words around it unchanged",
        r20.a == (o20 | good) && at(s20) == (o20 | good) && c20.pushes == c20a.pushes + 1 && canaries);
  HealCycleEnd();
  // t21: count mode with logs = nullptr (heal_x64.h allows it): Begin reads no log pointer.
  {
    HealCycleDesc d;
    d.lo = gLo;
    d.hi = gHi;
    d.bases = nullptr;
    d.marks = nullptr;
    d.grey = nullptr;
    d.start = 0;
    d.good = good;
    d.push = kHealPushCount;
    d.cap = 0;
    d.logs = nullptr;
    HealRoundWitness();
    const bool begun = HealCycleBegin(d);
    uint64_t o21 = Obj(22), s21 = cell(25);
    put(s21, o21 | bad);
    SccRtPair r21 = Heal(0, s21, o21 | bad, 0);
    HealCounts c21 = HealCountsNow();
    Check("t21 count mode with no logs: begun, the slot healed and written, one push counted",
          begun && r21.a == (o21 | good) && at(s21) == (o21 | good) && c21.pushes == 1 && c21.writes == 1);
  }
  HealCycleEnd();
  Check("t0c after end the phase word is closed, its colour unchanged (rule C0)", !PhaseOpen() && PhaseGood() == good);

  if (gFailed == 0) {
    DisplayString("heal raw self-test ok\n");
  } else {
    DisplayString("heal raw self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
#if defined(KRAKEN_HEAL_FAULT)
  if (gFailed == 0) {
    uint64_t f = KRAKEN_HEAL_FAULT;
    if (f != 5 && f != 11) Publish(good);
    if (f == 10 || f == 11) {
      DisplayString("heal raw: begin probe: case ");
      DisplayUint64(f);
      DisplayString("\n");
      const uint64_t refused = HealBeginRefusals();
      const bool begun = Publish(f == 10 ? good : other);  // 10 must PANIC, 11 must be refused
      if (!begun && HealBeginRefusals() == refused + 1 && !PhaseOpen()) {
        DisplayString("heal raw: begin probe: refused, counted, nothing published\n");
      } else {
        DisplayString("heal raw: begin probe: the begin returned\n");
      }
    } else {
      DisplayString("heal raw: fault probe: case ");
      DisplayUint64(f);
      DisplayString(", call site ");
      DisplayUint64(reinterpret_cast<uint64_t>(&RawHealProbeSite));
      DisplayString("\n");
      uint64_t o = Obj(40), s = cell(40);
      put(s, o | bad);
      if (f == 1) Heal(3, s, o | bad, 0);
      if (f == 5) Heal(0, s, o | bad, 0);
      if (f == 6) Heal(0, outside, o | bad, 0);  // kernel memory
      if (f == 7) Heal(1, s, 0, o | bad);
      if (f == 8) Heal(2, s, 0, o | bad);
      if (f == 9) Heal(0, s, o | bad, gLo);
      DisplayString("heal raw: fault probe: the slot returned\n");
    }
  }
#endif
  reinterpret_cast<ExitFn>(const_cast<void*>(gKabi.routine[kSccRtExitProcess]))(gFailed);
  for (;;) {
  }
}

#endif
