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
 * LOS=1: after t21's End, hl1-hl2 on objects of the large-object space (HeapLosAlloc, HeapLosPublish), in a
 * count cycle of their own; HEAL_FAULT=15 a slot past the object's pages in its L slot, 16 a slot in a
 * Retired L slot (each slot 38's fault frame, as 6). With the marker (KRAKEN_MARKER), ml1-ml7 after r6 (and after
 * the mark probes), before m7. HEAL_NEG=heal_outside: hl1's heal faults. HEAL_NEG=no_hdr_test: ml3, ml4 FAIL.
 */
#include "debug.h"
#include "heal_x64.h"
#include "runtime_x64.h"
#include "stub.h"         // memset
#include "windows_x64.h"  // kColourMask, kColourShift
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages
#include "ord_x64.h"  // IrqSaveCli, IrqRestore
#include "zero_x64.h"  // ZeroNewBlock, ZeroRun: the refills with the zero wait
#if defined(KRAKEN_LOS) && KRAKEN_LOS
#include "heap_x64.h"  // HeapLosAlloc, HeapLosPublish, HeapLosRelease, HeapLBase, kHeapPageBytes
#endif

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
#if defined(KRAKEN_LOS) && KRAKEN_LOS
// A Live L object of `pages` 2 MiB pages, its header at its first byte (as the self-test's objects): its
// first byte, or 0.
uint64_t LosObject(uint64_t pages) {
  uint64_t wait = 0;
  const uint64_t b = HeapLosAlloc(pages * kHeapPageBytes, &wait);
  if (b != 0) HeapLosPublish(b, b);
  return b;
}
// The count cycle's L checks (count mode: an L base of a Live slot is a push, any other outside).
void HealLosSelfTest(uint64_t good, uint64_t bad, uint64_t cells) {
  auto at = [](uint64_t s) { return HealLoad64(reinterpret_cast<const uint64_t*>(s)); };
  auto put = [](uint64_t s, uint64_t v) { HealStore64(reinterpret_cast<uint64_t*>(s), v); };
  const uint64_t b1 = LosObject(1);
  const bool begun = b1 != 0 && Publish(good);
  const uint64_t a1 = b1 + 8, s1 = b1 + 4096;  // a slot inside the object, a page into it
  put(s1, a1 | bad);
  DisplayString("heal raw: L probe: call site ");  // HEAL_NEG=heal_outside: hl1's heal faults from here
  DisplayUint64(reinterpret_cast<uint64_t>(&RawHealProbeSite));
  DisplayString("\n");
  const HealCounts c0 = HealCountsNow();
  const SccRtPair r1 = Heal(0, s1, a1 | bad, 0);
  const HealCounts c1 = HealCountsNow();
  Check("hl1 a slot inside a Live L object heals (write-back, one push of an L base)",
        begun && r1.a == (a1 | good) && at(s1) == (a1 | good) && c1.pushes == c0.pushes + 1 &&
            c1.writes == c0.writes + 1 && c1.outside == c0.outside);
  const bool released = b1 != 0 && HeapLosRelease(b1) == kHeapPageBytes;
  const uint64_t s2 = cells + 16 * 41;
  put(s2, a1 | bad);
  const SccRtPair r2 = Heal(0, s2, a1 | bad, 0);
  const HealCounts c2 = HealCountsNow();
  Check("hl2 an L base that is not a Live slot's pushes nothing (outside)",
        released && r2.a == (a1 | good) && at(s2) == (a1 | good) && c2.pushes == c1.pushes &&
            c2.outside == c1.outside + 1);
  HealCycleEnd();
}
#endif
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
  if (!Publish(good)) Check("t0a the count cycle is begun", false);  // a refused begin fails, never continues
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
  ThreadMaskSet(me, kColourMask & ~other);  // this thread's good colour: other
  const uint64_t thread_good = GoodColourOf(me->bad_mask);
  SccRtPair r18b = Heal(0, s18, o18b | bad, 0);
  ThreadMaskSet(me, mask);  // restored before interrupts are unmasked (no dispatch saw it)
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
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  HealLosSelfTest(good, bad, cells);  // LOS=1: hl1-hl2
#endif
  KRAKEN_HEAL_MARK_SELFTEST(good, bad);  // the mark-mode heal's checks (the marker with COLOURS=1)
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
    if (f != 5 && f != 11 && !Publish(good)) Check("fault: the count cycle is begun", false);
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
#if defined(KRAKEN_LOS) && KRAKEN_LOS
      if (f == 15) {  // three pages in a slot of four: the slot just past the third page
        const uint64_t b = LosObject(3);
        if (b != 0) Heal(0, b + 3 * kHeapPageBytes, o | bad, 0);
      }
      if (f == 16) {  // a slot in a Retired L slot (released: unmapped, its frames held until its tag)
        const uint64_t b = LosObject(1);
        if (b != 0 && HeapLosRelease(b) != 0) Heal(0, b + 4096, o | bad, 0);
      }
#endif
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

#if defined(KRAKEN_HEAL_SELFTEST) && KRAKEN_HEAL_SELFTEST && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
// The mark-mode heal's checks (heal_mark_x64.h), after t21's End: a mark cycle over S itself
// (HealMarkBegin's descriptor). The old objects and every slot are carved from this CPU's block
// before the TAMS record; the young objects lie in the groups this CPU takes after it. One line per
// check, as above (Check, the same failure count).
#include "heap_x64.h"  // HeapSBase, kBlockBytes

namespace {
constexpr uint64_t kMarkGen = 1;  // the self-test's one generation
#if defined(KRAKEN_LOS) && KRAKEN_LOS
// The global index of the L slot whose first byte is b (heap_x64.h's geometry).
uint64_t LosSlotIndex(uint64_t b) {
  const uint64_t off = b - HeapLBase(), j = off >> kLosRegionShift;
  return LosSlotsBelow(static_cast<unsigned>(j)) + ((off & (kLosRegionBytes - 1)) >> (21 + j));
}
// The L mark bit of slot index s in generation gen's set.
uint64_t LosBitIn(uint64_t gen, uint64_t s) { return HealLoad64(&HealMarkLosBitsOf(gen)[s / 64]) >> (s % 64) & 1; }
#endif

uint64_t At(uint64_t s) { return HealLoad64(reinterpret_cast<const uint64_t*>(s)); }
void Put(uint64_t s, uint64_t v) { HealStore64(reinterpret_cast<uint64_t*>(s), v); }
// The mark bit of the object whose base is a (its header a - 8).
uint64_t MarkBitOf(uint64_t a) {
  const uint64_t k = (a - 8 - HeapSBase()) / 8;
  return HealLoad64(&HealMarkBits()[k / 64]) >> (k % 64) & 1;
}
// The entries naming a in every CPU's log (the thread may move between CPUs).
uint64_t LogEntriesOf(uint64_t a) {
  uint64_t hits = 0;
  for (uint64_t c = 0; c < kHealCpus; ++c) {
    uint64_t n = 0;
    const HealLogEntry* log = HealMarkLog(c, &n);
    for (uint64_t i = 0; log != nullptr && i < n; ++i) hits += log[i].a == a && log[i].rec == 0 ? 1 : 0;
  }
  return hits;
}
// n bytes (16-aligned) of this CPU's block, bumped as SccRtAlloc's place would; 0 if no room.
uint64_t Carve(uint64_t n) {
  const uint64_t fl = IrqSaveCli();
  AllocBlock* b = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  uint64_t cur = OrdLoad64(&b->cur);
  const bool room = OrdLoad64(&b->lim) - cur >= n || (ZeroNewBlock(n) && (cur = OrdLoad64(&b->cur), true));
  if (room) OrdStore64(&b->cur, cur + n);
  IrqRestore(fl);
  return room ? cur : 0;
}
// The mark bit of a in generation gen's set (heal_mark_x64.h, HealMarkBitsOf).
uint64_t MarkBitIn(uint64_t gen, uint64_t a) {
  const uint64_t k = (a - 8 - HeapSBase()) / 8;
  return HealLoad64(&HealMarkBitsOf(gen)[k / 64]) >> (k % 64) & 1;
}
// The log entries of generation gen's set, every CPU.
uint64_t LogNOf(uint64_t gen) {
  uint64_t t = 0;
  for (uint64_t c = 0; c < kHealCpus; ++c) {
    uint64_t n = 0;
    (void)HealMarkLogOf(gen, c, &n);
    t += n;
  }
  return t;
}
// A colour bit of kColourMask that is neither x nor y.
uint64_t OtherColour(uint64_t x, uint64_t y) {
  for (uint64_t b = kColourMask & -kColourMask; (b & kColourMask) != 0; b <<= 1) {
    if (b != x && b != y) return b;
  }
  return 0;
}
// A new group for this CPU (HeapCpuNewBlock of a whole block, after 16 bytes of the current one so
// that it cannot serve): its start, or 0. The Place hook runs in it.
uint64_t FreshGroup() {
  const uint64_t fl = IrqSaveCli();
  AllocBlock* b = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  const uint64_t cur = OrdLoad64(&b->cur);
  if (cur != 0 && OrdLoad64(&b->lim) - cur >= 16) OrdStore64(&b->cur, cur + 16);
  const bool ok = ZeroNewBlock(kBlockBytes);
  const uint64_t start = readgsqword(offsetof(Cpu, block_start));
  IrqRestore(fl);
  return ok ? start : 0;
}
}  // namespace

void HealMarkSelfTest(uint64_t good, uint64_t bad) {
  const uint64_t old = Carve(4096);  // old objects at old + 16 + 32i, slots from old + 2048
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  // ml1-ml7's old L objects, published before HealMarkBegin (no set: never young): one page, two pages
  // (ml3, ml4), and one to be released (ml6).
  const uint64_t lb1 = LosObject(1), lb2 = LosObject(2), lb3 = LosObject(1);
#endif
  auto slot = [&](uint64_t i) { return old + 2048 + 16 * i; };
  auto heal = [&](uint64_t i, uint64_t o) {
    Put(slot(i), o | bad);
    const SccRtPair r = Heal(0, slot(i), o | bad, 0);
    return r.a == (o | good) && At(slot(i)) == (o | good);
  };
  auto healc = [&](uint64_t i, uint64_t o, uint64_t col) {  // under the phase colour col
    Put(slot(i), o | bad);
    const SccRtPair r = Heal(0, slot(i), o | bad, 0);
    return r.a == (o | col) && At(slot(i)) == (o | col);
  };
  HealRoundWitness();  // this thread is the only healer
  const bool begun = HealMarkBegin(kMarkGen);
  Check("m0 the mark cycle over S is begun (HealMarkBegin) with a block carved", old != 0 && begun && PhaseOpen());
  const uint64_t o1 = old + 16;
  const bool h1 = heal(0, o1);
  HealCounts c1 = HealCountsNow();
  Check("m1 a white old object: healed, its bit set, one log entry, one push",
        h1 && MarkBitOf(o1) == 1 && LogEntriesOf(o1) == 1 && c1.pushes == 1 && c1.dups == 0 && c1.outside == 0);
  const bool h2 = heal(1, o1);
  HealCounts c2 = HealCountsNow();
  Check("m2 the same object again: healed, a dup, no second entry",
        h2 && LogEntriesOf(o1) == 1 && c2.dups == 1 && c2.pushes == 1);
  const uint64_t outside = reinterpret_cast<uint64_t>(&gFailed) & ~uint64_t{15};
  const bool h3 = heal(2, outside);
  HealCounts c3 = HealCountsNow();
  Check("m3 a word outside S: healed, counted outside, no push", h3 && c3.outside == 1 && c3.pushes == 1);
  HealMarkArm(kMarkGen);
  const uint64_t o4 = old + 48;
  const bool h4 = heal(3, o4), h5 = heal(4, o4);
  const uint64_t late45 = HealMarkLate();
  HealMarkDisarm();
  const uint64_t o6 = old + 80;
  const bool h6 = heal(5, o6);
  Check("m4 armed: a white object counts one late mark, its second heal none; disarmed: none",
        h4 && h5 && h6 && late45 == 1 && HealMarkLate() == 1 && MarkBitOf(o4) == 1 && MarkBitOf(o6) == 1);
  HealMarkTams(kMarkGen);
  const uint64_t f5 = IrqSaveCli();
  HealMarkPlace();  // as Place's entry: this CPU's TAMS in the block carved above
  IrqRestore(f5);
  const uint64_t y5 = Carve(32), o7 = y5 + 16, o9 = old + 112;
  const uint64_t pushes7 = HealCountsNow().pushes;
  const bool h7 = y5 != 0 && heal(6, o7), h9 = heal(8, o9);
  Check("m5 the TAMS record at the first Place: an object past it is young (no bit, no push), one before it marks",
        h7 && h9 && MarkBitOf(o7) == 0 && HealMarkYoungCount() == 1 && HealCountsNow().pushes == pushes7 + 1 &&
            MarkBitOf(o9) == 1 && LogEntriesOf(o9) == 1);
  const uint64_t g2 = FreshGroup(), o8 = g2 + 16;
  const bool h8 = g2 != 0 && g2 != (old & ~(kBlockBytes - 1)) && heal(7, o8);
  Check("m6 a group taken after HealMarkTams (HeapTakeBlock's stamp) is young from its start",
        h8 && MarkBitOf(o8) == 0 && HealMarkYoungCount() == 2);
  const uint64_t f8 = IrqSaveCli();
  const uint64_t run = ZeroRun(2 * kBlockBytes);  // two groups (HeapAllocRun's stamp)
  IrqRestore(f8);
  const uint64_t o10 = run + 16, o11 = run + kBlockBytes + 16;
  const bool h10 = run != 0 && heal(9, o10) && heal(10, o11);
  Check("m8 a run taken after HealMarkTams is young in each of its groups",
        h10 && MarkBitOf(o10) == 0 && MarkBitOf(o11) == 0 && HealMarkYoungCount() == 4);
  // r1-r4: the next generations (HealMarkRollover), set A (good, kMarkGen) -> set B (cb, rg1) -> set A
  // (good again, rg2), interrupts masked from the first rollover to the publish back to good (no
  // dispatch sees a flip, as t19); this thread is the only healer and the marker (its drained counts).
  const uint64_t cb = OtherColour(good, 0), rg1 = kMarkGen + 1, rg2 = kMarkGen + 2;
  const uint64_t fr = IrqSaveCli();
  HealMarkRollover(rg1, cb, LogNOf(kMarkGen), 0);
  const uint64_t dups1 = HealCountsNow().dups;
  const bool hr1 = heal(11, o1);  // the phase is still good: set A, where o1 is marked (a dup)
  const bool r1 = hr1 && HealCountsNow().dups == dups1 + 1 && MarkBitIn(rg1, o1) == 0 && LogNOf(rg1) == 0;
  PhasePublish(cb);
  const uint64_t na = LogNOf(kMarkGen);
  const bool hr2 = healc(12, o1, cb);  // set B: o1 white there
  const bool r2 = hr2 && MarkBitIn(rg1, o1) == 1 && LogNOf(rg1) == 1 && LogNOf(kMarkGen) == na;
  // r5: a run of one group taken before HealMarkTams(rg1) is not this CPU's block (HealMarkTake's
  // is_block), so the TAMS record lands in the open block and an object bumped there after it is young.
  const uint64_t runs5 = HeapCountsOf(ThisCpuIndex()).runs;
  const uint64_t run5 = ZeroRun(kRunThreshold + 16);  // one group (B/2 < bytes <= B), masked (fr)
  const uint64_t nrun5 = HeapCountsOf(ThisCpuIndex()).runs - runs5;
  const uint64_t blk5 = readgsqword(offsetof(Cpu, block_start));  // the open block, taken in kMarkGen
  HealMarkTams(rg1);
  HealMarkPlace();  // as Place's entry: this CPU's TAMS for rg1 in its open block, not in run5
  const uint64_t yr5 = Carve(32), or5 = yr5 + 16;  // bumped in the open block after the TAMS record
  const bool hr5 = run5 != 0 && yr5 != 0 && run5 != blk5 && (yr5 & ~(kBlockBytes - 1)) == blk5 &&
                   healc(17, or5, cb);
  const uint64_t young5 = HealMarkYoungCountOf(rg1);
  const bool r5 = hr5 && nrun5 == 1 && MarkBitIn(rg1, or5) == 0 && young5 == 1;
  const uint64_t gy = FreshGroup(), oy = gy + 16;  // taken after HealMarkTams(rg1): young in rg1
  const bool hy = gy != 0 && healc(13, oy, cb);
  const bool r2y = hy && MarkBitIn(rg1, oy) == 0 && HealMarkYoungCountOf(rg1) == young5 + 1;
  HealMarkRollover(rg2, good, LogNOf(rg1), 0);
  PhasePublish(good);
  const bool hr3 = heal(14, o1);  // set A again, zeroed: o1 white
  const bool r3 = hr3 && MarkBitIn(rg2, o1) == 1 && LogNOf(rg2) == 1 && HealMarkLateOf(rg2) == 0 &&
                  HealMarkYoungCountOf(rg2) == 0;
  HealMarkTams(rg2);
  const bool r3b = LogNOf(rg2) == 1 && MarkBitIn(rg2, o1) == 1;  // nothing reset after the publish
  const bool hr4 = heal(15, oy);  // young in rg1, old in rg2
  const bool r4 = hr4 && MarkBitIn(rg2, oy) == 1 && LogNOf(rg2) == 2;
  // r6: the first Place of rg2 while this CPU holds no block (cursor 0, as after a retire and a refused take) stamps
  // nothing on its stale record gy, so a later take of gy (HealMarkTake, as another CPU's) stamps it young from its start.
  AllocBlock* const b6 = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  const uint64_t cur6 = OrdLoad64(&b6->cur), oz = gy + 48, young6 = HealMarkYoungCountOf(rg2);
  OrdStore64(&b6->cur, 0);
  HealMarkPlace();  // rg2's first Place on this CPU (masked since fr): its record is still gy
  OrdStore64(&b6->cur, cur6);
  HealMarkTake(ThisCpuIndex(), gy, 1, false);  // gy retaken after HealMarkTams(rg2), not as this CPU's block
  const bool hr6 = gy != 0 && heal(18, oz);
  const bool r6 = hr6 && MarkBitIn(rg2, oz) == 0 && HealMarkYoungCountOf(rg2) == young6 + 1;
  IrqRestore(fr);
  Check("r1 a rollover before its publish: the heal uses the published colour's set (a dup there), the new set untouched", r1);
  Check("r2 after the publish the heal pushes into the new set (bit, log), the old set unchanged; young there by its own gen", r2 && r2y);
  Check("r3 the second rollover zeroed the reused set: an object marked two generations ago is white and pushes, the rows at 0", r3);
  Check("r3b HealMarkTams after the publish resets nothing: the appended entry and its bit stay", r3b);
  Check("r4 an object young in the previous generation is old in this one and pushes", r4);
  DisplayString("heal raw: r5 witness: runs ");  // HeapAllocRun's count for run5 (1), rg1's young
  DisplayUint64(nrun5);
  DisplayString(", young ");
  DisplayUint64(young5);
  DisplayString("\n");
  Check("r5 a one-group run taken before HealMarkTams is not the CPU's block: an object bumped in the open block after the TAMS record is young", r5);
  Check("r6 a Place while the CPU holds no block stamps nothing on its stale record: that group taken after HealMarkTams is young from its start", r6);
#if defined(KRAKEN_HEAL_FAULT) && KRAKEN_HEAL_FAULT >= 12
  {
    // The mark probes (HEAL_FAULT 12-14): each must end in heal_mark_x64.cc's PANIC.
    const uint64_t f = KRAKEN_HEAL_FAULT;
    DisplayString("heal raw: mark probe: case ");
    DisplayUint64(f);
    DisplayString("\n");
    if (f == 12) HealMarkTams(rg2 + 1);  // a generation no published set holds
    if (f == 13) {  // a colour no set serves: the heal marks nothing, the next trusted entry PANICs
      const uint64_t fl = IrqSaveCli();
      const uint64_t cc = OtherColour(good, cb);
      PhasePublish(cc);
      (void)healc(16, old + 176, cc);
      uint64_t n = 0;
      (void)HealMarkLogOf(rg2, 0, &n);
      PhasePublish(good);
      IrqRestore(fl);
    }
    if (f == 14) HealMarkRollover(rg2 + 1, cb, LogNOf(rg2) - 1, 0);  // one push not drained
    DisplayString("heal raw: mark probe: returned\n");
  }
#endif
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  {
    // ml1-ml7 in rg2's set (set A, the phase colour good, TAMS armed for rg2). Slots from slot(20).
    const uint64_t l1 = LosSlotIndex(lb1), l2 = LosSlotIndex(lb2), la1 = lb1 + 8, la2 = lb2 + 8;
    const bool objs = lb1 != 0 && lb2 != 0 && lb3 != 0;
    const HealCounts q0 = HealCountsNow();
    const bool g1 = objs && heal(20, la1);
    const HealCounts q1 = HealCountsNow();
    Check("ml1 an L object's base: its slot bit set, one log entry, one push",
          g1 && LosBitIn(rg2, l1) == 1 && LogEntriesOf(la1) == 1 && q1.pushes == q0.pushes + 1 && q1.outside == q0.outside);
    const bool g2 = objs && heal(21, la1);
    const HealCounts q2 = HealCountsNow();
    Check("ml2 the same base again: a dup, no second entry",
          g2 && LogEntriesOf(la1) == 1 && q2.dups == q1.dups + 1 && q2.pushes == q1.pushes);
    const uint64_t ai = lb2 + kHeapPageBytes + 8;  // a word of the second page: its "header" a page above lb2's
    const bool g3 = objs && heal(22, ai);
    const HealCounts q3 = HealCountsNow();
    Check("ml3 an interior word of a Live L object (a page above its header): outside, the slot bit clear",
          g3 && q3.outside == q2.outside + 1 && LosBitIn(rg2, l2) == 0 && LogEntriesOf(ai) == 0);
    const bool g4 = objs && heal(23, la2);
    const HealCounts q4 = HealCountsNow();
    Check("ml4 the header's push after an interior word's: the bit set by the header's push, one log entry",
          g4 && LosBitIn(rg2, l2) == 1 && LogEntriesOf(la2) == 1 && q4.pushes == q3.pushes + 1);
    const uint64_t young0 = HealMarkYoungCountOf(rg2);
    const uint64_t lb5 = LosObject(1), l5 = lb5 != 0 ? LosSlotIndex(lb5) : 0;  // published after HealMarkTams(rg2)
    const bool g5 = lb5 != 0 && heal(24, lb5 + 8);
    const HealCounts q5 = HealCountsNow();
    Check("ml5 an L object published after HealMarkTams: young (no bit, no push)",
          g5 && LosBitIn(rg2, l5) == 0 && HealMarkYoungCountOf(rg2) == young0 + 1 && q5.pushes == q4.pushes &&
              LogEntriesOf(lb5 + 8) == 0);
    const bool rel3 = objs && HeapLosRelease(lb3) == kHeapPageBytes;
    const bool g6 = rel3 && heal(25, lb3 + 8);
    const HealCounts q6 = HealCountsNow();
    Check("ml6 a Retired slot's old base: outside",
          g6 && q6.outside == q5.outside + 1 && LosBitIn(rg2, LosSlotIndex(lb3)) == 0 && LogEntriesOf(lb3 + 8) == 0);
    // ml7: rg3 (set B, cb), then rg4 (set A again, good): rg4's rollover zeroed set A's L bits.
    const uint64_t rg3 = rg2 + 1, rg4 = rg2 + 2;
    const uint64_t f7 = IrqSaveCli();
    HealMarkRollover(rg3, cb, LogNOf(rg2), 0);
    PhasePublish(cb);
    HealMarkRollover(rg4, good, LogNOf(rg3), 0);
    PhasePublish(good);
    const bool zeroed = LosBitIn(rg4, l1) == 0 && LosBitIn(rg4, l2) == 0;
    const bool g7 = objs && heal(26, la1);
    IrqRestore(f7);
    Check("ml7 HealMarkRollover zeroes the reused set's L bits",
          zeroed && g7 && LosBitIn(rg4, l1) == 1 && LogNOf(rg4) == 1);
  }
#endif
  HealCycleEnd();
  HealRoundWitness();
  HealCycleDesc d;
  d.lo = HeapSBase();
  d.hi = HeapSBase() + HeapMappedBytes();
  d.bases = nullptr;
  d.marks = HealMarkBits();
  d.grey = HealMarkGrey();
  d.start = kMarkGen + 1;  // not HealMarkBegin's generation
  d.good = good;
  d.push = kHealPushMark;
  d.logs = nullptr;
  const uint64_t refused = HealBeginRefusals();
  Check("m7 a mark descriptor that is not heal_mark's own is refused, counted, nothing published",
        !HealCycleBegin(d) && HealBeginRefusals() == refused + 1 && !PhaseOpen());
}
#endif
