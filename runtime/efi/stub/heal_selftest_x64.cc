/*
 * Kraken EFI stub, x86-64: the DOMAINS heal self-test (build.sh DOMAINS=1 DOM_SELFTEST=7;
 * qemu_smoke.py --dom-test 7), in place of the raw unit's main thread, after the boot self-test.
 * Slot 38 is called as a unit calls it: through its routine word (gKabi, = SccKabiLeaf38), by an
 * assembler probe (HealProbe) that masks interrupts, paints 1 KiB below the stack pointer, makes the
 * call with rsp 16-aligned, and measures how deep the call wrote and where rsp came back. The cycle
 * is a C-built heap (bases, marks and grey bitmaps; one log for this CPU) published by
 * HealCycleBegin; colours: good 1, bad 2. One line per check, "domains: heal: <check>: ok" or
 * ": FAILED", then "domains: heal self-test ok" or "... FAILED (n)", and the exit status (the
 * failures). HEAL_FAULT=n: then one call that must end the unit with slot 38's fault frame from the
 * probe's call site (printed first); 10 (COLOURS=1) instead a HealCycleBegin that must PANIC (begun
 * while open), 11 (COLOURS=1) one that must be refused (a colour that is not the phase's). HEAL_NEG=pair_push_before_dead_test: the dead-pair check FAILs.
 */
#include "debug.h"
#include "domain_x64.h"
#include "heal_x64.h"
#include "runtime_x64.h"
#include "stub.h"         // memset
#include "windows_x64.h"  // kColourMask, kColourShift
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages
#include "ord_x64.h"   // t20: OrdLoad64, OrdStore64, IrqSaveCli, IrqRestore
#include "thread_x64.h"  // t20: TestThreadOn
#include "smp_ord_x64.h"  // t21: LfenceRdtsc

extern "C" const uint64_t gIsrStackBytes;  // stub_x64.cc
extern uint64_t gTicksPerUsec;              // stub_x64.cc

// The probe's words (HealProbe below).
extern "C" {
const void* gProbeFn;
uint64_t gProbeArgs[5];
uint64_t gProbeRes[2];
uint64_t gProbeStack;  // 0: this stack; else the stack top to run the call on
uint64_t gProbeDepth, gProbeRspDiff;
// sysv (KRAKEN_SCC_ABI): the probe and the leaf clobber rdi and rsi, callee-saved under the target's default ABI.
KRAKEN_SCC_ABI void HealProbe();
void HealProbeSite();  // the probe's return address (a label)
KRAKEN_SCC_ABI SccRtPair HealNopLeaf();  // t21's baseline: the probe around a call that returns at once
}
__asm__(".text\n.globl HealNopLeaf\nHealNopLeaf:\n  xorl %eax, %eax\n  xorl %edx, %edx\n  ret\n");
__asm__(".text\n.globl HealProbe\nHealProbe:\n"
        "  pushq %rbx\n  pushq %rbp\n  pushfq\n  cli\n  movq %rsp, %rbx\n"
        "  movq gProbeStack(%rip), %rax\n  testq %rax, %rax\n  jz 1f\n  movq %rax, %rsp\n"
        "1:\n  andq $-16, %rsp\n  movq %rsp, %rbp\n  leaq -1024(%rsp), %rdi\n"
        "  movabsq $0x5A5A5A5A5A5A5A5A, %rax\n"
        "2:\n  movq %rax, (%rdi)\n  addq $8, %rdi\n  cmpq %rbp, %rdi\n  jb 2b\n"
        "  movq gProbeArgs(%rip), %rdi\n  movq gProbeArgs+8(%rip), %rsi\n  movq gProbeArgs+16(%rip), %rdx\n"
        "  movq gProbeArgs+24(%rip), %rcx\n  movq gProbeArgs+32(%rip), %r8\n  movq gProbeFn(%rip), %r10\n"
        "  call *%r10\n.globl HealProbeSite\nHealProbeSite:\n"
        "  movq %rax, gProbeRes(%rip)\n  movq %rdx, gProbeRes+8(%rip)\n"
        "  movq %rsp, %r11\n  subq %rbp, %r11\n  movq %r11, gProbeRspDiff(%rip)\n"
        "  leaq -1024(%rbp), %rdi\n  movabsq $0x5A5A5A5A5A5A5A5A, %rax\n"
        "3:\n  cmpq %rbp, %rdi\n  jae 4f\n  cmpq %rax, (%rdi)\n  jne 4f\n  addq $8, %rdi\n  jmp 3b\n"
        "4:\n  movq %rbp, %r11\n  subq %rdi, %r11\n  movq %r11, gProbeDepth(%rip)\n"
        "  movq %rbx, %rsp\n  popfq\n  popq %rbp\n  popq %rbx\n  ret\n");

namespace {
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
constexpr uint64_t kGood = uint64_t{1} << kColourShift, kBad = uint64_t{2} << kColourShift;
constexpr uint64_t kHeapPages = 4;

uint32_t gFailed = 0;
void Check(const char* what, bool ok) {
  DisplayString("domains: heal: ");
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
uint64_t *gBases, *gMarks, *gGrey;
HealLogEntry* gLog;
HealLogEntry* gLogs[kHealCpus];
uint64_t gCpu;
uint64_t gStart;

bool Bit(const uint64_t* m, uint64_t a) {
  uint64_t k = (a - gLo) / 8;
  return (m[k / 64] >> (k % 64) & 1) != 0;
}
uint64_t Obj(uint64_t i) {  // the i-th object's base (every 32 bytes), recorded in the bases bitmap
  uint64_t b = gLo + 16 + 32 * i;
  uint64_t k = (b - gLo) / 8;
  gBases[k / 64] |= uint64_t{1} << (k % 64);
  return b;
}
bool Publish(uint64_t cap, uint64_t good = kGood, uint64_t lo = 0) {  // lo: the descriptor's lower bound, 0 for gLo
  uint64_t words = (gHi - gLo) / 8 / 64 + 1;
  memset(gMarks, 0, words * 8);
  memset(gGrey, 0, words * 8);
  HealCycleDesc d;
  d.lo = lo != 0 ? lo : gLo;
  d.hi = gHi;
  d.bases = gBases;
  d.marks = gMarks;
  d.grey = gGrey;
  d.start = gStart;
  d.good = good;
  d.push = kHealPushMark;
  d.cap = cap;
  d.logs = gLogs;
  HealRoundWitness();  // this thread is the only healer: no heal of an ended cycle runs
  return HealCycleBegin(d);
}
// One call of slot 38 through its routine word; the slot is base - 16, base carries the bad colour.
SccRtPair Heal(uint64_t kind, uint64_t slot, uint64_t w0, uint64_t w1, uint64_t stack = 0) {
  gProbeFn = gKabi.routine[kSccRtDomHealBarrier];
  gProbeArgs[0] = kind;
  gProbeArgs[1] = (slot + 16) | kBad;
  gProbeArgs[2] = 16;
  gProbeArgs[3] = w0;
  gProbeArgs[4] = w1;
  gProbeStack = stack;
  HealProbe();
  return SccRtPair{gProbeRes[0], gProbeRes[1]};
}
#if defined(KRAKEN_HEAL_T20) && KRAKEN_HEAL_T20
#if !KRAKEN_SMP_ROUNDS
#error "HEAL_T20 needs the round (SMP_SELFTEST=1, build.sh)"
#endif
// t20: CPU 1's side. With interrupts enabled (so a round's IPI is taken between bodies, never
// inside one), it heals one slot through the routine word, called directly, until told to stop.
using LeafFn = KRAKEN_SCC_ABI SccRtPair (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
constexpr uint64_t kT20Cycles = 400;
uint64_t gT20Slot, gT20Obj, gT20Name, gT20Started, gT20Stop, gT20Done, gT20Calls;
void HealT20Ap() {
  IrqRestore(IrqSaveCli() | kRflagsIf);
  const LeafFn leaf = reinterpret_cast<LeafFn>(const_cast<void*>(gKabi.routine[kSccRtDomHealBarrier]));
  OrdStore64(&gT20Started, 1);
  uint64_t n = 0;
  while (OrdLoad64(&gT20Stop) == 0) {
    HealStore64(reinterpret_cast<uint64_t*>(gT20Slot), gT20Obj | kBad);  // this CPU's slot alone
    leaf(0, (gT20Slot + 16) | kBad, 16, gT20Obj | kBad, gT20Name);
    ++n;
  }
  OrdStore64(&gT20Calls, n);
  OrdStore64(&gT20Done, 1);
}
#endif
bool Logged(uint64_t i, uint64_t a, uint64_t rec) { return HealLogCount(gCpu) > i && gLog[i].a == a && gLog[i].rec == rec; }
DomRecord* New(uint64_t budget) {
  DomRecord* d = nullptr;
  if (DomNew(DomRoot(), true, budget, &d) != kDomOk) PANIC("heal self-test: newDomain");
  return d;
}
}  // namespace

KRAKEN_SCC_ABI void HealSelfTestMain(SccTcb* me, const SccStartBlock*) {
  DisplayString("domains: heal checks start\n");
  DomRecord* root = DomRoot();
  DomRecord* A = New(1 << 20);
  DomRecord* C = New(1 << 20);
  const uint64_t nR = DomNameOf(root), nA = DomNameOf(A), nC = DomNameOf(C);
  gLo = AllocatePages(kHeapPages);
  gHi = gLo + kHeapPages * 4096;
  memset(reinterpret_cast<void*>(gLo), 0, kHeapPages * 4096);
  uint64_t meta = AllocatePages(1);
  memset(reinterpret_cast<void*>(meta), 0, 4096);
  gBases = reinterpret_cast<uint64_t*>(meta);
  gMarks = gBases + 64;
  gGrey = gMarks + 64;
  gCpu = ThisCpuIndex();  // the leaf's log index (heal_x64.cc, Push)
  gLog = reinterpret_cast<HealLogEntry*>(AllocatePages(kHealLogEntries * sizeof(HealLogEntry) / 4096));
  for (auto& l : gLogs) l = nullptr;
  gLogs[gCpu] = gLog;
  uint64_t cells = gLo + (kHeapPages - 1) * 4096;  // the slots healed (16-aligned granules), in the heap
  auto cell = [&](uint64_t i) { return cells + 16 * i; };
  auto at = [](uint64_t s, uint64_t w = 0) { return HealLoad64(reinterpret_cast<const uint64_t*>(s) + w); };
  auto put = [](uint64_t s, uint64_t v, uint64_t w = 0) { HealStore64(reinterpret_cast<uint64_t*>(s) + w, v); };

  Check("kill C: kDomOk", DomKill(root, C, me) == kDomOk);
  DomCycleBegin();
  gStart = DomCycleStarts();
  Check("dead_at_start: C dead in this cycle, A and the root alive",
        DomDeadAtStart(C, gStart) && !DomDeadAtStart(A, gStart) && !DomDeadAtStart(root, gStart));

  // t15: the leaf's inline copies equal the originals.
  bool t15 = true;
  const DomRecord* recs[3] = {root, A, C};
  for (const DomRecord* r : recs) {
    uint64_t n = DomNameOf(r);
    const uint64_t words[] = {n, n | 8, n + 32, n + 8, n | kBad, n | 1, n + 96, n - 96, n & ~uint64_t{4095},
                              (n & ~uint64_t{4095}) + 64 + 96 * 41, (n & ~uint64_t{4095}) + 4032};
    for (uint64_t w : words) t15 = t15 && HealTestRecordOfName(w) == DomRecordOfName(w);
    const uint64_t starts[] = {0, 1, gStart - 1, gStart, gStart + 1, gStart + (uint64_t{1} << 32)};
    for (uint64_t s : starts) t15 = t15 && HealTestDeadAtStart(r, s) == DomDeadAtStart(r, s);
  }
  for (uint64_t i = 0; i < 64; ++i) {
    uint64_t w = i < 32 ? gLo + 8 * i : (i << 40) ^ 0x123456789A0ull;
    t15 = t15 && HealTestRecordOfName(w) == DomRecordOfName(w);
  }
  Check("t15 the leaf's copies of DomRecordOfName and DomDeadAtStart agree with the originals", t15);

  Publish(kHealLogEntries);
  // t1: kind 0, rec 0, thread context: ACTING = HOME = root.
  uint64_t o1 = Obj(1), s1 = cell(1);
  put(s1, o1 | kBad);
  SccRtPair r1 = Heal(0, s1, o1 | kBad, 0);
  Check("t1 kind 0 rec 0: v' = a | good, the slot written, (a, HOME) logged, its mark bit set",
        r1.a == (o1 | kGood) && at(s1) == (o1 | kGood) && Logged(0, o1, nR) && Bit(gMarks, o1));
  // t11 (stack bound): measured on t1's call.
  Check("t11 the call wrote at most 8 + 256 bytes below the caller's rsp, and rsp came back unchanged",
        gProbeDepth <= 8 + kHealLeafStack && gProbeDepth >= 8 && gProbeRspDiff == 0);
  // t2: kind 0 through a scope of the live A.
  uint64_t o2 = Obj(2), s2 = cell(2);
  put(s2, o2 | kBad);
  SccRtPair r2 = Heal(0, s2, o2 | kBad, nA);
  Check("t2 kind 0 rec A (live): healed and written, pushed under A",
        r2.a == (o2 | kGood) && at(s2) == (o2 | kGood) && Logged(1, o2, nA));
  // t3: kind 1 through a scope of the dead C: pushed under C, the field not written.
  uint64_t o3 = Obj(3), s3 = cell(3);
  put(s3, o3 | kBad);
  SccRtPair r3 = Heal(1, s3, nC, o3 | kBad);
  Check("t3 kind 1 rec C (dead_at_start): {C, a | good}, the field unchanged, pushed under C",
        r3.a == nC && r3.b == (o3 | kGood) && at(s3) == (o3 | kBad) && Logged(2, o3, nC));
  // t4: rec 0 with ACTING = C (dead): under HOME.
  uint64_t o4 = Obj(4), s4 = cell(4);
  put(s4, o4 | kBad);
  HealStore64(&me->acting, nC);
  SccRtPair r4 = Heal(0, s4, o4 | kBad, 0);
  HealStore64(&me->acting, 0);
  Check("t4 kind 0 rec 0 with ACTING dead_at_start: pushed under HOME, written",
        r4.a == (o4 | kGood) && at(s4) == (o4 | kGood) && Logged(3, o4, nR));
  // t5: a dead pair is byte-identical, nothing pushed.
  uint64_t o5 = Obj(5), s5 = cell(5);
  put(s5, o5 | kBad, 0);
  put(s5, nC, 1);
  uint64_t n5 = HealLogCount(gCpu);
  SccRtPair r5 = Heal(2, s5, nC, o5 | kBad);
  Check("t5 kind 2 with a dead name: {name, tgt} unchanged, the cell byte-identical, nothing pushed",
        r5.a == nC && r5.b == (o5 | kBad) && at(s5, 0) == (o5 | kBad) && at(s5, 1) == nC &&
            HealLogCount(gCpu) == n5 && !Bit(gMarks, o5));
  // t5b: a live pair: the target healed by cmpxchg16b, the name kept.
  uint64_t o6 = Obj(6), s6 = cell(6);
  put(s6, o6 | kBad, 0);
  put(s6, nA, 1);
  uint64_t n6 = HealLogCount(gCpu);  // its own index: t5's push under HEAL_NEG must not shift it
  SccRtPair r6 = Heal(2, s6, nA, o6 | kBad);
  Check("t5b kind 2 with a live name: {name, a | good}, the cell's target healed, the name kept, under the name",
        r6.a == nA && r6.b == (o6 | kGood) && at(s6, 0) == (o6 | kGood) && at(s6, 1) == nA &&
            Logged(n6, o6, nA));
  // t6: lost CASes return the slot's current words.
  uint64_t o7 = Obj(7), s7 = cell(7), s8 = cell(8);
  put(s7, o2 | kGood);
  SccRtPair r7 = Heal(0, s7, o7 | kBad, 0);
  put(s8, o2 | kGood, 0);
  put(s8, nA, 1);
  SccRtPair r8 = Heal(2, s8, nA, o7 | kBad);
  HealCounts c6 = HealCountsNow();
  Check("t6 a lost cmpxchg returns the slot's word, a lost cmpxchg16b the cell's pair; nothing written",
        r7.a == (o2 | kGood) && at(s7) == (o2 | kGood) && r8.a == nA && r8.b == (o2 | kGood) &&
            at(s8, 0) == (o2 | kGood) && c6.cas_lost == 2);
  // t7: a second heal of a marked object pushes nothing; a word that is no recorded base is not pushed.
  uint64_t s9 = cell(9), s10 = cell(10);
  put(s9, o1 | kBad);
  uint64_t n7 = HealLogCount(gCpu);
  SccRtPair r9 = Heal(0, s9, o1 | kBad, nA);
  put(s10, (o1 + 8) | kBad);
  SccRtPair r10 = Heal(0, s10, (o1 + 8) | kBad, 0);
  HealCounts c7 = HealCountsNow();
  Check("t7 an object already marked: healed, no push; a word that is no recorded base: healed, not pushed",
        r9.a == (o1 | kGood) && r10.a == ((o1 + 8) | kGood) && HealLogCount(gCpu) == n7 && c7.dups >= 2 &&
            c7.outside == 1);
  // t7b: o1 + 4 shares o1's bitmap index; a misaligned word must count as outside, not as o1 (a dup).
  uint64_t s10b = cell(10) + 8;
  put(s10b, (o1 + 4) | kBad);
  SccRtPair r10b = Heal(0, s10b, (o1 + 4) | kBad, 0);
  HealCounts c7b = HealCountsNow();
  Check("t7b a misaligned word inside an object: healed, not pushed (no base bit read for it)",
        r10b.a == ((o1 + 4) | kGood) && HealLogCount(gCpu) == n7 && c7b.outside == c7.outside + 1 &&
            c7b.dups == c7.dups);
  // t13 (a): handler context (rsp on this CPU's interrupt stack, IST 1), a scoped heal: no fault.
  uint64_t ist = readgsqword(offsetof(Cpu, isr_stack_top));
  uint64_t o11 = Obj(11), s11 = cell(11);
  put(s11, o11 | kBad);
  uint64_t n13 = HealLogCount(gCpu);
  SccRtPair r11 = Heal(0, s11, o11 | kBad, nA, ist - 2048);
  Check("t13a on the interrupt stack a scoped heal (rec A) is served: healed, written, under A",
        r11.a == (o11 | kGood) && at(s11) == (o11 | kGood) && Logged(n13, o11, nA));
  // t12: the leaf is no scheduling point: the reschedule flag stays as it was.
  uint64_t o12 = Obj(12), s12 = cell(12);
  put(s12, o12 | kBad);
  uint64_t parks = readgsqword(offsetof(Cpu, park_calls));
  writegsqword(offsetof(Cpu, resched), 1);
  SccRtPair r12 = Heal(0, s12, o12 | kBad, 0);
  uint64_t still = readgsqword(offsetof(Cpu, resched));
  writegsqword(offsetof(Cpu, resched), 0);
  Check("t12 with the reschedule flag set the heal returns with it still set, no park, the slot already good",
        still == 1 && readgsqword(offsetof(Cpu, park_calls)) == parks && r12.a == (o12 | kGood) &&
            at(s12) == (o12 | kGood));
  // t17: the heap's first and last slots are healable (the slot test is [lo, hi)), a pair in its last 16 bytes too.
  uint64_t o17 = Obj(17), o18 = Obj(18), o19 = Obj(19);
  put(gLo, o17 | kBad);
  SccRtPair r17 = Heal(0, gLo, o17 | kBad, nA);
  bool t17 = r17.a == (o17 | kGood) && at(gLo) == (o17 | kGood);
  put(gHi - 8, o18 | kBad);
  SccRtPair r18 = Heal(0, gHi - 8, o18 | kBad, nA);
  t17 = t17 && r18.a == (o18 | kGood) && at(gHi - 8) == (o18 | kGood);
  put(gHi - 16, o19 | kBad, 0);
  put(gHi - 16, nA, 1);
  SccRtPair r19 = Heal(2, gHi - 16, nA, o19 | kBad);
  Check("t17 the heap's first slot, its last slot and a pair at its end are healed and written",
        t17 && r19.b == (o19 | kGood) && at(gHi - 16, 0) == (o19 | kGood) && at(gHi - 16, 1) == nA);
  // t21 (IF=0 budget, measured): the TSC time of one probed call (interrupts masked by the probe, as
  // in the leaf), per form, with the record space's frame list full (InRecordSpace's longest walk
  // when a word is in no frame). Each call pushes a fresh object (mark bit, log append), the slot
  // written. Reported, not judged (QEMU time is not board time); the baseline is the probe around a
  // call that returns at once.
  {
    const uint32_t frames = DomTestFillFrames();
    Check("t21 the record space's frame list is full (kDomMaxFrames)", frames == kDomMaxFrames);
    constexpr uint64_t kReps = 40;
    auto timed = [&]() {
      const uint64_t t0 = LfenceRdtsc();
      HealProbe();
      return LfenceRdtsc() - t0;
    };
    uint64_t base = ~uint64_t{0};
    for (uint64_t i = 0; i < kReps; ++i) {
      gProbeFn = reinterpret_cast<const void*>(&HealNopLeaf);
      gProbeStack = 0;
      const uint64_t t = timed();
      if (t < base) base = t;
    }
    const char* forms[4] = {"kind 0 rec 0", "kind 0 rec A", "kind 1 rec A", "kind 2 name A"};
    uint64_t worst = 0;
    bool ok21 = true;
    for (uint64_t f = 0; f < 4; ++f) {
      uint64_t mx = 0;
      for (uint64_t i = 0; i < kReps; ++i) {
        const uint64_t k = 60 + f * kReps + i;
        const uint64_t o = Obj(k), s = cell(k);
        put(s, o | kBad, 0);
        put(s, nA, 1);
        const uint64_t kind = f == 3 ? 2 : f == 2 ? 1 : 0;
        const uint64_t w0 = f == 0 ? o | kBad : f == 1 ? o | kBad : nA;
        const uint64_t w1 = f == 0 ? 0 : f == 1 ? nA : o | kBad;
        gProbeFn = gKabi.routine[kSccRtDomHealBarrier];
        gProbeArgs[0] = kind;
        gProbeArgs[1] = (s + 16) | kBad;
        gProbeArgs[2] = 16;
        gProbeArgs[3] = w0;
        gProbeArgs[4] = w1;
        gProbeStack = 0;
        const uint64_t t = timed();
        if (t > mx) mx = t;
        ok21 = ok21 && at(s, 0) == (o | kGood) && Bit(gMarks, o);
      }
      DisplayString("domains: heal: t21 ");
      DisplayString(forms[f]);
      DisplayString(": max ");
      DisplayUint64(mx);
      DisplayString(" TSC ticks over ");
      DisplayUint64(kReps);
      DisplayString(" calls");
      if (gTicksPerUsec != 0) {
        DisplayString(", ");
        DisplayUint64((mx > base ? mx - base : 0) * 1000 / gTicksPerUsec);
        DisplayString(" ns above the baseline");
      }
      DisplayString("\n");
      if (mx > worst) worst = mx;
    }
    // The record test's longest walk, alone: a word in no frame (all kDomMaxFrames compared) and a
    // name in frame 0 (one compared), each through the leaf's own copy.
    uint64_t t_none = 0, t_one = 0;
    for (uint64_t i = 0; i < kReps; ++i) {
      uint64_t t0 = LfenceRdtsc();
      const bool none = HealTestRecordOfName(gLo) == nullptr;
      uint64_t t1 = LfenceRdtsc();
      const bool one = HealTestRecordOfName(nA) == A;
      uint64_t t2 = LfenceRdtsc();
      ok21 = ok21 && none && one;
      if (t1 - t0 > t_none) t_none = t1 - t0;
      if (t2 - t1 > t_one) t_one = t2 - t1;
    }
    DisplayString("domains: heal: t21 baseline ");
    DisplayUint64(base);
    DisplayString(" ticks; worst form ");
    DisplayUint64(worst);
    DisplayString(" ticks; record test, a word in no frame ");
    DisplayUint64(t_none);
    DisplayString(" ticks, a name in frame 0 ");
    DisplayUint64(t_one);
    DisplayString(" ticks; TSC ticks per us ");
    DisplayUint64(gTicksPerUsec);
    DisplayString("\n");
    Check("t21 every timed heal healed and wrote its slot and marked its object; the record test agrees",
          ok21);
  }
  HealCycleEnd();
  // t14: a log of 4 entries: the 5th push goes grey; nothing lost.
  Publish(4);
  uint64_t o14[5];
  bool t14 = true;
  for (uint64_t i = 0; i < 5; ++i) {
    o14[i] = Obj(20 + i);
    uint64_t s = cell(20 + i);
    put(s, o14[i] | kBad);
    t14 = t14 && Heal(0, s, o14[i] | kBad, nA).a == (o14[i] | kGood);
  }
  HealCounts c14 = HealCountsNow();
  for (uint64_t i = 0; i < 4; ++i) t14 = t14 && Logged(i, o14[i], nA) && !Bit(gGrey, o14[i]);
  Check("t14 a full log: the 5th push sets the object's grey bit, counted; the first 4 logged, all marked",
        t14 && HealLogCount(gCpu) == 4 && Bit(gGrey, o14[4]) && c14.overflow == 1 && Bit(gMarks, o14[4]));
  HealCycleEnd();
  // t22: count mode with logs = nullptr (and no bitmaps), as heal_x64.h allows: Begin reads no log
  // pointer, the heal counts its push and writes the slot.
  {
    HealCycleDesc d;
    d.lo = gLo;
    d.hi = gHi;
    d.bases = nullptr;
    d.marks = nullptr;
    d.grey = nullptr;
    d.start = gStart;
    d.good = kGood;
    d.push = kHealPushCount;
    d.cap = 0;
    d.logs = nullptr;
    HealRoundWitness();
    const bool begun = HealCycleBegin(d);
    uint64_t o22 = Obj(30), s22 = cell(30);
    put(s22, o22 | kBad);
    SccRtPair r22 = Heal(0, s22, o22 | kBad, nA);
    HealCounts c22 = HealCountsNow();
    Check("t22 count mode with no logs: begun, the slot healed and written, one push counted, no log entry",
          begun && r22.a == (o22 | kGood) && at(s22) == (o22 | kGood) && c22.pushes == 1 && c22.writes == 1 &&
              HealLogCount(gCpu) == 0);
    HealCycleEnd();
  }
#if defined(KRAKEN_HEAL_TIMING) && KRAKEN_HEAL_TIMING
  // t23 (HEAL_TIMING=1, the timing row for the leaf's masked body): every form's record is in the
  // record space's last frame, so each record test walks all kDomMaxFrames frames (rec 0: HOME and
  // ACTING, two walks). kT23Calls calls per form through the probe (interrupts masked, as in the
  // leaf), each on a fresh object (the cycle republished every kT23Objs calls); the minimum, median,
  // 99.9th percentile and maximum, decimal. Reported, not judged: QEMU time is not board time.
  {
    constexpr uint64_t kT23Calls = 4096, kT23Objs = 128, kT23First = 230;
    DomRecord* L = DomTestRecordInLastFrame(nR);
    Check("t23 the timing record is in the record space's last frame (kDomMaxFrames)",
          L != nullptr && HealTestRecordOfName(DomNameOf(L)) == L);
    if (L != nullptr) {
      // Heal's arguments without the call (t23 times the probe itself).
      auto arm = [](uint64_t kind, uint64_t slot, uint64_t w0, uint64_t w1) {
        gProbeFn = gKabi.routine[kSccRtDomHealBarrier];
        gProbeArgs[0] = kind;
        gProbeArgs[1] = (slot + 16) | kBad;
        gProbeArgs[2] = 16;
        gProbeArgs[3] = w0;
        gProbeArgs[4] = w1;
        gProbeStack = 0;
      };
      // An in-place Shell sort of the per-call times; decimal output (what a board photo is read for).
      auto sort = [](uint32_t* v, uint64_t n) {
        for (uint64_t gap = n / 2; gap != 0; gap /= 2) {
          for (uint64_t i = gap; i < n; ++i) {
            const uint32_t x = v[i];
            uint64_t j = i;
            for (; j >= gap && v[j - gap] > x; j -= gap) v[j] = v[j - gap];
            v[j] = x;
          }
        }
      };
      auto dec = [](uint64_t v) {
        char d[20];
        uint64_t n = 0;
        for (; n == 0 || v != 0; v /= 10) d[n++] = static_cast<char>('0' + v % 10);
        while (n != 0) DisplayChars(&d[--n], 1);
      };
      const uint64_t nL = DomNameOf(L);
      const uint64_t home0 = HealLoad64(&me->home), acting0 = HealLoad64(&me->acting);
      uint32_t* t = reinterpret_cast<uint32_t*>(AllocatePages(kT23Calls * sizeof(uint32_t) / 4096));
      // One timed probe, every form inside one masked window (no tick lands between the two
      // reads, so the forms compare); rec 0 runs with HOME and ACTING set to L, both put back
      // before interrupts are taken again (nothing else sees them).
      auto timed = [&](bool rec0) {
        const uint64_t flags = IrqSaveCli();
        if (rec0) {
          HealStore64(&me->home, nL);
          HealStore64(&me->acting, nL);
        }
        const uint64_t t0 = LfenceRdtsc();
        HealProbe();
        const uint64_t d = LfenceRdtsc() - t0;
        if (rec0) {
          HealStore64(&me->home, home0);
          HealStore64(&me->acting, acting0);
        }
        IrqRestore(flags);
        return d > 0xFFFFFFFFu ? 0xFFFFFFFFu : static_cast<uint32_t>(d);
      };
      auto report = [&](const char* form) {
        sort(t, kT23Calls);
        const uint32_t q[4] = {t[0], t[kT23Calls / 2], t[kT23Calls * 999 / 1000], t[kT23Calls - 1]};
        const char* what[4] = {" min ", " p50 ", " p99.9 ", " max "};
        DisplayString("domains: heal: t23 ");
        DisplayString(form);
        DisplayString(gTicksPerUsec != 0 ? ": ns" : ": TSC ticks");
        for (uint64_t k = 0; k < 4; ++k) {
          DisplayString(what[k]);
          dec(gTicksPerUsec != 0 ? uint64_t{q[k]} * 1000 / gTicksPerUsec : q[k]);
        }
        DisplayString(" (");
        dec(kT23Calls);
        DisplayString(" calls)\n");
      };
      for (uint64_t i = 0; i < kT23Calls; ++i) {
        gProbeFn = reinterpret_cast<const void*>(&HealNopLeaf);
        gProbeStack = 0;
        t[i] = timed(false);
      }
      report("baseline, the probe around an empty leaf");
      struct Form {
        const char* name;
        uint64_t kind;
        bool rec0, dup;
        uint64_t cap;
      };
      const Form forms[] = {
          {"kind 0 rec 0, HOME and ACTING in the last frame", 0, true, false, kHealLogEntries},
          {"kind 0 rec L", 0, false, false, kHealLogEntries},
          {"kind 1 rec L", 1, false, false, kHealLogEntries},
          {"kind 2 name L", 2, false, false, kHealLogEntries},
          {"kind 0 rec L, the mark bit already set", 0, false, true, kHealLogEntries},
          {"kind 0 rec L, no log room (the grey bit)", 0, false, false, 0},
      };
      bool ok23 = true;
      for (const Form& f : forms) {
        for (uint64_t i = 0; i < kT23Calls; ++i) {
          const uint64_t j = i % kT23Objs;
          if (j == 0) {
            if (i != 0) HealCycleEnd();
            Publish(f.cap);
          }
          const uint64_t o = Obj(kT23First + j), s = cell(j);
          const uint64_t w0 = f.kind == 0 ? o | kBad : nL;
          const uint64_t w1 = f.kind == 0 ? (f.rec0 ? 0 : nL) : o | kBad;
          if (f.dup) Heal(f.kind, s, w0, w1);  // untimed: the object's mark bit is set first
          put(s, o | kBad, 0);
          put(s, nL, 1);
          arm(f.kind, s, w0, w1);
          t[i] = timed(f.rec0);
          ok23 = ok23 && at(s) == (o | kGood) && Bit(f.cap == 0 ? gGrey : gMarks, o);
        }
        HealCycleEnd();
        report(f.name);
      }
      Check("t23 every timed heal healed and wrote its slot and marked its object (no log room: its grey bit)",
            ok23);
    }
  }
#endif
#if defined(KRAKEN_HEAL_T20) && KRAKEN_HEAL_T20
  // t20 (heal quiescence): CPU 1 heals in a loop, each body waiting inside, while this thread runs End,
  // HealQuiesce (a round, then the witness) and Begin with the lower bound moved by 64 bytes,
  // kT20Cycles times. No body may see the bound change under it. HEAL_NEG=no_round: the
  // witness without the round, so bodies must see it change.
  gT20Obj = Obj(50);
  gT20Slot = cell(50);
  gT20Name = nA;
  HealRoundWitness();
  Publish(kHealLogEntries);
  TestThreadOn(1, &HealT20Ap);
  while (OrdLoad64(&gT20Started) == 0) {
  }
  for (uint64_t i = 0; i < kT20Cycles; ++i) {
    HealCycleEnd();
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 4
    HealRoundWitness();  // HEAL_NEG=no_round
#else
    HealQuiesce();
#endif
    Publish(kHealLogEntries, kGood, (i & 1) != 0 ? gLo : gLo + 64);
  }
  OrdStore64(&gT20Stop, 1);
  while (OrdLoad64(&gT20Done) == 0) {
  }
  HealCycleEnd();
  DisplayString("domains: heal: t20 CPU 1's heals ");
  DisplayUint64(OrdLoad64(&gT20Calls));
  DisplayString(", bodies that saw the bound change ");
  DisplayUint64(HealT20Mixed());
  DisplayString("\n");
  Check("t20 across CPUs: End, a round, then Begin; no heal body saw the descriptor change under it",
        HealT20Mixed() == 0 && OrdLoad64(&gT20Calls) != 0);
#endif
#if defined(KRAKEN_HEAL_T24) && KRAKEN_HEAL_T24
  // t24 (the per-CPU counts): CPU 1 and this CPU heal their own slots at the same time, kT24Calls
  // each. After CPU 1's done word (acquire), the summed calls and writes are exactly twice that and
  // each CPU's row holds its own. HEAL_NEG=cnt_row0: both count unlocked in row 0, so CPU 1's row
  // stays 0 (and counts may be lost).
  {
#if !KRAKEN_SMP_ROUNDS
#error "HEAL_T24 needs the round (SMP_SELFTEST=1, build.sh)"
#endif
    // Here, not beside t20's CPU 1 side, so that no line above moves (PANIC's line text).
    using T24Leaf = KRAKEN_SCC_ABI SccRtPair (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
    constexpr uint64_t kT24Calls = 100000;
    static uint64_t gT24Slot, gT24Obj, gT24Name, gT24Go, gT24Done;
    // CPU 1's side: after the start word, kT24Calls heals of its own slot through the routine word,
    // called directly; then the done word (its counts are stored before it).
    void (*ap)() = []() {
      IrqRestore(IrqSaveCli() | kRflagsIf);
      const T24Leaf leaf = reinterpret_cast<T24Leaf>(const_cast<void*>(gKabi.routine[kSccRtDomHealBarrier]));
      while (OrdLoad64(&gT24Go) == 0) {
      }
      for (uint64_t i = 0; i < kT24Calls; ++i) {
        HealStore64(reinterpret_cast<uint64_t*>(gT24Slot), gT24Obj | kBad);  // this CPU's slot alone
        leaf(0, (gT24Slot + 16) | kBad, 16, gT24Obj | kBad, gT24Name);
      }
      OrdStore64(&gT24Done, 1);
    };
    gT24Obj = Obj(52);
    gT24Slot = cell(52);
    gT24Name = nA;
    const uint64_t o24 = Obj(53), s24 = cell(53);
    HealRoundWitness();
    Publish(kHealLogEntries);
    TestThreadOn(1, ap);
    OrdStore64(&gT24Go, 1);
    for (uint64_t i = 0; i < kT24Calls; ++i) {
      put(s24, o24 | kBad);
      Heal(0, s24, o24 | kBad, nA);
    }
    while (OrdLoad64(&gT24Done) == 0) {
    }
    const HealCounts all = HealCountsNow(), mine = HealCountsCpu(gCpu), its = HealCountsCpu(1);
    HealCycleEnd();
    DisplayString("domains: heal: t24 calls ");
    DisplayUint64(all.calls);
    DisplayString(", writes ");
    DisplayUint64(all.writes);
    DisplayString("; this CPU's row ");
    DisplayUint64(mine.calls);
    DisplayString(", CPU 1's row ");
    DisplayUint64(its.calls);
    DisplayString("\n");
    Check("t24 two CPUs heal at once: the summed counts are exact and each CPU's row holds its own heals",
          gCpu != 1 && all.calls == 2 * kT24Calls && all.writes == 2 * kT24Calls && mine.calls == kT24Calls &&
              mine.writes == kT24Calls && its.calls == kT24Calls && its.writes == kT24Calls);
  }
#endif
  DomCycleEnd();

  if (gFailed == 0) {
    DisplayString("domains: heal self-test ok\n");
  } else {
    DisplayString("domains: heal self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
#if defined(KRAKEN_HEAL_FAULT)
  if (gFailed == 0) {
    uint64_t f = KRAKEN_HEAL_FAULT;
    if (f != 5 && f != 11) Publish(kHealLogEntries);
    if (f == 10 || f == 11) {  // COLOURS=1: a HealCycleBegin that must PANIC (10) or be refused (11)
      DisplayString("domains: heal: begin probe: case ");
      DisplayUint64(f);
      DisplayString("\n");
      const uint64_t refused = HealBeginRefusals();
      const bool begun = Publish(kHealLogEntries, f == 10 ? kGood : kBad);  // begun while open; a colour not the phase's
      if (!begun && HealBeginRefusals() == refused + 1 && !PhaseOpen()) {
        DisplayString("domains: heal: begin probe: refused, counted, nothing published\n");
      } else {
        DisplayString("domains: heal: begin probe: the begin returned\n");
      }
    }
    DisplayString("domains: heal fault probe: case ");
    DisplayUint64(f);
    DisplayString(", call site ");
    DisplayUint64(reinterpret_cast<uint64_t>(&HealProbeSite));
    DisplayString("\n");
    uint64_t o = Obj(40), s = cell(40);
    put(s, o | kBad);
    if (f == 1) Heal(3, s, o | kBad, 0);
    if (f == 2) Heal(0, s, o | kBad, 0, ist - 2048);
    if (f == 3) Heal(2, s + 8, nA, o | kBad);
    if (f == 4) Heal(0, s, o | kBad, nA | 8);
    if (f == 5) Heal(0, s, o | kBad, 0);
    if (f == 6) Heal(0, reinterpret_cast<uint64_t>(&gFailed) & ~uint64_t{7}, o | kBad, 0);  // kernel memory
    DisplayString("domains: heal fault probe: the slot returned\n");
  }
#endif
  reinterpret_cast<ExitFn>(const_cast<void*>(gKabi.routine[kSccRtExitProcess]))(gFailed);
  for (;;) {
  }
}
