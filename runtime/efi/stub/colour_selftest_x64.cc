/*
 * Kraken EFI stub, x86-64: the reference-colour entry self-test (build.sh
 * COLOURS=1 KABI_COLOUR_SELFTEST=1 or 2; qemu_smoke.py --colours
 * --kabi-colour-test N), in place of the raw unit's main thread.
 * - Birth: a new heap object (slot 0) carries the good colour of the
 *   initial bad mask (windows_x64.h, kInitialBadMask); main's ThreadId and
 *   alloc_tcb's (1) carry none, and main's is its TCB's self word (%fs:0,
 *   what `current` reads). TID_NEG=coloured must FAIL exactly those checks.
 * - Strip at entry: each slot whose entry lists an argument as a heap
 *   reference (runtime_x64.h, KRAKEN_KABI_REFS_<n>) is called with that
 *   argument in colour 0 and in colour 7 (all three bits: a colour no
 *   thread is ever good in, so the kernel must strip it, never test it).
 *   print (2), thread_init (12) and spawn (13) record the word they
 *   received (gKabiSeen), which must be the colour-free one, and init and
 *   spawn must succeed; unpark (4), which has its own entry, must set the
 *   permit of the colour-free TCB.
 * One line per check, "kabi colour selftest: <check>: ok" or ": FAILED",
 * then "kabi colour selftest: done, failures <n>". 1 then exits with the
 * failures as its status. 2 then lends a device address with
 * colour 1, which must end the unit with slot 20's fault, "coloured device
 * address"; the line after the lend is printed only if it returned.
 * KABI_COLOUR_NEG=n (2, 12 or 13) keeps slot n's colour at its entry: that
 * slot's checks must FAIL.
 */
#include "debug.h"
#include "runtime_x64.h"
#include "windows_x64.h"  // kColourMask, kColourShift, kInitialBadMask

#if defined(KRAKEN_KABI_COLOUR_SELFTEST) && KRAKEN_KABI_COLOUR_SELFTEST

extern "C" uint64_t gKabiSeen[64];
uint64_t gKabiSeen[64];

namespace {
constexpr unsigned kHdrNShift = 8;
constexpr uint64_t kTcbHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHdrNShift;
constexpr uint64_t kNone = ~uint64_t{0};
constexpr uint64_t kTried[2] = {0, 7};  // colour 0, and all three bits
using AllocFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t, uint64_t);
using PrintFn = KRAKEN_SCC_ABI void (*)(uint64_t, uint64_t);
using UnparkFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using LendFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
template <typename F>
F Routine(uint64_t n) {
  return reinterpret_cast<F>(const_cast<void*>(gKabi.routine[n]));
}

uint64_t gFailed = 0;
void Check(const char* what, uint64_t colour, bool ok) {
  DisplayString("kabi colour selftest: ");
  DisplayString(what);
  if (colour != kNone) {
    DisplayString(", colour ");
    DisplayUint64(colour);
  }
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}

uint64_t Strip(uint64_t a) { return a & ~kColourMask; }
uint64_t Colour(uint64_t a, uint64_t c) { return Strip(a) | c << kColourShift; }
SccTcb* Self() {
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  return reinterpret_cast<SccTcb*>(self);
}

KRAKEN_SCC_ABI void Child(uint64_t) {
  Routine<ExitThreadFn>(kSccRtExitThread)();
  for (;;) {
  }
}
}  // namespace

KRAKEN_SCC_ABI void KabiColourSelfTestMain(uint64_t id, const SccStartBlock*) {
  const uint64_t good = GoodColourOf(kInitialBadMask);
  Check("the initial good colour is colour 1 (bit 44)", kNone, good == uint64_t{1} << kColourShift);
  Check("main's ThreadId carries no colour", kNone, (id & kColourMask) == 0);
  Check("main's ThreadId is its TCB's self word", kNone, id == reinterpret_cast<uint64_t>(Self()));
  // Slot 0: four scalar words, three source units (48 bytes <= 16 * 3).
  uint64_t p = Routine<AllocFn>(kSccRtAlloc)(uint64_t{4} << kHdrNShift, 1, 3);
  Check("a new heap object carries the good colour", kNone, (p & kColourMask) == good);
  static const char kText[16] = {'k', 'a', 'b', 'i', ' ', 'c', 'o', 'l', 'o', 'u', 'r', ' ', 'o', 'k', '\n', 0};
  for (uint64_t i = 0; i < 16; ++i) reinterpret_cast<char*>(Strip(p))[i] = kText[i];
  for (uint64_t c : kTried) {
    gKabiSeen[kSccRtPrint] = kNone;
    Routine<PrintFn>(kSccRtPrint)(Colour(p, c), 15);
    Check("slot 2 (print) receives p colour-free", c, gKabiSeen[kSccRtPrint] == Strip(p));
  }
  SccTcb* me = Self();
  for (uint64_t c : kTried) {
    HealStore64(&me->permit, 0);
    Routine<UnparkFn>(kSccRtUnpark)(Colour(id, c));
    bool set = HealLoad64(&me->permit) == 1;
    HealStore64(&me->permit, 0);
    Check("slot 4 (unpark) sets the permit of the colour-free TCB", c, set);
  }
  for (uint64_t c : kTried) {
    Routine<ReserveFn>(kSccRtThreadReserve)();
    uint64_t t = Routine<AllocTcbFn>(kSccRtAllocTcb)(kTcbHeader, 1);
    Check("slot 1 (alloc_tcb) returns a ThreadId with no colour", c, (t & kColourMask) == 0);
    gKabiSeen[kSccRtThreadInit] = kNone;
    uint64_t top = Routine<InitFn>(kSccRtThreadInit)(Colour(t, c));
    Check("slot 12 (thread_init) receives the ThreadId colour-free", c,
          gKabiSeen[kSccRtThreadInit] == Strip(t) && top != 0);
    gKabiSeen[kSccRtSpawn] = kNone;
    int64_t r = Routine<SpawnFn>(kSccRtSpawn)(Colour(t, c), top, reinterpret_cast<uint64_t>(&Child), 0, 0, 0);
    Check("slot 13 (spawn) receives the ThreadId colour-free", c, gKabiSeen[kSccRtSpawn] == Strip(t) && r > 0);
  }
  DisplayString("kabi colour selftest: done, failures ");
  DisplayUint64(gFailed);
  DisplayString("\n");
#if KRAKEN_KABI_COLOUR_SELFTEST == 2
  DisplayString("kabi colour selftest: lend a coloured device address\n");
  Routine<LendFn>(kSccRtLend)(0, uint64_t{1} << kColourShift | 0x1000);
  DisplayString("kabi colour selftest: the coloured lend returned\n");
  Routine<ExitFn>(kSccRtExitProcess)(gFailed + 1);
#else
  Routine<ExitFn>(kSccRtExitProcess)(gFailed);
#endif
  for (;;) {
  }
}

#endif
