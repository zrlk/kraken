// GC_DRIVER_TEST=unrun_real, unrun_hold and yield_hold (test builds; build.sh): thread_x64.cc's held never-run
// child or held yielded thread, included on an existing line before SccRtSpawn, its hooks written on existing lines,
// so that no line number (which PANIC prints) moves in an image built without them.
#ifndef KRAKEN_EFI_THREAD_UNRUN_REAL_X64_H_
#define KRAKEN_EFI_THREAD_UNRUN_REAL_X64_H_

#if defined(KRAKEN_GC_DRIVER_TEST) && (KRAKEN_GC_DRIVER_TEST == 5 || KRAKEN_GC_DRIVER_TEST == 6)
/* GC_DRIVER_TEST=unrun_real and unrun_hold (test builds; reclaim_x64.cc): the unit's first spawned child is
   published on the spawning CPU and held off every queue and hand-over list, a never-run child across mark ends,
   until reclaim's mark end releases it (UnrunHeldRelease). */
SccTcb* gUnrunHeld;
uint64_t gUnrunHeldTaken;
#define KRAKEN_UNRUN_REAL_HOLD(c, t, in, entry, ret)                                        \
  if (!InKernelImage(entry) && Cas64(&gUnrunHeldTaken, 0, 1) == 0) {                        \
    SpawnPublish(t, in, (c).index, nullptr);                                                \
    OrdStore64(reinterpret_cast<uint64_t*>(&gUnrunHeld), reinterpret_cast<uint64_t>(t));    \
    return ret;                                                                             \
  }

// Reclaim's mark end, on the flipper: t, held (published, Runnable, never queued), joins its home CPU's
// queue, here or through that CPU's hand-over list and a wake IPI, as SpawnHandOver's push and IPI.
void UnrunHeldRelease(SccTcb* t) {
  IrqOff off;
  Cpu& c = ThisCpu();
  const uint32_t home = OrdLoad32(&t->cpu_home);
  if (home == c.index) {
    Enqueue(c, t);
    c.resched = 1;
    if (c.slice_end == 0) StartSlice(c);  // as SccRtSpawn: a CPU with no slice gets one
  } else {
    HandPushRemote(&gCpus[home].hand_remote, t);
    SendIpi(home, 0);
  }
}
#else
#define KRAKEN_UNRUN_REAL_HOLD(c, t, in, entry, ret)
#endif

#if defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 7
/* GC_DRIVER_TEST=yield_hold (thread_x64.h): the first build_exit that returns a name marks its thread; that thread's
   routine return then yields (ThreadYieldAtReturn) and blocks as a park does, but left at the return
   (kSavedAtYield: the slot entry put its results in the TCB), held until reclaim's mark end unparks it. Only that
   return is held: if the thread's next yield is another routine's (the reschedule flag was taken elsewhere first),
   its results do not carry the marked name, and the mark is dropped and counted as missed. */
SccTcb* gYieldHoldPending;  // the marked thread, until its next yield
uint64_t gYieldHoldName;    // the name its build_exit returned
uint64_t gYieldHeld;        // t: t held; t | 1: t released, its unpark's permit owed; 0: neither (YieldHoldTake)
static_assert(kTcbPrefix % 2 == 0 && kSlotStride % 2 == 0, "gYieldHeld: bit 0 of a TCB's address is free");
uint64_t gYieldHoldTaken;
uint64_t gYieldForced;  // yields forced (0 or 1)
uint64_t gYieldMissed;  // marks dropped at another routine's yield (0 or 1)
uint64_t gYieldEarly;   // held-thread runs before its release (another unpark woke it; the hold is dropped)

void YieldHoldMark(uint64_t name) {
  if (name == 0 || Cas64(&gYieldHoldTaken, 0, 1) != 0) return;
  OrdStore64(&gYieldHoldName, name);
  OrdStore64(reinterpret_cast<uint64_t*>(&gYieldHoldPending), reinterpret_cast<uint64_t>(CurrentTcb()));
  ThisCpu().resched = 1;  // the slot entry's return goes through ThreadYieldAtReturn
}

/* The held thread runs again (Resume's kSavedAtYield arm, or Schedule's return in YieldHoldPark): it takes the
   release's permit if the release is its. One word, gYieldHeld: YieldHoldPark sets it 0 -> t once (the mark is
   one-shot, gYieldHoldTaken), and after that it moves by CAS only: t -> 0 here (an early run), t -> t | 1 in
   reclaim_unrun_real_x64.h's YieldHoldAfter (the release, which then unparks t), t | 1 -> 0 here (the release's
   permit taken); bit 0 of a TCB's address is free (kTcbPrefix 0x100 into a kSlotStride-aligned slot,
   runtime_x64.cc :662; asserted beside the word). In every interleaving exactly one path takes the
   release's permit, and the word is 0 after it:
   - this run wins t -> 0 (another unpark woke it before the release): early; the release's CAS then fails, so it
     does not unpark, and this run keeps that other unpark's permit, as a park does;
   - the release wins t -> t | 1: exactly one later resume of t moves t | 1 -> 0 and ParkTakes; if another unpark
     ran t before the release's unpark, that permit is the one taken and the release's unpark sets it again, as that
     other unpark alone would have.
   Any other kSavedAtYield resume (another thread, or t with the word 0) fails both CASes. */
bool YieldHoldTake(SccTcb* t) {
  uint64_t held = reinterpret_cast<uint64_t>(t);
  if (Cas64(&gYieldHeld, held, 0) == held) {  // woken before its release
    Xadd64(&gYieldEarly, 1);
    return false;
  }
  return Cas64(&gYieldHeld, held | 1, 0) == (held | 1);
}

bool YieldHoldPark(Cpu& c) {
  SccTcb* self = CurrentTcb();
  if (reinterpret_cast<SccTcb*>(OrdLoad64(reinterpret_cast<const uint64_t*>(&gYieldHoldPending))) != self) return false;
  OrdStore64(reinterpret_cast<uint64_t*>(&gYieldHoldPending), 0);
  if (self->gprs.rax != OrdLoad64(&gYieldHoldName)) {  // another routine's results (the entry stored them)
    Xadd64(&gYieldMissed, 1);
    return false;
  }
  Xadd64(&gYieldForced, 1);
  SaveControl(self);
  self->saved = kSavedAtYield; KRAKEN_DRIVE_SAVED_AT_CALL(self); KRAKEN_PHASE_SWITCH_OUT(c, self)
  self->state = kThreadBlocked;
  StatAdd(&St().blocks, 1);
  OrdStore64(&gYieldHeld, reinterpret_cast<uint64_t>(self));
  Schedule(c, self);  // returns only if self runs on, its frames intact
  if (YieldHoldTake(self)) ParkTake(c, self);
  return true;
}
#endif

#endif  // KRAKEN_EFI_THREAD_UNRUN_REAL_X64_H_
