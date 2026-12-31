// GC_DRIVER_TEST=unrun_real (a test build; build.sh): thread_x64.cc's held never-run child, included on an
// existing line before SccRtSpawn, its hook written on an existing line, so that no line number (which PANIC
// prints) moves in an image built without it.
#ifndef KRAKEN_EFI_THREAD_UNRUN_REAL_X64_H_
#define KRAKEN_EFI_THREAD_UNRUN_REAL_X64_H_

#if defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 5
/* GC_DRIVER_TEST=unrun_real (a test build; reclaim_x64.cc): the unit's first spawned child is published on the
   spawning CPU and held off every queue and hand-over list, a never-run child across mark ends, until reclaim's
   mark end releases it (UnrunHeldRelease). */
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

#endif  // KRAKEN_EFI_THREAD_UNRUN_REAL_X64_H_
