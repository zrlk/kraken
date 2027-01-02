/*
 * Kraken EFI stub, x86-64: the collection driver (gc_driver_x64.cc). Not trusted. GC_RECLAIM=1 only;
 * every hook below is empty in other images.
 *
 * - The raises: a heap budget take that brings the committed sum to the driver's published threshold
 *   (KRAKEN_GC_PACE_CHECK, HeapBudgetTake's success path), and an allocation refused by the heap or by its
 *   domain (KRAKEN_GC_REFUSED_RAISE, SccRtAlloc's refusal arm, before the wait). Each sets the request word;
 *   only its 0 -> 1 edge wakes the driver.
 * - KRAKEN_GC_CREDIT: every byte a released group credits back, the gross allocation's second term.
 * - KRAKEN_GC_DRIVER_END: the unit's end (SccRtExitProcess's head), the driver's stop and, with interrupts
 *   on, the wait for its acknowledgement.
 */
#ifndef KRAKEN_EFI_GC_DRIVER_X64_H_
#define KRAKEN_EFI_GC_DRIVER_X64_H_

#include <stdint.h>  // clang's own header

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
struct SccTcb;
enum GcRaiseKind : uint32_t { kGcRaisePace = 0, kGcRaiseHeap = 1, kGcRaiseDomain = 2, kGcRaiseFrame = 3, kGcRaiseKinds = 4 };
extern uint64_t gBudgetCredited;  // gc_driver_x64.cc: bytes credited back by released groups (locked adds)
// Any CPU, any context: one raise of kind; masked inside, so its count and its edge are one section.
void GcRaise(GcRaiseKind kind);
// HeapBudgetTake's success path (masked): the pace raise if the sum and the gross floor are reached.
void GcPaceCheck(uint64_t sum_after);
// KRAKEN_PHASE_START (phase_x64.h): the driver thread, on the boot CPU.
void GcDriverStart();
// SccRtExitProcess's head: the stop; with interrupts on, waits for the acknowledgement (it returns once it
// is in; until then the thread blocks and re-enters the end).
void GcDriverEnd(uint64_t status);
// ReclaimReport, after the wait line: the end's label, the driver line and its warning. No lock.
void GcDriverLine();
uint64_t GcDriverCycles();        // cycles started (PhaseReport's "of K")
const SccTcb* GcDriverTcb();      // the driver's TCB, or null before it runs
bool GcDriverAcked();             // the driver has acknowledged the stop
// thread_x64.cc (the wait block's file): the end's block, and its resume.
[[noreturn]] void GcEndBlock(SccTcb* self, uint64_t status);
bool GcEndResume(SccTcb* t);
#if defined(KRAKEN_GC_DRIVER_NEG) && KRAKEN_GC_DRIVER_NEG == 1  // GC_DRIVER_NEG=no_pace (a test build)
#define KRAKEN_GC_PACE_CHECK(got, sum)
#else
#define KRAKEN_GC_PACE_CHECK(got, sum) \
  if ((got) != 0) GcPaceCheck(sum);
#endif
#define KRAKEN_GC_CREDIT(bytes) Xadd64(&gBudgetCredited, bytes);
#define KRAKEN_GC_REFUSED_RAISE(place_refused) GcRaise((place_refused) ? kGcRaiseHeap : kGcRaiseDomain);
#define KRAKEN_GC_DRIVER_END(status) GcDriverEnd(status);
// GC_DRIVER_TEST=permit_held (a test build): the allocation wait's block and the end's block (thread_x64.cc) are
// entered holding a permit, as a remote unpark applied by the block's own drain leaves the thread.
#if defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 2
constexpr bool kGcPermitHeldTest = true;
#else
constexpr bool kGcPermitHeldTest = false;
#endif
// GC_DRIVER_TEST=empty_list (a test build): a mark end that lists no group keeps an empty list pending at its
// generation (reclaim_x64.cc), so a waiter's settle needs the cycle that releases it.
#if defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 3
constexpr bool kGcEmptyListTest = true;
#else
constexpr bool kGcEmptyListTest = false;
#endif
#else
#define KRAKEN_GC_PACE_CHECK(got, sum)
#define KRAKEN_GC_CREDIT(bytes)
#define KRAKEN_GC_REFUSED_RAISE(place_refused)
#define KRAKEN_GC_DRIVER_END(status)
constexpr bool kGcEmptyListTest = false;  // reclaim_x64.cc's mark end, in GC_RECLAIM_TEST images
constexpr bool kGcPermitHeldTest = false;  // LOS=1's large-object wait, in an image with no driver
#endif

#endif  // KRAKEN_EFI_GC_DRIVER_X64_H_
