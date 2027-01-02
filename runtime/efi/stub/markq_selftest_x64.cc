// Kraken EFI stub, x86-64: the chunk pool's self-test (markq_pool_x64.h;
// build.sh MARKQ_SELFTEST=1; qemu_smoke.py --markq-test 1). Untrusted, test
// builds only.
//
// On the BSP after the APs are up, with every AP in MarkqSelfTestAp:
//   The churn: each CPU pops a chunk from the empty list and pushes it back, and
//       pops from the full list and pushes back, kRounds times, stamping the
//       chunk with its id: a chunk taken from the empty list is claimed
//       (a second holder finds another's stamp); one popped from the full list
//       is released by the stamp it carries, so only a racing second release
//       is counted there. Then the pool grows twice by a frame
//       (the empty list drained past the reserve), every chunk goes back,
//       and MarkPoolCycleEnd returns the two frames.
//   The ABA drill: On the BSP, a pop of the empty list stops after it
//       read {head, tag} and head->next (the pop point, empty outside this
//       test); CPU 1 then pops two chunks and pushes the first back, so the
//       head is the same chunk and its next is not; the stopped pop's Cas128
//       must lose on the tag.
// Each check prints `markq selftest: <text>: ok` or `: FAILED`, then
// `markq selftest: done, failures N`.

#include "markq_pool_x64.h"

#if KRAKEN_MARKQ_POOL
#include "debug.h"
#include "frame_alloc_x64.h"  // FramesFree
#include "ord_x64.h"          // Cas128
#include "smp_ord_x64.h"      // Cas64, OrdLoad32, OrdLoad64, OrdStore32, OrdStore64, Xadd64
#include "x64.h"              // ThisCpuIndex, kMaxCpus

extern uint32_t gCpuCount;  // stub_x64.cc

namespace {

constexpr uint64_t kRounds = 100000;
constexpr uint64_t kFree = ~uint64_t{0};

uint32_t gGo = 0;  // 1: the churn; 2: the drill's other side; 9: done (the APs return)
uint64_t gChurnDone = 0;
uint64_t gFailures = 0;
uint64_t gSeenTwice = 0;  // a chunk found held by another CPU
uint64_t gRoundsDone = 0;

// The ABA drill.
uint32_t gDrillStep = 0;  // 1: the BSP is stopped at the pop point; 2: CPU 1 has done its pops
uint64_t gDrillHeld = 0;
uint64_t gDrillB = 0;  // the chunk CPU 1 keeps: the stopped pop's stale next

void Line(const char* what, bool ok) {
  DisplayString("markq selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) Xadd64(&gFailures, 1);
}

// A chunk's stamp: its t[0].w0 holds the CPU that holds it (index + 1), or
// kFree; claimed by Cas64 so a second holder is seen, not raced past.
bool Claim(MarkChunk* c, uint64_t me) {
  uint64_t* w = &c->t[0].w0;
  const uint64_t o = Cas64(w, kFree, me);
  if (o != kFree) {
    Xadd64(&gSeenTwice, 1);
    return false;
  }
  return true;
}
void Unclaim(MarkChunk* c, uint64_t me) {
  if (Cas64(&c->t[0].w0, me, kFree) != me) Xadd64(&gSeenTwice, 1);
}

void Churn() {
  const uint64_t me = ThisCpuIndex() + 1;
  for (uint64_t i = 0; i < kRounds; ++i) {
    if (MarkChunk* c = MarkPoolTakeEmpty()) {
      Claim(c, me);
      if ((i & 1) != 0) {
        MarkPoolFullPush(c);  // via the full list half the time
        MarkChunk* f = MarkPoolFullPop();
        if (f != nullptr) {
          Unclaim(f, f->t[0].w0);  // whoever pushed it; a mismatch is counted by Unclaim's CAS
          MarkPoolPutEmpty(f);
        }
      } else {
        Unclaim(c, me);
        MarkPoolPutEmpty(c);
      }
    }
  }
  Xadd64(&gRoundsDone, kRounds);
}

// Every chunk the pool holds, stamped free (the churn's precondition). Takes
// exactly the pool's count, so the empty list empties and nothing grows.
void StampAllFree() {
  static MarkChunk* held[4096];
  const uint64_t n = MarkPoolChunks();
  if (n > 4096) PANIC("markq selftest: more chunks than the test holds");
  for (uint64_t k = 0; k < n; ++k) {
    held[k] = MarkPoolTakeEmpty();
    held[k]->t[0].w0 = kFree;
  }
  for (uint64_t k = 0; k < n; ++k) MarkPoolPutEmpty(held[k]);
}

// The drill's pop point, on the BSP only, once.
void DrillHook(void* head, uint64_t ptr, uint64_t tag) {
  (void)head, (void)ptr, (void)tag;
  if (ThisCpuIndex() != 0 || OrdLoad64(&gDrillHeld) != 0) return;
  OrdStore64(&gDrillHeld, 1);
  OrdStore32(&gDrillStep, 1);
  while (OrdLoad32(&gDrillStep) != 2) cpu_relax();
}

// CPU 1's side of the drill: pop A and B, push A back.
void DrillOther() {
  while (OrdLoad32(&gDrillStep) != 1) cpu_relax();
  MarkChunk* a = MarkPoolTakeEmpty();
  MarkChunk* b = MarkPoolTakeEmpty();
  if (a != nullptr) MarkPoolPutEmpty(a);
  OrdStore64(&gDrillB, reinterpret_cast<uint64_t>(b));
  OrdStore32(&gDrillStep, 2);
}

}  // namespace

void MarkqSelfTestAp() {
  uint32_t go;
  while ((go = OrdLoad32(&gGo)) == 0) cpu_relax();
  if (go == 9) return;
  Churn();
  Xadd64(&gChurnDone, 1);
  while ((go = OrdLoad32(&gGo)) < 2) cpu_relax();
  if (go == 9) return;
  if (ThisCpuIndex() == 1) DrillOther();
  while (OrdLoad32(&gGo) != 9) cpu_relax();
}

void MarkqSelfTest(uint32_t aps) {
  DisplayString("--- mark queue pool self-test ---\n");  // the pool was set up at boot (MarkqInit)
  const uint64_t reserve = MarkPoolChunks();
  Line("reserve on the empty list (2 chunks per CPU)",
       reserve == uint64_t{gCpuCount} * kMarkReserveChunks && MarkPoolEmptyCount() == reserve);
  StampAllFree();
  // The churn on every CPU.
  OrdStore32(&gGo, 1);
  Churn();
  while (OrdLoad64(&gChurnDone) < aps) cpu_relax();
  Line("every chunk seen once per pop", OrdLoad64(&gSeenTwice) == 0 && OrdLoad64(&gRoundsDone) == (aps + 1) * kRounds);
  Line("count conserved (pool = lists)", MarkPoolFullEmpty() && MarkPoolEmptyCount() == MarkPoolChunks() &&
                                           MarkPoolChunks() == reserve);
  // Growth: drain the empty list, then two more takes grow a frame each. FramesFree() must move by exactly
  // those two frames: nothing else takes or frees a frame meanwhile (the APs are in this test, before
  // EnterThread); a boot-time frame user added here would make the line flaky.
  const uint64_t free0 = FramesFree();
  static MarkChunk* held[4096];
  uint64_t n = 0;
  const uint64_t want = reserve + 2 * (kFrameBytes / kMarkChunkBytes);
  while (n < want && n < 4096) {
    MarkChunk* c = MarkPoolTakeEmpty();
    if (c == nullptr) break;
    held[n++] = c;
  }
  const bool grew = n == want && MarkPoolChunks() == want && FramesFree() == free0 - 2;
  for (uint64_t k = 0; k < n; ++k) MarkPoolPutEmpty(held[k]);
  MarkPoolCycleEnd(0);
  Line("grown 2 frames, returned 2", grew && FramesFree() == free0 && MarkPoolChunks() == reserve &&
                                         MarkPoolEmptyCount() == reserve);
  // The drill: the stale CAS.
  if (aps >= 1) {
    MarkPoolSetPopHook(&DrillHook);
    OrdStore32(&gGo, 2);
    MarkChunk* got = MarkPoolTakeEmpty();  // stops at the pop point; CPU 1 runs; then its Cas128 retries
    MarkPoolSetPopHook(nullptr);
    const MarkChunk* b = reinterpret_cast<const MarkChunk*>(OrdLoad64(&gDrillB));
    // A stale success would have handed out A and set the head to A's old next, B, which CPU 1 holds.
    const uint64_t head = OrdLoad64(reinterpret_cast<uint64_t*>(MarkPoolEmptyHead()));
    const bool lost = OrdLoad64(&gDrillHeld) == 1 && got != nullptr && got != b &&
                      (b == nullptr || reinterpret_cast<uint64_t>(b) != head);
    Line("A's stale CAS lost (tag)", lost);
    if (got != nullptr) MarkPoolPutEmpty(got);
    // After a stale success B is the list's head already; a second push would loop it.
    if (b != nullptr && lost) MarkPoolPutEmpty(const_cast<MarkChunk*>(b));
  } else {
    DisplayString("markq selftest: A's stale CAS lost (tag): VOID (needs 2 CPUs)\n");
  }
  OrdStore32(&gGo, 9);
  DisplayString("markq selftest: done, failures ");
  DisplayUint64(OrdLoad64(&gFailures));
  DisplayString("\n");
}

#endif  // KRAKEN_MARKQ_POOL
