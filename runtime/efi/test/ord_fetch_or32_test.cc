// Host test of OrdFetchOr32 (stub/ord_x64.asm): one LOCK CMPXCHG loop that
// sets bits in a naturally aligned doubleword. Single-thread: the old value
// is returned, the bits are set, the doublewords on either side are not
// touched. Two threads: each sets its own 16 bits of one shared word, one
// bit per call, in rounds; at the end of every round all 32 bits must be
// set (a lost update leaves one clear, or loses a round's done bit, which
// ends the run as a failure). The routine is called exactly as the
// runtime calls it (System V); ord_x64.asm is assembled for the host.
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern "C" {
uint32_t OrdFetchOr32(uint32_t* p, uint32_t bits);
uint32_t OrdLoad32(const uint32_t* p);
void OrdStore32(uint32_t* p, uint32_t v);
// Symbols ord_x64.asm names for routines this test never calls.
uint64_t gIsrStackBytes, gTimerMode, gX2apic;
void ExitThreadIrqOff() {}
void DomParkKilledIrqOff() {}
}

namespace {
int gFails = 0;
void Check(bool ok, const char* what) {
  if (!ok) {
    printf("FAIL %s\n", what);
    ++gFails;
  }
}

struct alignas(16) Words {
  uint32_t before, w, after, pad;
};
Words gShared;
uint32_t gGo, gDone;  // round number each thread waits for / has finished
constexpr uint32_t kRounds = 200000;

void* Setter(void* arg) {
  uint32_t half = static_cast<uint32_t>(reinterpret_cast<uintptr_t>(arg));
  for (uint32_t r = 1; r <= kRounds; ++r) {
    while (OrdLoad32(&gGo) != r) {}
    for (uint32_t b = 0; b < 16; ++b) OrdFetchOr32(&gShared.w, uint32_t{1} << (half * 16 + b));
    OrdFetchOr32(&gDone, uint32_t{1} << half);
  }
  return nullptr;
}
}  // namespace

int main() {
  Words s = {0xA5A5A5A5u, 0x10u, 0x5A5A5A5Au, 0};
  Check(OrdFetchOr32(&s.w, 0x6u) == 0x10u, "the old value is returned");
  Check(s.w == 0x16u, "the bits are set");
  Check(OrdFetchOr32(&s.w, 0x80000000u) == 0x16u && s.w == 0x80000016u, "bit 31 is set");
  Check(s.before == 0xA5A5A5A5u && s.after == 0x5A5A5A5Au, "the neighbouring doublewords are untouched");

  pthread_t t[2];
  for (uintptr_t i = 0; i < 2; ++i) pthread_create(&t[i], nullptr, Setter, reinterpret_cast<void*>(i));
  uint32_t lost = 0;
  for (uint32_t r = 1; r <= kRounds; ++r) {
    OrdStore32(&gShared.w, 0);
    OrdStore32(&gDone, 0);
    OrdStore32(&gGo, r);
    // A lost bit of gDone (it is set by the routine too) would wait for
    // ever: bounded, and a stuck round is a lost update.
    uint64_t spins = 0;
    while (OrdLoad32(&gDone) != 3u) {
      if (++spins == (uint64_t{1} << 31)) {
        printf("FAIL round %u: a thread's done bit was lost (word %08x)\n", r, OrdLoad32(&gShared.w));
        fflush(stdout);
        _Exit(1);
      }
    }
    if (OrdLoad32(&gShared.w) != 0xFFFFFFFFu) ++lost;
  }
  for (auto& x : t) pthread_join(x, nullptr);
  printf("rounds %u, rounds with a lost bit %u\n", kRounds, lost);
  Check(lost == 0, "two threads: no bit is lost");
  Check(gShared.before == 0 && gShared.after == 0, "two threads: the neighbours stay 0");
  if (gFails == 0) printf("ord_fetch_or32_test: all passed\n");
  return gFails == 0 ? 0 : 1;
}
