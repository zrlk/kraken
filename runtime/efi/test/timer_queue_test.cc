/* Host test of the deadline queue's list operations (stub/timer_queue_x64.h):
   order and FIFO ties, unlink, expiry, and the cross-CPU cases:
   a remove through a queue that does not own the entry must change
   nothing, and a later insert on the owner must not link it twice.
   Build and run: runtime/efi/test/timer_queue_test.sh. With
   -DTIMER_QUEUE_MUTANT_OLD the unlink is the one before the fix (queued
   cleared even when the entry was not found), and the test must fail. */
#include <stdio.h>
#include <stdlib.h>

#include "../stub/timer_queue_x64.h"

#ifdef TIMER_QUEUE_MUTANT_OLD
static bool Unlink(TimerEntry** head, TimerEntry* e) {
  if (e->queued == 0) return true;
  int steps = 0;  // bounded: the old code can leave a cycle
  for (TimerEntry** p = head; *p != nullptr && steps < 64; p = &(*p)->next, ++steps) {
    if (*p == e) {
      *p = e->next;
      break;
    }
  }
  e->next = nullptr;
  e->queued = 0;
  return true;
}
static bool Link(TimerEntry** head, TimerEntry* e, uint64_t d) {
  e->deadline = d;
  TimerEntry** p = head;
  int steps = 0;
  while (*p != nullptr && (*p)->deadline <= d && steps++ < 64) p = &(*p)->next;
  e->next = *p;
  *p = e;
  e->queued = 1;
  return true;
}
#else
static bool Unlink(TimerEntry** head, TimerEntry* e) { return TimerQueueUnlink(head, e); }
static bool Link(TimerEntry** head, TimerEntry* e, uint64_t d) { return TimerQueueLink(head, e, d); }
#endif

static int gFail = 0, gChecks = 0;
static void Check(bool ok, const char* what) {
  ++gChecks;
  if (!ok) {
    ++gFail;
    printf("FAIL %s\n", what);
  }
}

// The queue at head is acyclic, sorted, every entry marked as in it; its
// length, or -1.
static int WellFormed(TimerEntry** head) {
  int n = 0;
  uint64_t last = 0;
  for (TimerEntry* e = *head; e != nullptr; e = e->next) {
    if (++n > 64) return -1;  // a cycle
    if (e->deadline < last) return -1;
    if (e->queued == 0) return -1;
    last = e->deadline;
  }
  return n;
}
static int Count(TimerEntry** head, TimerEntry* x) {
  int n = 0, steps = 0;
  for (TimerEntry* e = *head; e != nullptr && steps < 64; e = e->next, ++steps) n += e == x;
  return n;
}
// An insert as TimerInsert does it: unlink, then link (the kernel stops on
// a false from either).
static bool Insert(TimerEntry** head, TimerEntry* e, uint64_t d) { return Unlink(head, e) && Link(head, e, d); }

int main() {
  TimerEntry e[4] = {};
  TimerEntry* a = nullptr;  // CPU A's queue
  TimerEntry* b = nullptr;  // CPU B's queue

  // 1. Order, FIFO ties, unlink, expiry on one queue.
  Check(Insert(&a, &e[0], 30) && Insert(&a, &e[1], 10) && Insert(&a, &e[2], 30), "three inserts");
  Check(a == &e[1] && e[1].next == &e[0] && e[0].next == &e[2] && WellFormed(&a) == 3, "sorted, ties FIFO");
  Check(Insert(&a, &e[1], 40) && WellFormed(&a) == 3 && a == &e[0] && Count(&a, &e[1]) == 1,
        "a re-insert moves the entry");
  Check(Unlink(&a, &e[0]) && e[0].queued == 0 && WellFormed(&a) == 2, "unlink");
  Check(Unlink(&a, &e[0]) && WellFormed(&a) == 2, "an unlink of an entry in no queue changes nothing");
  TimerEntry* x = TimerQueuePopExpired(&a, 35);
  Check(x == &e[2] && e[2].queued == 0 && TimerQueuePopExpired(&a, 35) == nullptr && WellFormed(&a) == 1,
        "expiry takes the expired head only");
  Check(Unlink(&a, &e[1]) && a == nullptr, "the queue empty");

  // 2. Cross-CPU: inserted on A, removed on B, then inserted again on A.
  Check(Insert(&a, &e[0], 100) && Insert(&a, &e[1], 200), "two entries on A");
  bool removed_on_b = Unlink(&b, &e[0]);
  Check(!removed_on_b, "a remove through B's queue reports that B does not hold the entry");
  Check(e[0].queued != 0 && Count(&a, &e[0]) == 1 && WellFormed(&a) == 2 && b == nullptr,
        "and changes neither queue nor the entry");
  bool again = Insert(&a, &e[0], 150);
  Check(again && Count(&a, &e[0]) == 1 && WellFormed(&a) == 2, "a later insert on A links the entry once");
  // 3. An insert through B of an entry A holds is refused, both queues intact.
  Check(!Insert(&b, &e[1], 50) && b == nullptr && Count(&a, &e[1]) == 1 && WellFormed(&a) == 2,
        "an insert through B of A's entry is refused");
  // 4. A link of a still-queued entry is refused.
  Check(!Link(&a, &e[0], 10) && Count(&a, &e[0]) == 1 && WellFormed(&a) == 2,
        "a link of a queued entry is refused");
  // 5. After A lets it go, B may take it.
  Check(Unlink(&a, &e[0]) && Insert(&b, &e[0], 5) && WellFormed(&b) == 1 && WellFormed(&a) == 1,
        "handed over: unlinked on A, inserted on B");

  printf("timer_queue_test: %d checks, %d failures\n", gChecks, gFail);
  return gFail == 0 ? 0 : 1;
}
