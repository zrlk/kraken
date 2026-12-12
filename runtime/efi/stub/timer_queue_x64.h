#ifndef KRAKEN_EFI_TIMER_QUEUE_X64_H_
#define KRAKEN_EFI_TIMER_QUEUE_X64_H_
/* The list operations of a CPU's deadline queue (thread_x64.h, "The deadline
   queue"), free of the kernel so that a host test can run them
   (runtime/efi/test/timer_queue_test.sh). The caller holds the queue: its
   own CPU's, interrupts masked.

   An entry's `queued` is 0 when it is in no queue, else the address of the
   head of the queue it is in (its owner). An unlink through another queue's
   head leaves the entry and both queues as they are and reports it, so a
   remove on a CPU that does not own the entry cannot leave the entry
   linked in its owner's queue with queued 0, where the next insert would
   link it twice. A link of an entry that is still queued is refused the
   same way. */
#include <stdint.h>

#include "x64.h"  // TimerEntry

/* Links e into the queue at *head, sorted by deadline, after the entries with
   the same deadline (first in, first out). False, with nothing changed,
   when e is still queued. */
inline bool TimerQueueLink(TimerEntry** head, TimerEntry* e, uint64_t deadline) {
  if (e->queued != 0) return false;
  e->deadline = deadline;
  TimerEntry** p = head;
  while (*p != nullptr && (*p)->deadline <= deadline) p = &(*p)->next;
  e->next = *p;
  *p = e;
  e->queued = reinterpret_cast<uint64_t>(head);
  return true;
}

/* Takes e out of the queue at *head. True when e is no longer queued (it
   was in this queue, or in none); false, with nothing changed, when it is
   in another queue or is marked as in this one but not found in it. */
inline bool TimerQueueUnlink(TimerEntry** head, TimerEntry* e) {
  if (e->queued == 0) return true;
  if (e->queued != reinterpret_cast<uint64_t>(head)) return false;
  for (TimerEntry** p = head; *p != nullptr; p = &(*p)->next) {
    if (*p == e) {
      *p = e->next;
      e->next = nullptr;
      e->queued = 0;
      return true;
    }
  }
  return false;
}

/* Takes the queue's first entry out if its deadline is at or before now:
   that entry, or null. */
inline TimerEntry* TimerQueuePopExpired(TimerEntry** head, uint64_t now) {
  TimerEntry* e = *head;
  if (e == nullptr || e->deadline > now) return nullptr;
  *head = e->next;
  e->next = nullptr;
  e->queued = 0;
  return e;
}

#endif  // KRAKEN_EFI_TIMER_QUEUE_X64_H_
