/*
 * Kraken EFI stub, x86-64: the routines of smp_ord_x64.asm (NASM; each
 * one's instructions and their SDM cites are there), and the layout they
 * rely on (the equ lines at the top of smp_ord_x64.asm).
 */
#ifndef KRAKEN_EFI_SMP_ORD_X64_H_
#define KRAKEN_EFI_SMP_ORD_X64_H_

#include <stddef.h>  // offsetof
#include <stdint.h>

#include "runtime_x64.h"  // KRAKEN_SCC_ABI, SccTcb, kThreadBlocked
#include "x64.h"          // Cpu
#include "ord_x64.h"      // Xchg64, Cas64, OrdStore64, Xadd64

static_assert(offsetof(Cpu, index) == KRAKEN_SORD_CPU_INDEX && offsetof(Cpu, lock_depth) == KRAKEN_SORD_CPU_LOCK_DEPTH &&
                  offsetof(Cpu, wake_remote) == KRAKEN_SORD_CPU_WAKE_REMOTE && offsetof(Cpu, wake_head) == KRAKEN_SORD_CPU_WAKE_HEAD && offsetof(Cpu, resched) == KRAKEN_SORD_CPU_RESCHED && offsetof(Cpu, wake_pushes) == KRAKEN_SORD_CPU_WAKE_PUSHES && offsetof(Cpu, isr_stack_top) == KRAKEN_SORD_CPU_ISR_TOP,
              "smp_ord_x64.asm: its CPU_* equ lines (build.sh reads them)");
static_assert(offsetof(SccTcb, permit) == 16 && offsetof(SccTcb, state) == 304 && kThreadBlocked == 5 &&
                  offsetof(SccTcb, cpu_home) == 316 && sizeof(SccTcb::cpu_home) == 4 &&
                  offsetof(SccTcb, wake_next) == 384 && offsetof(SccTcb, remote_link) == 392 &&
                  offsetof(SccTcb, kernel_spare) + 8 * 3 == 440,
              "smp_ord_x64.asm: TCB_PERMIT, TCB_STATE, THREAD_BLOCKED, TCB_CPU_HOME, TCB_WAKE_NEXT, TCB_REMOTE_LINK, TCB_BOUND_FLAGS");
static_assert(offsetof(SccTcb, self) == 0 && offsetof(SccTcb, saved) == 312 && sizeof(SccTcb::saved) == 4 &&
                  offsetof(SccTcb, rq) == 320 && sizeof(RqNode) == 8 * 8 && sizeof(SccTcb::state) == 8 &&
                  kThreadAllocated == 1 && kSavedNone == 0,
              "smp_ord_x64.asm SlotPublish: TCB_SELF, TCB_SAVED, TCB_RQ, RQ_QWORDS, THREAD_ALLOCATED, SAVED_NONE "
              "(the header at tcb - 8, TCB_HEADER_OFF: runtime_x64.h, header_of)");
static_assert(offsetof(Cpu, wake_head) == 96 && offsetof(Cpu, resched) == 104 && offsetof(Cpu, wake_pushes) == 128 &&
                  offsetof(Cpu, isr_stack_top) == 16,
              "smp_ord_x64.asm: CPU_WAKE_HEAD, CPU_RESCHED, CPU_WAKE_PUSHES, CPU_ISR_TOP");

// A call (smp_x64.cc, CpuCall): on its caller's stack until done is set,
// pushed on the target's mailbox (Cpu::call_head, a lock-free stack) and
// answered in its handler. Only the call routines below touch its words:
// fn and a0..a2 the request, next the mailbox's link, done and r0..r2 the
// answer.
struct SmpCall {
  uint64_t fn, a0, a1, a2;
  SmpCall* next;
  uint64_t done, r0, r1, r2;
};
static_assert(offsetof(SmpCall, a0) == 8 && offsetof(SmpCall, next) == 32 && offsetof(SmpCall, done) == 40 &&
                  offsetof(SmpCall, r0) == 48 && sizeof(SmpCall) == 72,
              "smp_ord_x64.asm: CALL_FN..CALL_R2. 3 words in, 3 out: a call needing more passes a pointer to "
              "data it owns, ordered by that data's own lock");

extern "C" {
// Xchg64, Cas64, OrdStore64, Xadd64: declared in ord_x64.h (code here).
// IF := 0; MFENCE; LFENCE; wait for the ICR; ICR high := hi; ICR low := lo;
// IF as it was.
KRAKEN_SCC_ABI void XapicIpiSend(volatile uint32_t* lapic, uint32_t hi, uint32_t lo);
// Depth += 1, then take the lock; release the lock, then depth -= 1.
KRAKEN_SCC_ABI void SpinAcquireCounted32(uint32_t* l);
KRAKEN_SCC_ABI void SpinReleaseCounted32(uint32_t* l);
KRAKEN_SCC_ABI void SpinAcquireCounted64(uint64_t* l);
KRAKEN_SCC_ABI void SpinReleaseCounted64(uint64_t* l);
// Depth += 1, then *l := this CPU's index + 1 once free; that tag.
// Released by SpinReleaseCounted32.
KRAKEN_SCC_ABI uint32_t OwnerAcquireCounted32(uint32_t* l);
// Depth += 1 / -= 1.
KRAKEN_SCC_ABI void PreemptHoldEnter();
KRAKEN_SCC_ABI void PreemptHoldExit();
// LFENCE; then the TSC.
KRAKEN_SCC_ABI uint64_t LfenceRdtsc();
// The boot TSC check's probe (stub_x64.cc's TscProbe): the AP's one look,
// the request number answered (last if none); the BSP's one round, 1 if
// answered, with t0, t1, t2 in out[0..2].
KRAKEN_SCC_ABI uint32_t TscProbeStep(void* probe, uint32_t me, uint32_t last, uint64_t skew);
KRAKEN_SCC_ABI uint32_t TscProbeRound(void* probe, uint32_t target, uint32_t seq, uint64_t timeout,
                                      uint64_t* out);
// The permit and the wake of t (runtime_x64.cc, SccRtUnpark).
KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);
// Pushes t (its request word claimed) on the remote list at list: t's word
// := head | 1, then the locked push.
KRAKEN_SCC_ABI void WakePushRemote(SccTcb** list, SccTcb* t);
// t's request word := 0 (XCHG): its home, applying the request.
KRAKEN_SCC_ABI void RemoteClear(SccTcb* t);
// stack_x64.cc's StackPoolTake: [base, base + size) := 0 (REP STOSQ, size a
// multiple of 8), timed by the TSC, then the zeroing counts in z, this CPU's
// ZeroStat block: ranges += 1, bytes += size, ticks += t (one ADD each),
// max_ticks := max(max_ticks, t) with interrupts masked.
KRAKEN_SCC_ABI void StackZeroCount(uint64_t base, uint64_t size, void* z);
// page_alloc_x64.cc's Take: *listed -1 (LOCK DEC) when listed is not null;
// then bit `bit` of *w set (LOCK BTS); if it was clear, the 4 KiB page p
// zeroed (REP STOSQ). Returns the bit's old value (1: nothing zeroed).
KRAKEN_SCC_ABI uint64_t PageTakeCommit(uint64_t p, uint64_t* w, uint64_t bit, uint64_t* listed);
// page_alloc_x64.cc's PageFreeChecked: bit `bit` of *w cleared (LOCK BTR);
// if it was set, page pa pushed on cache (pa's first word := cache->head,
// head := pa, count + 1), then *listed + 1 (LOCK INC). Returns the old bit.
KRAKEN_SCC_ABI uint64_t PageFreeCommit(uint64_t* w, uint64_t bit, void* cache, uint64_t pa, uint64_t* listed);
// frame_alloc_x64.cc's FrameIsSplit: bit f % 64 of words[f / 64], read by
// one MOV load. Microsoft x64 (no KRAKEN_SCC_ABI), so FrameIsSplit is one
// tail jump: f in rcx, words in rdx.
extern "C" bool FrameBitLoad(uint64_t f, const uint64_t* words);
// *pending := 0 (XCHG), then the list at list taken whole (XCHG with 0).
KRAKEN_SCC_ABI SccTcb* IpiPendingClearThenTake(uint64_t* pending, SccTcb** list);
// ThreadUnparkTcb's push of t, its claim won, on the remote list of t's
// home and the wake IPI (thread_x64.cc); interrupts masked.
KRAKEN_SCC_ABI void ThreadUnparkRemote(SccTcb* t, uint32_t home, uint64_t in_handler);
// The unit-end stop's loads (smp_x64.cc), each in a routine its caller
// already called. *pending := 0 (XCHG), then *word and *kick (rax:rdx).
struct StopAndKick {
  uint64_t stop, kick;
};
KRAKEN_SCC_ABI StopAndKick IpiPendingClearThenLoad(uint64_t* pending, const uint64_t* word, const uint64_t* kick);
// 0 if *word >= want; else 1 if *acked != 0, 2 if not (word read first).
KRAKEN_SCC_ABI uint64_t SmpWaitLoad(const uint64_t* word, uint64_t want, const uint64_t* acked);
// OwnerAcquireCounted32(l), then *word (returned in place of the tag).
KRAKEN_SCC_ABI uint64_t OwnerAcquireCounted32Load(uint32_t* l, const uint64_t* word);
// A trap's loser: its six-word record rec, then its ack (*ack := 8), in
// that order (TrapStopClaim).
KRAKEN_SCC_ABI void StopTrapRecordAndAck(uint64_t* ack, uint64_t* rec, uint64_t vector, uint64_t error,
                                         uint64_t rip, uint64_t cr2, uint64_t rsp);
// 1 and the record's 5 words in out if *ack is 8 and rec holds a record
// (the ack read first); else 0.
KRAKEN_SCC_ABI uint64_t StopTrapRecordLoad(const uint64_t* ack, const uint64_t* rec, uint64_t* out);
// The old *p; *p := v (XCHG).
KRAKEN_SCC_ABI uint32_t Xchg32(uint32_t* p, uint32_t v);
// Pushes t (runnable, its home stored) on the hand-over list at list: t's
// link (wake_next) := head, then the locked push.
KRAKEN_SCC_ABI void HandPushRemote(SccTcb** list, SccTcb* t);
// *pending := 0 (XCHG), then the list at hand taken whole into *hand_out,
// then the list at wake taken whole and returned (XCHG with 0 each).
KRAKEN_SCC_ABI SccTcb* IpiPendingClearThenTake2(uint64_t* pending, SccTcb** wake, SccTcb** hand,
                                                SccTcb** hand_out);
// *a | *b (two plain loads): either remote list non-empty.
KRAKEN_SCC_ABI uint64_t RemoteWork2(const uint64_t* a, const uint64_t* b);
// The call's words (struct SmpCall above). The caller: req's fn, a0..a2,
// done := 0, then req pushed on the mailbox (its next := head, then LOCK
// CMPXCHG, again until it holds).
KRAKEN_SCC_ABI void CallPublish(SmpCall** mailbox, SmpCall* req, uint64_t fn, uint64_t a0, uint64_t a1, uint64_t a2);
// The target, in its handler: the mailbox taken whole (XCHG with 0) and put
// in arrival order; its first call returned, with its fn in *fn and its
// inputs in in[0..2] (null: none).
KRAKEN_SCC_ABI SmpCall* CallTakeFifo(SmpCall** mailbox, uint64_t* in, uint64_t* fn);
// e answered: its next loaded first, then its r0..r2 := out[0..2], then its
// done := 1; the next call returned and loaded as CallTakeFifo does.
KRAKEN_SCC_ABI SmpCall* CallAnswerNext(SmpCall* e, uint64_t* in, uint64_t* fn, const uint64_t* out);
// The caller's wait: 0 if *done is set, with the call's r0..r2 then copied
// to out (done read first); else 1 if *acked != 0, 2 if not.
KRAKEN_SCC_ABI uint64_t CallWaitLoad(const uint64_t* done, const uint64_t* acked, uint64_t* out);
// The round (smp_x64.cc; assembled only in the images that compile it,
// KRAKEN_SMP_ROUNDS). The holder of the round's lock: call[0] := fn,
// call[1] := arg, then *gen + 1 stored at gen and returned (plain stores in
// order). A CPU in its handler: *gen, then 0 if *seen >= it, else call[0..1]
// copied to out[0..1] and the generation returned (loads in order).
KRAKEN_SCC_ABI uint64_t RoundPublish(uint64_t* gen, uint64_t* call, void (*fn)(void*), void* arg);
KRAKEN_SCC_ABI uint64_t RoundTake(const uint64_t* gen, const uint64_t* call, const uint64_t* seen, uint64_t* out);
// SccRtSpawn's child (thread_x64.cc fills it on its own stack,
// and only SpawnPublish, on the same CPU, reads it): the argument
// registers, rsp (top - 8, also the stack word's address), rip, the bad
// mask, kernel_code, and the live count to add 1 to (null: added already).
struct SpawnInit {
  uint64_t rdi, rsi, rdx, rcx, r8, r9, rsp;
  uint64_t rip, bad_mask, kernel_code;
  uint64_t* live;
};
/* SpawnPublish(t, in, home, list): the child's publication, in
   program order, all plain stores but the two locked ones: *live += 1
   (LOCK XADD, if live); gpr := 0, then in's registers and rsp; the stack
   word := 0; rip, bad_mask, MXCSR (STMXCSR), kernel_code;
   saved := kSavedFull; state := kThreadRunnable; cpu_home := home; then, if
   list, t pushed on it (LOCK CMPXCHG, as HandPushRemote). */
KRAKEN_SCC_ABI void SpawnPublish(SccTcb* t, const SpawnInit* in, uint32_t home, SccTcb** list);
}  // extern "C"
static_assert(offsetof(SpawnInit, rsp) == 48 && offsetof(SpawnInit, rip) == 56 &&
                  offsetof(SpawnInit, bad_mask) == 64 && offsetof(SpawnInit, kernel_code) == 72 &&
                  offsetof(SpawnInit, live) == 80,
              "smp_ord_x64.asm SpawnPublish: SI_*");
static_assert(offsetof(SccTcb, gpr) == 160 && offsetof(SccTcb, gprs.rdi) == 200 &&
                  offsetof(SccTcb, gprs.rsi) == 192 && offsetof(SccTcb, gprs.rdx) == 168 &&
                  offsetof(SccTcb, gprs.rcx) == 176 && offsetof(SccTcb, gprs.r8) == 224 &&
                  offsetof(SccTcb, gprs.r9) == 232 && offsetof(SccTcb, gprs.rsp) == 216 &&
                  offsetof(SccTcb, rip) == 288 && offsetof(SccTcb, bad_mask) == 48 &&
                  offsetof(SccTcb, mxcsr) == 408 && offsetof(SccTcb, kernel_code) == 414 &&
                  sizeof(SccTcb::kernel_code) == 2 && kSavedFull == 2 && kThreadRunnable == 3,
              "smp_ord_x64.asm SpawnPublish: the TCB offsets");

#endif  // KRAKEN_EFI_SMP_ORD_X64_H_
