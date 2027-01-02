/*
 * Kraken EFI stub: debugging aids, shared by every file of the stub. Text
 * and values on the firmware console (EFIConOut, DV), and in debug images
 * (DEBUG=1 build.sh: KRAKEN_DEBUG) the wait for a debugger at the start of
 * efi_main (debug_wait), which runtime/efi/gdb/kraken.py (kraken-attach)
 * finds by name.
 */
#ifndef KRAKEN_EFI_DEBUG_H_
#define KRAKEN_EFI_DEBUG_H_

#include <efi.h>

/* Text on the firmware console (debug.cc): a string, or v in hex. */
void EFIConOut(EFI_SYSTEM_TABLE* st, const char16_t* s);
void EFIConOut(EFI_SYSTEM_TABLE* system_table, uint64_t v);
void EFIConOut(EFI_SYSTEM_TABLE* st, const void* s);
void Panic(const char* msg);
#define KRAKEN_STR_(x) #x
#define KRAKEN_STR(x) KRAKEN_STR_(x) /* expands x first: the line number */
#ifndef KRAKEN_PANIC_LINE  /* build.sh PANIC_LINE0=1 (a build-only test image): 0, for a line-neutral equivalence build */
#define KRAKEN_PANIC_LINE __LINE__
#endif
#define PANIC(msg) Panic(__FILE__ ":" KRAKEN_STR(KRAKEN_PANIC_LINE) ": " msg "\n")
EFI_STATUS InitVideo(EFI_SYSTEM_TABLE* system_table);
/* The firmware framebuffer InitVideo found: video_size bytes from
   video_base (physical, identity-mapped). */
extern uint32_t* video_base;
extern uint64_t video_size;
/* Draws code point c at (ox, oy); returns its width in pixels (8 or 16),
   or 0 if it does not fit on the screen. */
uint32_t PlotCharacter(uint32_t ox, uint32_t oy, uint32_t c, uint32_t fg,
                       uint32_t bg);
void DisplayString(const char* st);
/* The n bytes from st (NULs included), as DisplayString writes a string:
   to the serial port and the framebuffer. */
void DisplayChars(const char* st, uint64_t n);
/* The n bytes from st on the framebuffer only (DisplayChars without the
   serial port). */
void ScreenChars(const char* st, uint64_t n);

/* ----------------------------------------------------------------------
 * Serial frames (x64; on AArch64 SerialFrame sends nothing)
 *
 * What a raw unit observably does goes to the serial port in frames, so
 * that a harness can tell it apart from the kernel's own text on the same
 * port and so that nothing the unit prints can pass for its exit:
 *
 *   frame   = SOF kind seq len payload crc EOF
 *   SOF     = 0xF5
 *   kind    = one byte, SerialFrameKind
 *   seq     = 4 bytes, little-endian: 0 for the boot's first frame, then
 *             one more per frame
 *   len     = 8 bytes, little-endian: the payload's length
 *   payload = len bytes, sent as they are (no newline translation)
 *   crc     = 4 bytes, little-endian: CRC-32 (IEEE 802.3, the zlib one) of
 *             kind, seq, len and payload
 *   EOF     = 0xF6
 *
 * Outside frames the port carries only the kernel's text, which never holds
 * a byte of 0x80 or more (SerialPutc sends '?' for those), so SOF always
 * starts a frame, and a reader that starts in step (after the stub's banner;
 * the firmware's output before it may hold any byte) stays in step: the
 * unit's bytes only ever travel inside a payload whose length the kernel
 * wrote. A frame is sent whole: no other text or frame, from this or any
 * other CPU, comes between its SOF and its EOF.
 * -------------------------------------------------------------------- */
enum SerialFrameKind : uint8_t {
  kSerialFrameOut = 1,    // the bytes of one scc_rt_print call
  kSerialFrameExit = 2,   // scc_rt_exit_process: the status, 8 bytes
  kSerialFrameAbort = 3,  // scc_rt_abort: the abort code, then the refusal's cause
                          // (stack_x64.h, AbortCause; 0: none), 8 bytes each
  kSerialFrameFault = 4,  // a routine the kernel does not provide or a broken
                          // routine contract: the slot, then the unit's
                          // return address, 8 bytes each
  kSerialFrameTrap = 5,   // a CPU exception: vector, error code, rip, cr2, 8 bytes each
  kSerialFrameUnitTrap = 6,  // the same four words, when the unit's own instruction raised it (UnitTrap)
};
constexpr uint8_t kSerialFrameStart = 0xF5;
constexpr uint8_t kSerialFrameEnd = 0xF6;
/* Sends one frame of kind `kind` whose payload is the n bytes from p. */
void SerialFrame(SerialFrameKind kind, const void* p, uint64_t n);
void DisplayUint64(uint64_t v);
/* Writes v as `digits` (at most 16) hex digits, leading zeros included
   (DisplayUint64 drops them). */
void DisplayHex(uint64_t v, int digits);
/* Clears the screen, puts the cursor at the top left, and has DisplayChars
   draw glyphs `scale` times as large from then on (1 = 8x16 pixels). */
void DisplayClear(uint32_t scale);
/* How many text rows fit on the screen at that scale. */
uint32_t DisplayRows(uint32_t scale);
#ifdef KRAKEN_FB_SELFTEST
/* The framebuffer self-test (debug.cc). BeginSelfTest stops all other
   drawing (text goes to the serial port only), so that nothing overwrites
   the pattern; DrawSelfTestRows(k, n) draws rows y with y % n == k, so
   that n CPUs can share the work; EndSelfTest prints
   "fbtest done WxH stride S rgb|bgr base B size N pat P" (hex) on the
   serial port, P being the IA32_PAT read back on the CPU that prints. */
void BeginSelfTest();
void DrawSelfTestRows(uint32_t k, uint32_t n);
void EndSelfTest();
#endif
extern "C" void DebugSetIdleStatus();
extern "C" void DebugSetActiveStatus();

/* Prints "name: xVALUE"; needs an EFI_SYSTEM_TABLE* named system_table. */
#define DV(v)                               \
  {                                         \
    EFIConOut(system_table, u"" #v u": x"); \
    EFIConOut(system_table, v);             \
    EFIConOut(system_table, u"\r\n");       \
  }

/* The spin-loop hint. Always inlined, even at -O0 (debug images), and not
   in the per-ISA files: debug_wait must keep the PC inside itself while it
   spins, which kraken-attach (runtime/efi/gdb/kraken.py) relies on to find
   the stub. */
__attribute__((always_inline)) static inline void cpu_relax() {
#if defined(__x86_64__)
  __asm__ volatile("pause");
#elif defined(__aarch64__)
  __asm__ volatile("yield");
#else
#error "unsupported architecture"
#endif
}

#if defined(__x86_64__)
#include "ord_cpu_x64.h"  // IrqDisable
#endif

/* Masks interrupts on this CPU (x64: cli; AArch64: all of DAIF, as
   halt_forever does). The memory clobber keeps the compiler from moving
   memory accesses across it, so that what follows runs with interrupts
   masked. */
__attribute__((always_inline)) static inline void disable_interrupts() {
#if defined(__x86_64__)
  IrqDisable();
#elif defined(__aarch64__)
  __asm__ volatile("msr daifset, #0xf" ::: "memory");
#else
#error "unsupported architecture"
#endif
}

/* Ends a routine that wrote the write-combining framebuffer: its stores
   have arrived in framebuffer memory before anything this CPU does
   afterwards (x64: WcFence's SFENCE drains the write-combining buffers;
   AArch64: DSB ST completes them. DMB ST would only order them before later
   stores and does not ensure their completion, Arm ARM B2.6.2; DSB does,
   Arm ARM's completion rules). */
__attribute__((always_inline)) static inline void write_combining_fence() {
#if defined(__x86_64__)
  WcFence();
#elif defined(__aarch64__)
  __asm__ volatile("dsb st" ::: "memory");
#else
#error "unsupported architecture"
#endif
}

#ifdef KRAKEN_DEBUG
/* Spins until a debugger clears kraken_debug_wait (debug.cc). */
void debug_wait();
#endif

// BOARD_GFX_READOUT=1 (build.sh; stub/gfx_readout_x64.h): its two hooks,
// each written on an existing line (so that no line number, which PANIC
// prints, moves in an image built without it): the GOP mode list recorded
// in InitVideo (debug.cc) and the read-out, first in SetupPciFunctions
// (stub_x64.cc). Without the knob both are empty.
#if defined(KRAKEN_BOARD_GFX_READOUT) && KRAKEN_BOARD_GFX_READOUT
#include "gfx_readout_x64.h"
#define GFXRO_HOOK() BoardGfxReadout()
#define GFXRO_RECORD_GOP(gop, n, cur)                                                         \
  do {                                                                                        \
    gGfxGop.max_mode = static_cast<uint32_t>(n);                                              \
    gGfxGop.current = static_cast<uint32_t>(cur);                                             \
    gGfxGop.fb_base = (gop)->Mode->FrameBufferBase;                                           \
    gGfxGop.fb_size = (gop)->Mode->FrameBufferSize;                                           \
    for (UINTN m_ = 0; m_ < (n) && gGfxGop.count < gfxro::kGopModes; ++m_) {                  \
      EFI_GRAPHICS_OUTPUT_MODE_INFORMATION* mi_;                                              \
      UINTN sz_;                                                                              \
      if ((gop)->QueryMode((gop), static_cast<UINT32>(m_), &sz_, &mi_) != EFI_SUCCESS) continue; \
      gGfxGop.modes[gGfxGop.count++] = {mi_->HorizontalResolution, mi_->VerticalResolution,   \
                                        mi_->PixelsPerScanLine,                               \
                                        static_cast<uint32_t>(mi_->PixelFormat)};             \
    }                                                                                         \
  } while (0)
#else
#define GFXRO_HOOK() ((void)0)
#define GFXRO_RECORD_GOP(gop, n, cur) ((void)0)
#endif

// BOARD_GFX_FLIP=1 (build.sh; stub/gfx_flip_x64.h): its two hooks, written
// on existing lines of stub_x64.cc as GFXRO_HOOK is. Without the knob both
// are empty.
#if defined(KRAKEN_BOARD_GFX_FLIP) && KRAKEN_BOARD_GFX_FLIP
#include "gfx_flip_x64.h"
#define GFXFLIP_SETUP() GfxFlipSetup()
#if defined(KRAKEN_BOARD_GFX_GUC) && KRAKEN_BOARD_GFX_GUC
#define GFXFLIP_RUN() GfxGucRun()
#elif defined(KRAKEN_BOARD_GFX_CURSOR) && KRAKEN_BOARD_GFX_CURSOR
#define GFXFLIP_RUN() GfxCursorRun()
#else
#define GFXFLIP_RUN() GfxFlipRun()
#endif
#else
#define GFXFLIP_SETUP() ((void)0)
#define GFXFLIP_RUN() ((void)0)
#endif

// HEAP_TIME=1 (build.sh, a test build): the TSC around the heap's setup in
// SetupStacksAndTables (stub_x64.cc, HeapzBegin/HeapzEnd); otherwise empty.
#if defined(KRAKEN_HEAP_TIME) && KRAKEN_HEAP_TIME
void HeapzBegin();
void HeapzEnd();
#define KRAKEN_HEAPZ_BEGIN() HeapzBegin()
#define KRAKEN_HEAPZ_END() HeapzEnd()
#else
#define KRAKEN_HEAPZ_BEGIN() ((void)0)
#define KRAKEN_HEAPZ_END() ((void)0)
#endif

/* The HID mailbox (BOARD_HID_MBOX=1, build.sh; a test image,
   hid_mbox_x64.h): scc_rt_print's writer and screen filter, and the end
   lines at the unit's exit (runtime_x64.cc): the mailbox's and, when the
   cursor follows it (BOARD_GFX_CURSOR_SRC=1), the cursor's. Empty in every
   other image. */
#if defined(KRAKEN_BOARD_HID_MBOX) && KRAKEN_BOARD_HID_MBOX
#include "hid_mbox_x64.h"
#define KRAKEN_HID_MBOX_TAP(p, n) HidMboxTap(p, n);
#define KRAKEN_HID_MBOX_SHOWN(p, n) if (!HidMboxQuiet(p, n))
#if defined(KRAKEN_GB3_SRC) && KRAKEN_GB3_SRC == 1  // the cursor follows the mailbox: its end line too
#define KRAKEN_HID_MBOX_EXIT() HidMboxReport(); GfxCursorReport();
#elif defined(KRAKEN_GB7_KEYS)  // the console reads the keys: its teardown first, then the counts
#define KRAKEN_HID_MBOX_EXIT() GfxConsoleWait(status); HidMboxReport();
#else
#define KRAKEN_HID_MBOX_EXIT() HidMboxReport();
#endif
#else
#define KRAKEN_HID_MBOX_TAP(p, n)
#define KRAKEN_HID_MBOX_SHOWN(p, n)
#define KRAKEN_HID_MBOX_EXIT()
#endif

// KRAKEN_MARKER (build.sh, the marker's image): the mark bitmap's and the
// mark queues' setup right after HeapSetup (stub_x64.cc SetupHeap; marker_x64.h,
// markq_x64.h), and each CPU's mark worker beside its zeroer (smp_x64.cc,
// stub_x64.cc); otherwise empty.
#if defined(KRAKEN_MARKER) && KRAKEN_MARKER
void MarkBitmapInit();
void MarkqInit();
void MarkWorkersStart();
#define KRAKEN_MARK_INIT() (MarkBitmapInit(), MarkqInit())
#define KRAKEN_MARK_WORKERS_START() MarkWorkersStart();
#else
#define KRAKEN_MARK_INIT() ((void)0)
#define KRAKEN_MARK_WORKERS_START()
#endif

// MARKQ_SELFTEST=1 (build.sh; the marker only): the mark queue's chunk-pool self-test
// (markq_selftest_x64.cc; markq_pool_x64.h) on the BSP after the APs are up, and each AP's part;
// otherwise empty.
#if defined(KRAKEN_MARKER) && KRAKEN_MARKER && defined(KRAKEN_MARKQ_SELFTEST) && KRAKEN_MARKQ_SELFTEST == 1
void MarkqSelfTest(uint32_t aps);
void MarkqSelfTestAp();
#define KRAKEN_MARKQ_SELFTEST_RUN(aps) MarkqSelfTest(aps)
#define KRAKEN_MARKQ_SELFTEST_AP() MarkqSelfTestAp()
#elif defined(KRAKEN_MARKER) && KRAKEN_MARKER && defined(KRAKEN_MARKQ_SELFTEST) && \
    KRAKEN_MARKQ_SELFTEST == 2
// MARKQ_SELFTEST=2: the deques' steal drill (markq_steal_selftest_x64.cc) in the same place: the BSP owns a
// ring, CPU 1 steals from it.
void MarkqStealSelfTest(uint32_t aps);
void MarkqStealSelfTestAp();
#define KRAKEN_MARKQ_SELFTEST_RUN(aps) MarkqStealSelfTest(aps)
#define KRAKEN_MARKQ_SELFTEST_AP() MarkqStealSelfTestAp()
#else
#define KRAKEN_MARKQ_SELFTEST_RUN(aps) ((void)0)
#define KRAKEN_MARKQ_SELFTEST_AP() ((void)0)
#endif

// The heal's mark mode (build.sh KRAKEN_HEAL_MARK: the marker with COLOURS=1;
// heal_mark_x64.h): the mark-mode heal's setup right after HeapSetup (stub_x64.cc SetupHeap),
// Place's TAMS record (runtime_x64.cc, Place, interrupts masked) and heal_raw_selftest's mark checks
// (HEAL_SELFTEST=1); otherwise empty. heap_x64's take hook (KRAKEN_HEAL_MARK_TAKE) is heap_x64.h's: it
// expands in trusted code, so it is defined in a trusted file.
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
void HealMarkSetup(uint32_t cpus);
void HealMarkPlace();
void HealMarkSelfTest(uint64_t good, uint64_t bad);
#define KRAKEN_HEAL_MARK_INIT(cpus) HealMarkSetup(cpus)
#define KRAKEN_HEAL_MARK_PLACE() HealMarkPlace()
#define KRAKEN_HEAL_MARK_SELFTEST(good, bad) HealMarkSelfTest(good, bad)
#else
#define KRAKEN_HEAL_MARK_INIT(cpus) ((void)0)
#define KRAKEN_HEAL_MARK_PLACE() ((void)0)
#define KRAKEN_HEAL_MARK_SELFTEST(good, bad) ((void)0)
#endif

// KRAKEN_MARKER: the allocation colour's hooks in Place, HeapCpuNewBlock,
// HeapCpuRun and SccRtAlloc (runtime_x64.cc; marker_colour_x64.cc).
// Each sits on an existing line; elsewhere each is today's expression or empty.
#if defined(KRAKEN_MARKER) && KRAKEN_MARKER
struct AllocBlock;  // x64.h
uint64_t MarkPlaceLim(AllocBlock* b, uint64_t start, uint64_t end, uint64_t cur);
void MarkReclamp(AllocBlock* b);
void MarkNewGroup(uint64_t g, uint64_t bytes);
void MarkIrqRestore(uint64_t fl);
void MarkBirth(uint64_t base, uint64_t fl);
#define KRAKEN_MARK_PLACE_LIM(b, start, end, cur) MarkPlaceLim(b, start, end, cur)
#define KRAKEN_MARK_RECLAMP(b) MarkReclamp(b);
#define KRAKEN_MARK_NEW_GROUP(g, bytes) MarkNewGroup(g, bytes);
#define KRAKEN_MARK_IRQ_RESTORE(fl) MarkIrqRestore(fl)
#define KRAKEN_MARK_BIRTH(base, fl) MarkBirth(base, fl);
#else
#define KRAKEN_MARK_PLACE_LIM(b, start, end, cur) AllocLimHeap(b)
#define KRAKEN_MARK_RECLAMP(b)
#define KRAKEN_MARK_NEW_GROUP(g, bytes)
#define KRAKEN_MARK_IRQ_RESTORE(fl) IrqRestore(fl)
#define KRAKEN_MARK_BIRTH(base, fl)
#endif

// Rule BD5 at dispatch (colours_x64.cc PhaseCheckDispatch). Under the heal's mark mode (KRAKEN_HEAL_MARK,
// a lazy handshake: MarkHealDispatch sets a thread's mask for its own generation) BD5's one global phase
// does not hold, as under PHASE_COLOURS; MarkHealBd5Ok (marker_heal_x64.cc) is its rule, C4Dispatch's shape.
// Without PHASE_HS there is no handshake (every thread's ckpt stays 0): today's rule stands.
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK && defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
struct SccTcb;
bool MarkHealBd5Ok(const SccTcb* t);
bool MarkHealThreadOk(const SccTcb* t);
uint64_t MarkHealColourOf(uint64_t gen);
#define KRAKEN_BD5_BAD(t) (!MarkHealBd5Ok(t))
// The collection's thread count (colours_x64.cc PhaseThreadsCount), C4Count's shape: queued or parked threads lag.
#define KRAKEN_PHASE_THREAD_BAD(t, good) ((void)(good), !MarkHealThreadOk(t))
// BD5_NEG=stale: c(ck + 1), the one colour of the three that is neither t's generation's nor the one before.
#define KRAKEN_BD5_NEG_MASK(t) (kColourMask & ~MarkHealColourOf((t)->ckpt + 1))
#else
#define KRAKEN_BD5_NEG_MASK(t) (uint64_t{3} << kColourShift)
#define KRAKEN_BD5_BAD(t) (GoodColourOf((t)->bad_mask) != PhaseGood())
#define KRAKEN_PHASE_THREAD_BAD(t, good) (GoodColourOf((t)->bad_mask) != (good))
#endif

// GC_RECLAIM_TEST=1 (build.sh; reclaim_x64.h): the marker's dead groups, released at the unit's
// next GC_VERIFY collection with the oracle first. GC_RECLAIM=1: armed by the snapshot in MarkFlip and
// released by the flipper in MarkFlipDone, right after the heal's TAMS and h1c (KRAKEN_RECLAIM_RELEASE);
// a refused place waits for the collector (KRAKEN_ALLOC_WAIT_*). Otherwise every hook is empty.
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
void ReclaimSnapshot(uint64_t gen);
void ReclaimMarkEnd(uint64_t gen);
void ReclaimReport();
void ReclaimRelease();
#define KRAKEN_RECLAIM_SNAPSHOT(gen) ReclaimSnapshot(gen);
#define KRAKEN_RECLAIM_MARK_END(gen) ReclaimMarkEnd(gen); WaitWakeSettled();
#define KRAKEN_RECLAIM_AT_COLLECTION(walked, marks, bases, lo)
#define KRAKEN_RECLAIM_REPORT() ReclaimReport();
#define KRAKEN_RECLAIM_DEMAND() false
#define KRAKEN_RECLAIM_RELEASE() ReclaimRelease(); WaitWakeSettled();  // the snapshot's arm and the release settle
#define KRAKEN_RECLAIM_END_GEN(gen) gEndGen = gen;
#define KRAKEN_RECLAIM_SETTLED() PublishSettled();  // the settle word, before gLock is dropped
#define KRAKEN_RECLAIM_CAND_GEN(gen)
#define KRAKEN_RECLAIM_AUDIT_TERM(gen)
#define KRAKEN_RECLAIM_AUDIT_REPORT()
// The allocation wait (thread_x64.cc, at its end): a refused place waits for a settled generation.
struct Cpu;
struct SccTcb;
void WaitRefused(bool capped, bool run, uint64_t h, uint64_t k, uint64_t u);  // returns only to the abort
void WaitResume(Cpu& c, SccTcb* t);  // Resume of a thread left at a call, before its permit is taken
void WaitPermitBack(SccTcb* t);      // after it: the permit a waiter held stays for its next park
void WaitWakeSettled();              // after each settle site, reclaim's lock dropped
void WaitDrop(SccTcb* t);            // Reap: off the wait list
void WaitReport();                   // ReclaimReport's last line
#define KRAKEN_ALLOC_WAIT_MARK() const uint64_t wait_capped0 = HeapCountsOf(ThisCpuIndex()).rescan_capped;
#define KRAKEN_ALLOC_WAIT_REFUSAL() (HeapCountsOf(ThisCpuIndex()).rescan_capped != wait_capped0 ? uint64_t{3} : uint64_t{1})
#define KRAKEN_ALLOC_WAIT_PLACE_REFUSED(run) ((run) == 1 || (run) == 3)
#define KRAKEN_ALLOC_WAIT_REFUSED(run, take, h, k, u) \
  if (KRAKEN_ALLOC_WAIT_PLACE_REFUSED(run)) WaitRefused((run) == 3, (take) > kRunThreshold, h, k, u);
#define KRAKEN_ALLOC_WAIT_RESUME(c, t, how) if ((how) == kSavedAtCall) WaitResume(c, t);
#define KRAKEN_ALLOC_WAIT_PERMIT(t) WaitPermitBack(t);
#define KRAKEN_ALLOC_WAIT_DROP(t) WaitDrop(t);
#define KRAKEN_ALLOC_WAIT_REPORT() WaitReport();
// The retakes (reclaim_x64.cc; ReclaimReport's line after the wait line): block takes of groups the flipper
// released, by which CPU and in which generation, and whether a take in the release's generation reads the
// group young from its start (the release follows the heal's TAMS, so such a take never precedes it).
void RetakeRetired(uint64_t start, uint32_t cpu);    // HeapCpuNewBlock, at the retire
void RetakeTaken(uint64_t g, uint32_t cpu);          // HeapCpuNewBlock, after the take (g 0: none)
void RetakeReleasing(uint64_t first, uint64_t len);  // ReclaimRelease, before a listed group is released
void RetakeReport();                                 // ReclaimReport, after the wait line
#define KRAKEN_RETAKE_RETIRE(start, cpu) RetakeRetired(start, cpu);
#define KRAKEN_RETAKE_TAKE(g, cpu) RetakeTaken(g, cpu);
#define KRAKEN_RETAKE_REPORT() RetakeReport();
void PhaseFlipsLine();  // phase_x64.cc
#define KRAKEN_RECLAIM_ABORT_REPORT() ReclaimReport(); PhaseFlipsLine();  // the abort's end: the lines as they stand
#elif defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
void ReclaimSnapshot(uint64_t gen);
void ReclaimMarkEnd(uint64_t gen);
void ReclaimAtCollection(const uint64_t* marks, uint64_t* bases, uint64_t lo);
void ReclaimReport();
bool ReclaimDemand();
#define KRAKEN_RECLAIM_SNAPSHOT(gen) ReclaimSnapshot(gen);
#define KRAKEN_RECLAIM_MARK_END(gen) ReclaimMarkEnd(gen);
#define KRAKEN_RECLAIM_AT_COLLECTION(walked, marks, bases, lo) if (walked) ReclaimAtCollection(marks, bases, lo);
#define KRAKEN_RECLAIM_REPORT() ReclaimReport();
#define KRAKEN_RECLAIM_DEMAND() ReclaimDemand()  // an armed list waits: the unit's next call collects
#define KRAKEN_RECLAIM_RELEASE()
#if defined(KRAKEN_GC_VERIFY_ALLTHREADS) && KRAKEN_GC_VERIFY_ALLTHREADS
// The oracle walked every unit thread (gcmark_x64.cc): a list is refused only when this collection's
// walk was incomplete, its causes in the mask bits above kGateWords; a veto says whether a strict
// root reached the object or only a conservative word (a spawn argument or a yield result).
uint64_t SccGcOracleIncomplete();
uint64_t SccGcOracleStrictWord(uint64_t w);
#define KRAKEN_RECLAIM_ORACLE_PARTIAL() SccGcOracleIncomplete() != 0
#define KRAKEN_RECLAIM_PARTIAL_CAUSES(mask, k) mask |= SccGcOracleIncomplete() << ((k) + 1);
#define KRAKEN_RECLAIM_VETO_CLASS(marks, w) \
  if (((marks)[w] & SccGcOracleStrictWord(w)) != 0) PANIC("reclaim: release with the oracle disagreeing"); \
  if ((marks)[w] != 0) PANIC("reclaim: release with the oracle disagreeing (conservative root)");
#if KRAKEN_GC_VERIFY_ALLTHREADS == 2
// GC_VERIFY_ALLTHREADS=2 (reclaim_x64.cc, at the end): the audit. At the first collection after a
// cycle's term, every object the oracle reached in a group of that cycle's snapshot must be marked by
// the marker (a PANIC otherwise); elsewhere, an old unmarked one is only counted. Nothing is released.
void ReclaimAudit(const uint64_t* marks, uint64_t lo);
void ReclaimAuditTerm(uint64_t gen);
void ReclaimCandGen(uint64_t gen);
void ReclaimAuditKept();
void ReclaimAuditReport();
// The audit's compare report (reclaim_x64.cc): the oracle's frame-pair walk names the group of every target whose
// record is dead at start, SCOPED or not, read from the pair word only; an audit whose snapshot holds one counts.
void ReclaimDeadPairTarget(uint64_t t);
#define KRAKEN_GC_DEAD_PAIR_TARGET(t) ReclaimDeadPairTarget(t);
#undef KRAKEN_RECLAIM_AT_COLLECTION
#define KRAKEN_RECLAIM_AT_COLLECTION(walked, marks, bases, lo) \
  if (walked) {                                                  \
    ReclaimAudit(marks, lo);                                     \
    ReclaimAtCollection(marks, bases, lo);                       \
  }
#define KRAKEN_RECLAIM_CAND_GEN(gen) ReclaimCandGen(gen);
#define KRAKEN_RECLAIM_AUDIT_TERM(gen) OrdStore64(&gDemand, 1); ReclaimAuditTerm(gen);
#define KRAKEN_RECLAIM_AUDIT_ONLY(l, fl) \
  {                                      \
    ReclaimAuditKept();                  \
    (l).gen = 0;                         \
    (l).armed = false;                   \
    (l).n = 0;                           \
    KRAKEN_RECLAIM_LOS_CLEAR(l)          \
    SpinReleaseIrq32(&gLock, fl);        \
    continue;                            \
  }
#define KRAKEN_RECLAIM_AUDIT_REPORT() ReclaimAuditReport();
#else
#define KRAKEN_RECLAIM_CAND_GEN(gen)
#define KRAKEN_RECLAIM_AUDIT_TERM(gen)
#define KRAKEN_RECLAIM_AUDIT_ONLY(l, fl)
#define KRAKEN_RECLAIM_AUDIT_REPORT()
#define KRAKEN_GC_DEAD_PAIR_TARGET(t)
#endif
#else
#define KRAKEN_RECLAIM_ORACLE_PARTIAL() ReclaimUnitSpawns() != 0  // the oracle saw one thread of several
#define KRAKEN_RECLAIM_PARTIAL_CAUSES(mask, k)
#define KRAKEN_RECLAIM_VETO_CLASS(marks, w)
#define KRAKEN_RECLAIM_CAND_GEN(gen)
#define KRAKEN_RECLAIM_AUDIT_TERM(gen)
#define KRAKEN_RECLAIM_AUDIT_ONLY(l, fl)
#define KRAKEN_RECLAIM_AUDIT_REPORT()
#define KRAKEN_GC_DEAD_PAIR_TARGET(t)
#endif
#else
#define KRAKEN_GC_DEAD_PAIR_TARGET(t)
#define KRAKEN_RECLAIM_SNAPSHOT(gen)
#define KRAKEN_RECLAIM_MARK_END(gen)
#define KRAKEN_RECLAIM_AT_COLLECTION(walked, marks, bases, lo)
#define KRAKEN_RECLAIM_REPORT()
#define KRAKEN_RECLAIM_DEMAND() false
#define KRAKEN_RECLAIM_RELEASE()
#endif
#ifndef KRAKEN_RECLAIM_END_GEN  // no product release: no allocation wait
#define KRAKEN_RECLAIM_END_GEN(gen)
#define KRAKEN_RECLAIM_SETTLED()
#define KRAKEN_ALLOC_WAIT_MARK()
#define KRAKEN_ALLOC_WAIT_REFUSAL() 1
#define KRAKEN_ALLOC_WAIT_PLACE_REFUSED(run) ((run) == 1)
#define KRAKEN_ALLOC_WAIT_REFUSED(run, take, h, k, u)
#define KRAKEN_ALLOC_WAIT_RESUME(c, t, how)
#define KRAKEN_ALLOC_WAIT_PERMIT(t)
#define KRAKEN_ALLOC_WAIT_DROP(t)
#define KRAKEN_ALLOC_WAIT_REPORT()
#define KRAKEN_RECLAIM_ABORT_REPORT()
#define KRAKEN_RETAKE_RETIRE(start, cpu)
#define KRAKEN_RETAKE_TAKE(g, cpu)
#define KRAKEN_RETAKE_REPORT()
#endif
/* LOS=1 without GC_RECLAIM (thread_x64.cc, the allocation wait's block): only the large-object wait
   (kWaitLos) blocks, and its resume, permit and reap hooks are the wait's own. */
#if defined(KRAKEN_LOS) && KRAKEN_LOS && !(defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM)
struct Cpu;
struct SccTcb;
void WaitResume(Cpu& c, SccTcb* t);
void WaitPermitBack(SccTcb* t);
void WaitDrop(SccTcb* t);
#undef KRAKEN_ALLOC_WAIT_RESUME
#undef KRAKEN_ALLOC_WAIT_PERMIT
#undef KRAKEN_ALLOC_WAIT_DROP
#define KRAKEN_ALLOC_WAIT_RESUME(c, t, how) if ((how) == kSavedAtCall) WaitResume(c, t);
#define KRAKEN_ALLOC_WAIT_PERMIT(t) WaitPermitBack(t);
#define KRAKEN_ALLOC_WAIT_DROP(t) WaitDrop(t);
#endif

/* MARKER_DOM_HOLD (build.sh; a test build): the kill's hand-off wakes no victim (thread_x64.cc,
   DomHandOffVictim), so a parked victim stays blocked with its HOME dead and is never reaped: the
   marker's victim skip and phase 2 then see it every generation. Its objects are never marked and
   never needed only because it never runs again; a release would free them under a blocked TCB, so
   the first released group PANICs (reclaim_x64.cc). build.sh refuses the hold with GC_RECLAIM_TEST, and with
   GC_RECLAIM every armed list is refused (reclaim_x64.cc, kHeldVictim): no list is released in these images. */
#if defined(KRAKEN_MARKER_DOM_HOLD) && KRAKEN_MARKER_DOM_HOLD
#define KRAKEN_MARKER_DOM_HOLD_RELEASE() PANIC("reclaim: a release under MARKER_DOM_HOLD (a held victim's objects are unmarked)");
#else
#define KRAKEN_MARKER_DOM_HOLD_RELEASE()
#endif

/* FRAG_TRACE=1 (build.sh, with GC_RECLAIM_TEST; reclaim_x64.cc, at its end): report-only samples of S's
   free groups, the largest free stretch against all of them, at each released list and at a refused run,
   a line per placed run, and an end line at the unit's exit or abort. Same-line hooks, empty without the knob. */
#if defined(KRAKEN_FRAG_TRACE) && KRAKEN_FRAG_TRACE
#include <stdint.h>  // clang's own header
void FragRunRefused(bool by_s, uint64_t need);  // HeapCpuRun (masked): by S (no window) or by the budget
void FragRunPlaced(uint64_t need);              // HeapCpuRun (masked): a run placed
void FragReleased(uint64_t gen, uint64_t n);    // ReclaimAtCollection, after a list's release
void FragReport();                              // the unit's exit (ReclaimReport) or abort
#define KRAKEN_FRAG_RUN_S(run, need) if ((run) == 0) FragRunRefused(true, need); else FragRunPlaced(need);
#define KRAKEN_FRAG_RUN_ELSE(need) else FragRunRefused(false, need);
#define KRAKEN_FRAG_RELEASED(gen, n) FragReleased(gen, n);
#define KRAKEN_FRAG_REPORT() FragReport();
#else
#define KRAKEN_FRAG_RUN_S(run, need)
#define KRAKEN_FRAG_RUN_ELSE(need)
#define KRAKEN_FRAG_RELEASED(gen, n)
#define KRAKEN_FRAG_REPORT()
#endif

/* DOM_PUB_SELFTEST=1 (build.sh; the DOMAINS marker image only): the domain publication self-test's hooks
   (dom_pub_selftest_x64.cc), each a statement on its own line, and DOM_PUB_NEG's arms (1 no_reset, 2
   reset_after_inexact, 3 late_alloc, 4 exact_always, 5 no_round_b, 6 t2_short, 7 seg_short, 8 no_undo,
   9 retest_no_traced, 10 skip_e2: the inexact row drops its e+2 sample and must read VOID). Without them each
   statement hook is ((void)0) and each expression hook its operand. */
#if defined(KRAKEN_DOM_PUB_SELFTEST) && KRAKEN_DOM_PUB_SELFTEST
struct DomRecord;
void DomPubTestRoots();
void DomPubUndoHook(DomRecord* r, uint64_t p);
bool DomPubLateWanted(const DomRecord* r);
uint64_t DomPubLateSum(const DomRecord* r);
uint32_t DomPubOverNoTraced(const DomRecord* r);
uint64_t DomPubTestUncharge(uint64_t rec);
#define KRAKEN_DOM_PUB_TEST_ROOTS() DomPubTestRoots()
#define KRAKEN_DOM_PUB_TEST_UNCHARGE(rec) ((rec) = DomPubTestUncharge(rec))
#define KRAKEN_DOM_PUB_UNDO_HOOK(r, p) DomPubUndoHook(r, p)
#else
#define KRAKEN_DOM_PUB_TEST_ROOTS() ((void)0)
#define KRAKEN_DOM_PUB_TEST_UNCHARGE(rec) ((void)0)
#define KRAKEN_DOM_PUB_UNDO_HOOK(r, p) ((void)0)
#endif
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 1
#define KRAKEN_DOM_PUB_RESET_OK(e, x) false
#elif defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 2
#define KRAKEN_DOM_PUB_RESET_OK(e, x) ((e) >= 2)
#else
#define KRAKEN_DOM_PUB_RESET_OK(e, x) ((e) >= 2 && (x))
#endif
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 3
#define KRAKEN_DOM_PUB_LATE_ALLOC(r)                    \
  do {                                                  \
    if (DomPubLateWanted(r)) return DomPubLateSum(r);   \
  } while (0)
#else
#define KRAKEN_DOM_PUB_LATE_ALLOC(r) ((void)0)
#endif
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 4
#define KRAKEN_DOM_PUB_EXACT(x) true
#else
#define KRAKEN_DOM_PUB_EXACT(x) (x)
#endif
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 5
#define KRAKEN_DOM_PUB_NO_ROUND_B() return
#else
#define KRAKEN_DOM_PUB_NO_ROUND_B() ((void)0)
#endif
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 6
#define KRAKEN_DOM_PUB_T2_SHORT(n) ((n) - 4096)
#else
#define KRAKEN_DOM_PUB_T2_SHORT(n) (n)
#endif
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 7
#define KRAKEN_DOM_PUB_SEG_SHORT(n) ((n) - 4096)
#else
#define KRAKEN_DOM_PUB_SEG_SHORT(n) (n)
#endif
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 8
#define KRAKEN_DOM_PUB_UNDO_CHECK(x) false
#else
#define KRAKEN_DOM_PUB_UNDO_CHECK(x) (x)
#endif
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 9
#define KRAKEN_DOM_PUB_RETEST(r) return DomPubOverNoTraced(r)
#else
#define KRAKEN_DOM_PUB_RETEST(r) ((void)0)
#endif
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 10
#define KRAKEN_DOM_PUB_SKIP_E2() true
#else
#define KRAKEN_DOM_PUB_SKIP_E2() false
#endif

/* DOM_RETURN_TEST=1 (build.sh; the DOMAINS marker image only): the carve return self-test's hooks
   (dom_return_selftest_x64.cc), each a statement: a charge or refund reaching a record (TOUCH, counted when
   the record was returned), each carve return walk's start (WALK, with the generation's EXACT) and end
   (WALK_END), and each return (RETURNED), the test's charge
   words (WORDS, in DomK7bChargeWords) and its device names (DEVICE, in DevMemNamesDomain). Without them
   each is ((void)0). DOM_RETURN_NEG's arms (1 return_early, 2 no_reserved_check, 3 inexact_return,
   4 alloc_open_ignored) are at the carve return itself (domain_x64.cc, marker_dom_x64.cc). */
#if defined(KRAKEN_DOM_RETURN_TEST) && KRAKEN_DOM_RETURN_TEST
struct DomRecord;
void DomRetTestTouch(uint64_t name);
void DomRetTestWalk(bool exact);
void DomRetTestWalkEnd();
void DomRetTestReturned(const DomRecord* r, uint64_t amt, uint64_t g);
void DomRetTestWords(void (*f)(uint64_t name));
bool DomRetTestDevice(uint64_t name);
uint64_t DomRetTestCharged();
#define KRAKEN_DOM_RET_TOUCH(name) DomRetTestTouch(name)
#define KRAKEN_DOM_RET_WALK(exact) DomRetTestWalk(exact)
#define KRAKEN_DOM_RET_WALK_END() DomRetTestWalkEnd()
#define KRAKEN_DOM_RET_RETURNED(r, amt, g) DomRetTestReturned(r, amt, g)
#define KRAKEN_DOM_RET_WORDS(f) DomRetTestWords(f)
#define KRAKEN_DOM_RET_DEVICE(name) \
  if (DomRetTestDevice(name)) return true
#else
#define KRAKEN_DOM_RET_TOUCH(name) ((void)0)
#define KRAKEN_DOM_RET_WALK(exact) ((void)0)
#define KRAKEN_DOM_RET_WALK_END() ((void)0)
#define KRAKEN_DOM_RET_RETURNED(r, amt, g) ((void)0)
#define KRAKEN_DOM_RET_WORDS(f) ((void)0)
#define KRAKEN_DOM_RET_DEVICE(name) ((void)0)
#endif

/* DOM_FREE=1 (build.sh): the record free's hooks in the carve return (domain_x64.cc, DomReturnCarves,
   DomCarveReport), each a statement; without it, nothing. */
#if defined(KRAKEN_DOM_FREE) && KRAKEN_DOM_FREE
struct DomRecord;
struct DomSlabPage;
void DomFreeOne(DomRecord* r, DomSlabPage* h, uint64_t k, uint64_t g);
void DomFreeReport();
#define KRAKEN_DOM_FREE_ONE(r, h, k, g) DomFreeOne(r, h, k, g);
#define KRAKEN_DOM_FREE_REPORT() DomFreeReport();
#else
#define KRAKEN_DOM_FREE_ONE(r, h, k, g)
#define KRAKEN_DOM_FREE_REPORT()
#endif
/* DOM_FREE_VETO=1 (build.sh; with DOM_FREE): after the carve return's walk, its listed frees scanned with every CPU
   stopped, then freed (domain_x64.cc, DomFreeVetoAfterWalk; dom_free_veto_x64.cc), and its line after the free's
   (DomCarveReport); without it, nothing. */
#if defined(KRAKEN_DOM_FREE_VETO) && KRAKEN_DOM_FREE_VETO
void DomFreeVetoAfterWalk(uint64_t g, uint64_t from);
void DomFreeVetoReport();
#define KRAKEN_DOM_FREE_VETO_AFTER(g, from) DomFreeVetoAfterWalk(g, from);
#define KRAKEN_DOM_FREE_VETO_REPORT() DomFreeVetoReport();
#else
#define KRAKEN_DOM_FREE_VETO_AFTER(g, from)
#define KRAKEN_DOM_FREE_VETO_REPORT()
#endif
/* DOM_FREE_TEST=1 (build.sh; with DOM_FREE=1): the record free self-test's hooks (dom_free_selftest_x64.cc), each
   a statement: a free (the record's hdr before the zeroing and the walk's epoch), the test's root words for the
   marker's phase 2, its overflow mark for the reach tag (true: the generation reads as overflowed), and its own
   thread (null before it starts; the free veto reads that thread's TCB words, not its frame). */
#if defined(KRAKEN_DOM_FREE_TEST) && KRAKEN_DOM_FREE_TEST
void DomFreeTestFreed(uint64_t hdr, uint64_t g);
void DomFreeTestWords(void (*f)(uint64_t name));
bool DomFreeTestOverflow();
struct SccTcb;
const SccTcb* DomFreeTestSelf();
#define KRAKEN_DOM_FREE_TEST_FREED(hdr, g) DomFreeTestFreed(hdr, g);
#define KRAKEN_DOM_FREE_TEST_WORDS(f) DomFreeTestWords(f);
#define KRAKEN_DOM_FREE_TEST_OVERFLOW() DomFreeTestOverflow()
#define KRAKEN_DOM_FREE_TEST_SELF() DomFreeTestSelf()
#else
#define KRAKEN_DOM_FREE_TEST_FREED(hdr, g)
#define KRAKEN_DOM_FREE_TEST_WORDS(f)
#define KRAKEN_DOM_FREE_TEST_OVERFLOW() false
#define KRAKEN_DOM_FREE_TEST_SELF() static_cast<const SccTcb*>(nullptr)
#endif

#endif  // KRAKEN_EFI_DEBUG_H_
