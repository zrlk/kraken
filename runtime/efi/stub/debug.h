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
#define PANIC(msg) Panic(__FILE__ ":" KRAKEN_STR(__LINE__) ": " msg "\n")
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
  kSerialFrameAbort = 3,  // scc_rt_abort: the abort code, 8 bytes
  kSerialFrameFault = 4,  // a routine the kernel does not provide or a broken
                          // routine contract: the slot, then the unit's
                          // return address, 8 bytes each
  kSerialFrameTrap = 5,   // a CPU exception: vector, error code, rip, cr2,
                          // 8 bytes each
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

// GC_MARKER_TEST=2 (build.sh, the marker's test image): the mark bitmap's setup
// right after HeapSetup (stub_x64.cc SetupHeap; marker_x64.h); otherwise empty.
#if defined(KRAKEN_GC_MARKER_TEST) && KRAKEN_GC_MARKER_TEST == 2
void MarkBitmapInit();
#define KRAKEN_MARK_INIT() MarkBitmapInit()
#else
#define KRAKEN_MARK_INIT() ((void)0)
#endif

// The heal's mark mode (build.sh KRAKEN_HEAL_MARK: GC_MARKER_TEST=2 with COLOURS=1, DOMAINS=0;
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

// GC_MARKER_TEST=2: the allocation colour's hooks in Place, HeapCpuNewBlock,
// HeapCpuRun and SccRtAlloc (runtime_x64.cc; marker_colour_x64.cc).
// Each sits on an existing line; elsewhere each is today's expression or empty.
#if defined(KRAKEN_GC_MARKER_TEST) && KRAKEN_GC_MARKER_TEST == 2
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
#define KRAKEN_MARK_PLACE_LIM(b, start, end, cur) OrdLoad64(&(b)->lim)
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
// next GC_VERIFY collection with the oracle first; otherwise every hook is empty.
#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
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
#else
#define KRAKEN_RECLAIM_SNAPSHOT(gen)
#define KRAKEN_RECLAIM_MARK_END(gen)
#define KRAKEN_RECLAIM_AT_COLLECTION(walked, marks, bases, lo)
#define KRAKEN_RECLAIM_REPORT()
#define KRAKEN_RECLAIM_DEMAND() false
#endif

#endif  // KRAKEN_EFI_DEBUG_H_
