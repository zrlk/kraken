/*
 * Kraken EFI stub, x86-64: the cursor test (BOARD_GFX_CURSOR=1 with
 * BOARD_GFX_FLIP=1, build.sh; test code). Included at the end of
 * gfx_flip_x64.cc, whose discovery, aperture test, interrupt binding and
 * restore it reuses; without the knob it is not compiled and the flip image
 * is unchanged.
 *
 * Steps (each register group ends with the write that arms it: PLANE_SURF
 * for plane 1, CUR_BASE for the cursor):
 *   C0  plane 1 gives up the top of the display buffer: level 0 watermark
 *       and buffer from the build (BOARD_GFX_CURSOR_WM), levels 1-5 and the
 *       transition watermark off, level 6 (the SAGV slot) left as read.
 *   C1  a 64x64 ARGB cursor in the freed blocks, moved along a square path
 *       one CUR_POS + CUR_BASE pair per vblank by the interrupt handler,
 *       held at each corner for a photo.
 *   C3  CUR_BASE armed with a second image, then CUR_POS written before the
 *       vblank: does the second image show?
 *   C2  the cursor enabled with no display buffer blocks (a glitch is
 *       expected), last before the restore.
 *   C4  the cursor off and its blocks freed, then plane 1's watermarks and
 *       buffer as read at the start.
 * With BOARD_GFX_CURSOR_SRC=1 or 2 the cursor follows a pointer instead
 * of the square path (C1p in place of C1, then C4; C3 and C2 are left out):
 * once a vblank the handler takes at most one report (dx, dy, buttons)
 * from GfxCursorMbox, adds it to the position, clamps the position to the
 * mode less the cursor's 64x64, and shows image 1 while button 0 is down,
 * image 0 otherwise. SRC=1 reads the pointer mailbox, whose own code
 * defines GfxCursorMbox and owns the cell's layout and ordering; SRC=2
 * defines it below as a scripted feeder (a mouse-like report table that
 * needs no USB), whose end position the QEMU rows check.
 * Underruns (DE_PIPE bit 31) are counted by the handler over the run, at
 * most one a frame: an underrun masks its own bit and the next vblank
 * unmasks it (a persistent underrun would otherwise raise again at once).
 * Before any write the image checks that the mode leaves room for the
 * cursor path and that both tuned buffers lie inside the blocks the
 * firmware gave plane 1; if not it says so and stops.
 *
 * Who writes the cursor registers: the main loop, except while gCurOwner is
 * 1, when only the handler does. To take them back the main loop stores 0
 * and waits until gVblanks has moved by 2: the handler counts a vblank as
 * its last action, so the run that moved it the second time began after
 * the store and wrote nothing, and the pair of the run before it has
 * latched. Handler and main loop run on the same CPU (see the top of
 * gfx_flip_x64.cc); the shared words go through OrdStore32/OrdLoad32.
 */

#if !defined(KRAKEN_GB3_TEST) || !defined(KRAKEN_GB3_TUNING) || !defined(KRAKEN_GB3_SRC)
#error "build with runtime/efi/build.sh BOARD_GFX_CURSOR=1 BOARD_GFX_CURSOR_WM=..."
#endif

#if KRAKEN_GB3_SRC != 0
// One pointer report, if one is waiting: movement since the last report
// and the buttons held (bit 0 the first). Called by the handler once a
// vblank, interrupts masked, on the CPU that runs the test.
bool GfxCursorMbox(int32_t* dx, int32_t* dy, uint32_t* buttons);
#endif

#if KRAKEN_GB3_SRC == 1
#include "hid_mbox_x64.h"  // BOARD_HID_MBOX=1: the pointer mailbox (its ordering is its own)
bool GfxCursorMbox(int32_t* dx, int32_t* dy, uint32_t* buttons) { return HidMboxMotion(dx, dy, buttons) != 0; }
#endif

#if KRAKEN_GB3_SRC == 2
namespace {
// The scripted feeder: each row is `reports` reports of (dx, dy, buttons),
// one a call; a row with reports but dx = dy = 0 and buttons = 0xFF is a
// gap of that many calls with no report. Rows 5-6 push past the right and
// bottom edges (the clamp), row 7 holds button 0 while moving.
struct FeedRow {
  int32_t dx, dy;
  uint32_t buttons, reports;
};
constexpr FeedRow kFeed[] = {
    {8, 0, 0, 100},       // right 800
    {0, 6, 0, 80},        // down 480
    {0, 0, 0xFF, 30},     // no reports
    {-5, -3, 0, 60},      // up-left 300, 180
    {3, 1, 0, 20},        // 60, 20
    {40, 0, 0, 100},      // right 4000: past the edge
    {0, 40, 0, 60},       // down 2400: past the edge
    {-7, -5, 1, 90},      // button 0 down, up-left 630, 450
    {0, 0, 0, 1},         // button 0 up
};
uint32_t gFeedRow;                     // handler-written; FeedDone reads it
uint32_t gFeedLeft = kFeed[0].reports;  // the handler's own
}  // namespace

bool GfxCursorMbox(int32_t* dx, int32_t* dy, uint32_t* buttons) {
  constexpr uint32_t kRows = sizeof kFeed / sizeof kFeed[0];
  uint32_t row = OrdLoad32(&gFeedRow);  // the main loop reads it (FeedDone)
  if (row >= kRows) return false;
  const FeedRow& r = kFeed[row];
  if (--gFeedLeft == 0) {
    OrdStore32(&gFeedRow, ++row);
    if (row < kRows) gFeedLeft = kFeed[row].reports;
  }
  if (r.buttons == 0xFF) return false;
  *dx = r.dx;
  *dy = r.dy;
  *buttons = r.buttons;
  return true;
}
// True once every row has been fed (read by the main loop: handler-written).
bool FeedDone() { return OrdLoad32(&gFeedRow) >= sizeof kFeed / sizeof kFeed[0]; }
#endif

namespace {

// Display registers in BAR0 (pipe A, plane 1, cursor A).
constexpr uint32_t kCurCtl = 0x70080, kCurBase = 0x70084, kCurPos = 0x70088, kCurSurfLive = 0x700AC;
constexpr uint32_t kCurWm0 = 0x70140, kCurWm1 = 0x70144, kCurBufCfg = 0x7017C;
constexpr uint32_t kPlaneWm0 = 0x70240, kPlaneWmTrans = 0x70268, kPlaneBufCfg = 0x7027C;
constexpr uint32_t kUnderrun = 1u << 31;
constexpr uint32_t kCur64Argb = 0x27;  // CUR_CTL mode: 64x64 32 bpp ARGB
constexpr uint32_t kWmEnable = 1u << 31;

// The build's tuning: plane 1 level 0 watermark, plane 1 buffer, cursor
// level 0 watermark, cursor buffer (build.sh checks them).
constexpr uint32_t kTune[] = {KRAKEN_GB3_TUNING};
static_assert(sizeof kTune / sizeof kTune[0] == 4, "four tuning values");
constexpr uint32_t kTunePlaneWm = kTune[0], kTunePlaneBuf = kTune[1];
constexpr uint32_t kTuneCurWm = KRAKEN_GB3_TEST == 2 ? (kTune[2] & ~0x7FFu) | ((kTune[2] & 0x7FFu) - 2) : kTune[2];
constexpr uint32_t kTuneCurBuf = kTune[3];

// Path: a square lap of 4 x kSide vblanks, a hold at each corner.
constexpr uint32_t kSide = 150;                // vblanks per side: a 10 s lap at 60 Hz
constexpr uint32_t kX0 = 100, kY0 = 100, kDx = 1700, kDy = 900;
constexpr uint64_t kHoldS = 60, kC2HoldS = 10, kPageHoldS = 10;
constexpr uint64_t kVblankMs = 1000;           // a vblank later than this is a timeout

// Written by the main loop, read by the handler.
uint32_t gCurOwner, gStepLimit, gImage;
// Written by the handler, read by the main loop.
uint32_t gUnderruns, gStep;
// The handler's own: the underrun bit is masked until the next vblank.
uint32_t gUnderrunMasked;
// Pointer state (SRC=1, 2), written by the handler, read by the main loop:
// position (x 15:0, y 31:16), buttons, reports taken, reports clamped.
uint32_t gPtrPos, gPtrButtons, gPtrReports, gPtrClamps;
// The clamp's bounds (the mode less 64), set by the main loop before the
// handler owns the cursor.
uint32_t gPtrMaxX, gPtrMaxY;

struct Kept {
  uint32_t plane_wm[6], plane_trans, plane_buf;
  uint32_t cur_ctl, cur_base, cur_pos, cur_wm0, cur_wm1, cur_buf;
};
Kept gKept;

uint32_t CurPos(uint32_t step) {
  uint32_t s = step % (4 * kSide), x = kX0, y = kY0;
  if (s < kSide) {
    x += s * kDx / kSide;
  } else if (s < 2 * kSide) {
    x += kDx;
    y += (s - kSide) * kDy / kSide;
  } else if (s < 3 * kSide) {
    x += kDx - (s - 2 * kSide) * kDx / kSide;
    y += kDy;
  } else {
    y += kDy - (s - 3 * kSide) * kDy / kSide;
  }
  return y << 16 | x;
}
uint32_t Image(uint32_t k) { return static_cast<uint32_t>((gFlip.b_index + 4 * k) << 12); }

#if KRAKEN_GB3_SRC != 0
// The handler's pointer step: at most one report, then the position clamped.
void PointerTick() {
  int32_t dx = 0, dy = 0;
  uint32_t buttons = 0;
  if (!GfxCursorMbox(&dx, &dy, &buttons)) return;
  uint32_t pos = OrdLoad32(&gPtrPos), mx = OrdLoad32(&gPtrMaxX), my = OrdLoad32(&gPtrMaxY);
  int64_t x = static_cast<int64_t>(pos & 0xFFFF) + dx, y = static_cast<int64_t>(pos >> 16) + dy;
  bool clamped = x < 0 || y < 0 || x > mx || y > my;
  if (KRAKEN_GB3_TEST != 4) {  // GB3_TEST=4: mutant, the clamp left out
    x = x < 0 ? 0 : (x > mx ? mx : x);
    y = y < 0 ? 0 : (y > my ? my : y);
  }
  x &= 0x1FFF;  // CUR_POS: x 12:0, y 28:16 (the sign bits stay clear)
  y &= 0x1FFF;
  OrdStore32(&gPtrPos, static_cast<uint32_t>(y) << 16 | static_cast<uint32_t>(x));
  OrdStore32(&gPtrButtons, buttons);
  OrdStore32(&gPtrReports, OrdLoad32(&gPtrReports) + 1);
  if (clamped) OrdStore32(&gPtrClamps, OrdLoad32(&gPtrClamps) + 1);
}
#endif

KRAKEN_SCC_ABI void CursorHandler(uint64_t, uint64_t) {
  OrdStore32(&gEntries, OrdLoad32(&gEntries) + 1);
  W(kMasterIntr, 0);
  uint32_t iir = R(kPipeIir);
  if (iir == 0xFFFFFFFFu) {  // master stays off; the main loop checks the vendor id
    OrdStore32(&gGone, 1);
    return;
  }
  W(kPipeIir, iir);
  if (iir & kFlipDone) OrdStore32(&gFlipDone, OrdLoad32(&gFlipDone) + 1);
  if (iir & kVblank) {
    if (OrdLoad32(&gUnderrunMasked) != 0) {  // one underrun interrupt a frame
      W(kPipeImr, R(kPipeImr) & ~kUnderrun);
      OrdStore32(&gUnderrunMasked, 0);
    }
    if (OrdLoad32(&gCurOwner) != 0) {
#if KRAKEN_GB3_SRC == 0
      uint32_t step = OrdLoad32(&gStep);
      if (step < OrdLoad32(&gStepLimit)) OrdStore32(&gStep, ++step);
      W(kCurPos, CurPos(step));
      W(kCurBase, Image(OrdLoad32(&gImage)));
#else
      PointerTick();
      W(kCurPos, OrdLoad32(&gPtrPos));
      W(kCurBase, Image((OrdLoad32(&gPtrButtons) & 1) != 0 ? 1 : 0));
#endif
    }
    OrdStore32(&gVblanks, OrdLoad32(&gVblanks) + 1);  // last: see the top of the file
  }
  if (iir & kUnderrun) {  // masked until the next vblank
    OrdStore32(&gUnderruns, OrdLoad32(&gUnderruns) + 1);
    W(kPipeImr, R(kPipeImr) | kUnderrun);
    OrdStore32(&gUnderrunMasked, 1);
  }
  if ((iir & (kVblank | kFlipDone | kUnderrun)) == 0) OrdStore32(&gSpurious, OrdLoad32(&gSpurious) + 1);
  W(kMasterIntr, kEnable);
}

// Waits until gVblanks has moved by n; false on a timeout.
bool WaitVblanks(uint32_t n) {
  uint32_t v = OrdLoad32(&gVblanks);
  uint64_t limit = gTicksPerSecond * kVblankMs / 1000, last = rdtsc();
  uint32_t seen = v;
  while (seen - v < n) {
    uint32_t now = OrdLoad32(&gVblanks);
    if (now != seen) {
      seen = now;
      last = rdtsc();
    } else if (rdtsc() - last > limit) {
      return false;
    }
  }
  return true;
}

// Arms plane 1 with its own surface and waits for the flip done.
bool ArmPlane() {
  uint32_t n = OrdLoad32(&gFlipDone);
  W(kPlaneSurf, gFlip.surf0);
  uint64_t limit = gTicksPerSecond * kFlipTimeoutMs / 1000, t0 = rdtsc();
  while (OrdLoad32(&gFlipDone) == n) {
    if (rdtsc() - t0 > limit) return false;
  }
  return true;
}

// The cursor registers back to the main loop (see the top of the file).
bool TakeCursor() {
  OrdStore32(&gCurOwner, 0);
  return WaitVblanks(2);
}

void Countdown(const char* what, uint64_t seconds) {
  for (uint64_t s = seconds; s > 0; s -= 10 < s ? 10 : s) {
    Say("gb3: ");
    Say(what);
    SayHex(", seconds left ", s);
    WaitMsec((10 < s ? 10 : s) * 1000);
  }
}

// Cursor images: two of 4 pages each (64x64, 4 bytes a pixel), free stolen
// pages behind free GGTT entries as BuildBuffer finds them, written
// through the aperture (WC, then SFENCE). Image k is a filled triangle,
// opaque premultiplied colour, transparent elsewhere.
bool BuildImages() {
  constexpr uint64_t n = 8;
  uint64_t index = FreeGgttRun(n, gFlip.g & ~63ull);
  if (index == 0) {
    Say("gb3: no free GGTT entries for the cursor images\n");
    return false;
  }
  if (DmarReservedOverlaps(gFlip.dsm, gFlip.dsm + (gFlip.dsm_pages << 12)) || KRAKEN_GB_FORCE_DSM) {
    // The board: free stolen pages by the plane's entries (gUsed, PrepareFree),
    // not by every present entry: the firmware maps all of stolen memory
    // (board9-1/9-2: 3c00 of 3c00 pages by that rule, 7e9 by the plane's).
    if (KRAKEN_GB3_TEST == 5) WalkGgtt(gfxro::GsmBytes(Cfg(kCfgGgc)) / 8);  // GB3_TEST=5: mutant, the old rule
    uint64_t first = FreeDsmRun(n);
    if (first == gFlip.dsm_pages) {
      Say("gb3: no free stolen memory for the cursor images\n");
      return false;
    }
    gFlip.b_dsm = gFlip.dsm + (first << 12);
    if (KRAKEN_GB_FORCE_DSM) {  // QEMU: the test mapping stands in for the reserved region
      for (uint64_t i = 0; i < n; ++i) DmarTestMapPage(kGpu, gFlip.b_dsm + (i << 12));
      Say("gb3: GB_FORCE_DSM: the stolen-memory path with test mappings (QEMU only)\n");
    }
  } else {
    SayHex("gb3: free stolen memory (not used here) at page ", FreeDsmRun(n));
    gFlip.b_dsm = AllocatePages(n);
    gFlip.b_ram = true;
    for (uint64_t i = 0; i < n; ++i) DmarTestMapPage(kGpu, gFlip.b_dsm + (i << 12));
    Say("gb3: stolen memory not in a reserved region: the images are RAM with test mappings\n");
  }
  gFlip.b_index = index;
  gFlip.b_pages = n;
  for (uint64_t i = 0; i < n; ++i) gSaved[i] = PteAt(index + i);  // Restore writes them back
  for (uint64_t i = 0; i < n; ++i) SetPte(index + i, (gFlip.b_dsm + (i << 12)) | 1);
  FlushGgtt();
  uint64_t ap = gFlip.aperture + (index << 12);
  MapWriteCombining(ap, n << 12);
  constexpr uint64_t kColour[2] = {0xFFFFFFFFFFFFFFFFull, 0xFFFF0000FFFF0000ull};
  for (uint64_t k = 0; k < 2; ++k) {
    for (uint64_t y = 0; y < 64; ++y) {
      uint64_t row = ap + (k * 4 << 12) + y * 256, w = (y + 2) & ~1ull;  // pixels, even
      if (w > 64) w = 64;
      GfxWcFillSfence(row, kColour[k], w / 2);
      if (w < 64) GfxWcFillSfence(row + w * 4, 0, (64 - w) / 2);
    }
  }
  SayHex("gb3: cursor images at GGTT entry ", index, "");
  SayHex(", stolen memory ", gFlip.b_dsm);
  return true;
}

void KeepReadOut() {
  for (uint32_t i = 0; i < 6; ++i) gKept.plane_wm[i] = R(kPlaneWm0 + 4 * i);
  gKept.plane_trans = R(kPlaneWmTrans);
  gKept.plane_buf = R(kPlaneBufCfg);
  gKept.cur_ctl = R(kCurCtl);
  gKept.cur_base = R(kCurBase);
  gKept.cur_pos = R(kCurPos);
  gKept.cur_wm0 = R(kCurWm0);
  gKept.cur_wm1 = R(kCurWm1);
  gKept.cur_buf = R(kCurBufCfg);
  SayHex("gb3: read-out plane 1 buffer ", gKept.plane_buf, "");
  SayHex(" level 0 ", gKept.plane_wm[0], "");
  SayHex(" level 6 ", R(kPlaneWm0 + 24), "");
  SayHex(", cursor control ", gKept.cur_ctl, "");
  SayHex(" buffer ", gKept.cur_buf);
}

bool Cur0() {
  W(kPlaneWm0, kTunePlaneWm);
  for (uint32_t i = 1; i < 6; ++i) W(kPlaneWm0 + 4 * i, 0);
  W(kPlaneWmTrans, 0);
  if (KRAKEN_GB3_TEST != 1) W(kPlaneBufCfg, kTunePlaneBuf);  // GB3_TEST=1: mutant, no shrink
  if (!ArmPlane()) return false;
  SayHex("gb3: C0 plane 1 buffer ", R(kPlaneBufCfg), "");
  SayHex(" level 0 ", R(kPlaneWm0));
  return true;
}

bool Cur1() {
  W(kCurWm0, kTuneCurWm);
  W(kCurWm1, kTuneCurWm & ~kWmEnable);
  W(kCurBufCfg, kTuneCurBuf);
  W(kCurCtl, kCur64Argb);
  W(kCurPos, CurPos(0));
  W(kCurBase, Image(0));
  if (!WaitVblanks(2)) return false;
  SayHex("gb3: C1 cursor on, live base ", R(kCurSurfLive));
  OrdStore32(&gImage, 0);
  OrdStore32(&gStep, 0);
  OrdStore32(&gStepLimit, 0);
  OrdStore32(&gCurOwner, 1);
  for (uint32_t corner = 1; corner <= 4; ++corner) {
    OrdStore32(&gStepLimit, corner * kSide);
    // The handler stops at the limit: one step a vblank.
    uint32_t last = OrdLoad32(&gStep);
    while (last < corner * kSide) {
      if (!WaitVblanks(1)) return false;
      last = OrdLoad32(&gStep);
    }
    SayHex("gb3: C1 corner ", corner, "");
    SayHex(", position ", R(kCurPos));
    Countdown("C1 corner held for the photo", kHoldS);
  }
  return TakeCursor();
}

#if KRAKEN_GB3_SRC != 0
// C1p: the cursor on at the middle of the mode, then the handler moves it by
// the pointer's reports. SRC=2 runs until the feeder is done (and 2 vblanks
// more, so its last pair has latched), with a status line every 10 s and at
// the end the position, buttons and counts. SRC=1 returns as soon as the
// handler owns the cursor: the unit that feeds the mailbox starts after this
// hook, and the handler keeps the cursor until power-off.
constexpr uint64_t kPtrS = 120;
void SayPointer(const char* what) {
  uint32_t p = OrdLoad32(&gPtrPos);
  Say("gb3: ");
  Say(what);
  SayHex(" pointer x ", p & 0xFFFF, "");
  SayHex(" y ", p >> 16, "");
  SayHex(" buttons ", OrdLoad32(&gPtrButtons), "");
  SayHex(" reports ", OrdLoad32(&gPtrReports), "");
  SayHex(" clamped ", OrdLoad32(&gPtrClamps), "");
  SayHex(", position register ", R(kCurPos));
}
bool Ptr1() {
  uint32_t w = (gFlip.size & 0xFFFF) + 1, h = (gFlip.size >> 16) + 1;
  OrdStore32(&gPtrMaxX, w - 64);
  OrdStore32(&gPtrMaxY, h - 64);
  OrdStore32(&gPtrPos, ((h - 64) / 2) << 16 | (w - 64) / 2);
  W(kCurWm0, kTuneCurWm);
  W(kCurWm1, kTuneCurWm & ~kWmEnable);
  W(kCurBufCfg, kTuneCurBuf);
  W(kCurCtl, kCur64Argb);
  W(kCurPos, OrdLoad32(&gPtrPos));
  W(kCurBase, Image(0));
  if (!WaitVblanks(2)) return false;
  SayHex("gb3: C1p cursor on, live base ", R(kCurSurfLive));
  SayPointer("C1p start");
  OrdStore32(&gCurOwner, 1);
  if (KRAKEN_GB3_SRC == 1) return true;
  uint64_t t0 = rdtsc(), next = 10;
  for (;;) {
    if (!WaitVblanks(1)) return false;
    uint64_t s = (rdtsc() - t0) / (gTicksPerSecond != 0 ? gTicksPerSecond : 1);
#if KRAKEN_GB3_SRC == 2
    if (FeedDone()) break;
#endif
    if (s > kPtrS) {
      Say("gb3: C1p the feeder did not finish in time\n");
      return false;
    }
    if (s >= next) {
      SayPointer("C1p");
      next += 10;
    }
  }
  if (!WaitVblanks(2)) return false;
  SayPointer("C1p end");
  Countdown("C1p end held for the photo", kPageHoldS);
  return TakeCursor();
}
#endif

bool Cur3() {
  if (!WaitVblanks(1)) return false;
  W(kCurBase, Image(1));
  W(kCurPos, CurPos(0));
  if (!WaitVblanks(2)) return false;
  uint32_t live = R(kCurSurfLive);
  Say(live == Image(1) ? "gb3: C3 second image shows after the CUR_POS write: yes"
                       : "gb3: C3 second image shows after the CUR_POS write: no");
  SayHex(" (live base ", live, ")\n");
  Countdown("C3 held for the photo", kPageHoldS);
  return true;
}

bool Cur2() {
  Say("gb3: C2 next: a cursor with no display buffer blocks; a visible glitch or underrun is expected; the restore follows\n");
  Countdown("C2 held page", kPageHoldS);
  uint32_t u = OrdLoad32(&gUnderruns);
  W(kCurCtl, 0);
  W(kCurBase, Image(0));
  if (!WaitVblanks(2)) return false;
  W(kCurBufCfg, 0);
  W(kCurCtl, kCur64Argb);
  W(kCurBase, Image(0));
  Countdown("C2 cursor with no blocks", kC2HoldS);
  SayHex("gb3: C2 underruns ", OrdLoad32(&gUnderruns) - u);
  return true;
}

// C4: plane 1's watermarks first when they fit the shrunk buffer, then the
// cursor off and its blocks freed, then plane 1's buffer (the two buffers
// never overlap).
bool Cur4() {
  // The cursor off first, whatever follows fails.
  W(kCurCtl, 0);
  W(kCurBase, gKept.cur_base);
  if (!WaitVblanks(2)) return false;
  uint32_t shrunk = ((kTunePlaneBuf >> 16) & 0x7FF) - (kTunePlaneBuf & 0x7FF) + 1;
  bool wm_first = true;  // every enabled kept level fits the shrunk buffer
  for (uint32_t i = 0; i < 6; ++i) {
    uint32_t wm = gKept.plane_wm[i];
    if ((wm & kWmEnable) != 0 && (wm & 0x7FF) >= shrunk) wm_first = false;
  }
  auto plane_wms = [] {
    for (uint32_t i = 0; i < 6; ++i) W(kPlaneWm0 + 4 * i, gKept.plane_wm[i]);
    W(kPlaneWmTrans, gKept.plane_trans);
  };
  if (wm_first) {
    plane_wms();
    if (!ArmPlane()) return false;
  }
  W(kCurBufCfg, gKept.cur_buf);
  W(kCurWm0, gKept.cur_wm0);
  W(kCurWm1, gKept.cur_wm1);
  W(kCurPos, gKept.cur_pos);
  W(kCurCtl, gKept.cur_ctl);
  W(kCurBase, gKept.cur_base);
  if (!WaitVblanks(2)) return false;
  if (!wm_first) plane_wms();
  W(kPlaneBufCfg, gKept.plane_buf);
  return ArmPlane();
}

// The kept values against the registers now.
bool Restored() {
  bool ok = R(kPlaneBufCfg) == gKept.plane_buf && R(kPlaneWmTrans) == gKept.plane_trans &&
            R(kCurCtl) == gKept.cur_ctl && R(kCurBufCfg) == gKept.cur_buf && R(kCurWm0) == gKept.cur_wm0 &&
            R(kCurWm1) == gKept.cur_wm1 && R(kCurPos) == gKept.cur_pos;
  for (uint32_t i = 0; i < 6; ++i) ok = ok && R(kPlaneWm0 + 4 * i) == gKept.plane_wm[i];
  return ok;
}

// Blocks [start, end] of a buffer register (end 26:16, start 10:0).
uint32_t BufStart(uint32_t b) { return b & 0x7FF; }
uint32_t BufEnd(uint32_t b) { return (b >> 16) & 0x7FF; }

// Before any write: the visible mode leaves room for the cursor path, and
// both tuned buffers lie inside the blocks the firmware gave plane 1.
const char* PreCheck() {
  uint32_t w = (gFlip.size & 0xFFFF) + 1, h = (gFlip.size >> 16) + 1;
  if (KRAKEN_GB3_SRC == 0 && (w < kX0 + kDx + 64 || h < kY0 + kDy + 64)) {
    return "the mode is too small for the cursor path: the run stops";
  }
  if (w < 64 || h < 64 || w > 0x2000 || h > 0x2000) return "the mode is outside 64x64 to 8192x8192: the run stops";
  uint32_t lo = BufStart(gKept.plane_buf), hi = BufEnd(gKept.plane_buf);
  constexpr uint32_t kBufs[] = {kTunePlaneBuf, kTuneCurBuf};
  for (uint32_t b : kBufs) {
    if (BufStart(b) < lo || BufEnd(b) > hi || lo > hi) {
      return "a tuned buffer lies outside the blocks the firmware gave plane 1: the run stops";
    }
  }
  return nullptr;
}

[[noreturn]] void CursorEnd(const char* why) {
  Say("gb3: ");
  Say(why);
  Say("\nfinal page: stays up; nothing else runs; power off\n");
  halt_forever();
}

}  // namespace

#if KRAKEN_GB3_SRC == 1
// The pointer's end state, for the run's end (the unit's exit): the handler
// may still be moving the cursor, so this is a snapshot.
void GfxCursorReport() {
  if (!gFlip.ready) {
    Say("gb3: the display was not set up: no cursor run\n");
    return;
  }
  SayPointer("C1p end");
}
#endif

void GfxCursorRun() {
  if (!gFlip.ready) {  // GfxFlipSetup did not run or found no display: say so
    Say("gb3: the display was not set up: the cursor test does not run\n");
    return;
  }
  SayHex("gb3: tuning plane_wm0=", kTunePlaneWm, "");
  SayHex(" plane_buf=", kTunePlaneBuf, "");
  SayHex(" cur_wm0=", kTuneCurWm, "");
  SayHex(" cur_buf=", kTuneCurBuf);
  SayHex("gb3: position source ", KRAKEN_GB3_SRC);
  KeepReadOut();
  if (const char* why = PreCheck()) {
    SayHex("gb3: mode size ", gFlip.size);
    CursorEnd(why);
  }
  // Diagnostics, the display's readers and the plane's pages (gfx_flip_x64.cc),
  // before the first GGTT write (the aperture test's entry).
  if (!PrepareFree()) CursorEnd("the run stops before any write");
  if (!ApertureTest()) CursorEnd("the run stops after the aperture test");
  if (!BuildImages()) CursorEnd("no cursor images: the run stops");
  gFlip.vector = IrqAllocate(&CursorHandler, 0, "gfx cursor");
  if (gFlip.vector == 0) {
    RestoreEntries();
    CursorEnd("no interrupt vector: the run stops");
  }
  Bind();
  W(kPipeImr, R(kPipeImr) & ~kUnderrun);
  W(kPipeIer, R(kPipeIer) | kUnderrun);
  // The hook runs with interrupts masked; the handler needs them on until
  // Restore (as GfxFlipRun).
  uint64_t rflags = IrqSaveCli();
  IrqRestore(rflags | kFlipIfBit);
  const char* stop = nullptr;
  if (!Cur0()) stop = "C0";
  uint32_t u01 = 0;
#if KRAKEN_GB3_SRC == 0
  if (stop == nullptr && !Cur1()) stop = "C1";
  u01 = OrdLoad32(&gUnderruns);
  if (stop == nullptr && !Cur3()) stop = "C3";
  if (stop == nullptr && !Cur2()) stop = "C2";
#else
  if (stop == nullptr && !Ptr1()) stop = "C1p";
  u01 = OrdLoad32(&gUnderruns);
#if KRAKEN_GB3_SRC == 1
  if (stop == nullptr) {
    // The handler keeps the cursor, vblank stays bound, and nothing is
    // restored: the unit runs next and the run ends at power-off.
    Say("gb3: C1p the cursor follows the pointer mailbox while the unit runs; no restore: power off to end\n");
    IrqSaveCli();
    IrqRestore(rflags);
    return;
  }
#endif
#endif
  if (stop != nullptr) {
    Say("gb3: timeout in ");
    Say(stop);
    Say("\n");
    // A stage that timed out may have left the handler owning the cursor:
    // take it back the usual way (the wait may time out too; go on).
    (void)TakeCursor();
  }
  bool gone = Gone(stop != nullptr ? "cursor test" : "before the restore");
  bool restored = false;
  if (!gone && KRAKEN_GB3_TEST != 3) restored = Cur4();  // GB3_TEST=3: the restore left out
  restored = restored && Restored();
  SayHex("gb3: underruns in C0 and C1 ", u01, "");
  SayHex(", in total ", OrdLoad32(&gUnderruns));
  Say(restored ? "gb3: read-out values restored: yes\n" : "gb3: read-out values restored: NO\n");
  SayHex("gb3: spurious ", OrdLoad32(&gSpurious));
  IrqSaveCli();
  Restore();
  IrqRestore(rflags);
  PollDmarFaults("at the end of the cursor test");
  CursorEnd(restored ? "plane and cursor restored; cursor test done" : "RESTORE FAILED: photograph the screen, power off");
}
