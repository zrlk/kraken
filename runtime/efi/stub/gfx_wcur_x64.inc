/*
 * Kraken EFI stub, x86-64: the cursor plane over the window scene
 * (GB7_CURSOR=1 with BOARD_GFX_WIN=1, 2 or 3, build.sh; test code).
 * Included inside gfx_win_x64.inc's namespace; without the knob it is not
 * compiled and the window images are unchanged.
 *
 * The GB-3 cursor (gfx_cursor_x64.inc, the cursor image) on the window
 * test's frames: before the first frame, with plane 1 on the firmware's
 * surface, plane 1 gives up the top of the display buffer for the cursor
 * (the build's BOARD_GFX_CURSOR_WM, as GB-3's C0) and a 64x64 ARGB cursor
 * is switched on (C1's registers); then, after each frame's flip done, the
 * main loop moves it: CUR_POS, then CUR_BASE with the image, which arms
 * both for the next vblank. After the plane is back on the firmware's
 * surface the cursor goes off and every register read at the start is
 * written back (as GB-3's C4), then compared.
 * Only the main loop writes the cursor registers (the GuC handler never
 * does), so there is no owner word as in the cursor image.
 * The position: WcurStep(f) for frame f, a path that crosses every
 * window. Image 1 (the second colour) while a window is being dragged,
 * image 0 otherwise.
 * The images: 8 pages (two of 64x64x4 bytes) behind a run of free GGTT
 * entries, from TakePages (free stolen memory on the board, frames with test
 * mappings in QEMU), written through the aperture (WC, then SFENCE). Their
 * entries are cleared at the end.
 * GB7_URUN=1: the handler counts pipe underruns from two vblanks after the
 * cursor on to the start of WcurOff, and apart from them the ones outside
 * (the firmware's watermarks live; gfx_flip_x64.cc); the summary prints both. GB7_TEST=16 (with
 * GB7_URUN=1): the cursor's level 0 watermark two blocks short (as
 * GB3_TEST=2): underruns must be seen.
 */

#if !defined(KRAKEN_GB3_TUNING)
#error "GB7_CURSOR=1 needs BOARD_GFX_CURSOR_WM (runtime/efi/build.sh)"
#endif

// Display registers in BAR0 (pipe A, plane 1, cursor A), as gfx_cursor_x64.inc's.
constexpr uint32_t kWcCtl = 0x70080, kWcBase = 0x70084, kWcPos = 0x70088, kWcSurfLive = 0x700AC;
constexpr uint32_t kWcWm0 = 0x70140, kWcWm1 = 0x70144, kWcBufCfg = 0x7017C;
constexpr uint32_t kWcPlaneWm0 = 0x70240, kWcPlaneWmTrans = 0x70268, kWcPlaneBufCfg = 0x7027C;
constexpr uint32_t kWc64Argb = 0x27;  // CUR_CTL mode: 64x64 32 bpp ARGB
constexpr uint32_t kWcWmEnable = 1u << 31;
constexpr uint32_t kWcTune[] = {KRAKEN_GB3_TUNING};
static_assert(sizeof kWcTune / sizeof kWcTune[0] == 4, "four tuning values");
constexpr uint32_t kWcTunePlaneWm = kWcTune[0], kWcTunePlaneBuf = kWcTune[1];
constexpr uint32_t kWcTuneCurWm = KRAKEN_GB7_TEST == 16 ? (kWcTune[2] & ~0x7FFu) | ((kWcTune[2] & 0x7FFu) - 2) : kWcTune[2];
constexpr uint32_t kWcTuneCurBuf = kWcTune[3];  // GB7_TEST=16: mutant, the cursor's watermark two blocks short
static_assert(KRAKEN_GB7_TEST != 16 || (kWcTune[2] & 0x7FFu) >= 2, "GB7_TEST=16: the cursor's watermark has two blocks to lose");
constexpr uint64_t kWcPages = 8;
constexpr uint64_t kWcVblankMs = 1000;

struct WcurState {
  uint32_t plane_wm[6], plane_trans, plane_buf;
  uint32_t cur_ctl, cur_base, cur_pos, cur_wm0, cur_wm1, cur_buf;
  uint64_t index;  // the images' first GGTT entry; 0: none taken
  Pages p;
  uint32_t moves, last_pos, last_base, live_ok, live_checks;
  bool on, restored, cleared;
};
WcurState gWc;

uint32_t WcurImage(uint32_t k) { return static_cast<uint32_t>((gWc.index + 4 * k) << 12); }

uint32_t WcurBufStart(uint32_t b) { return b & 0x7FF; }
uint32_t WcurBufEnd(uint32_t b) { return (b >> 16) & 0x7FF; }

bool WcurVblanks(uint32_t n) {
  uint32_t v = OrdLoad32(&gVblanks), seen = v;
  uint64_t limit = gTicksPerSecond * kWcVblankMs / 1000, last = rdtsc();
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

// Plane 1 armed with the firmware's surface (where it is before the first
// frame and after the flip back), and its flip done.
bool WcurArmPlane() {
  uint32_t n = OrdLoad32(&gFlipDone);
  W(kPlaneSurf, gFlip.surf0);
  return WinWaitFlip(n);
}

// The path for frame f: a lap of a rectangle inside the mode less the
// cursor, kWcLap frames, so that the cursor crosses every window.
constexpr uint32_t kWcLap = KRAKEN_GB7_SHORT ? 16 : 480;
uint32_t WcurStep(uint32_t f) {
  uint32_t w = gN.w > 64 + 200 ? gN.w - 64 - 200 : 1, h = gN.h > 64 + 200 ? gN.h - 64 - 200 : 1;
  uint32_t q = kWcLap / 4, s = f % kWcLap, x = 100, y = 100;
  if (s < q) {
    x += s * w / q;
  } else if (s < 2 * q) {
    x += w, y += (s - q) * h / q;
  } else if (s < 3 * q) {
    x += w - (s - 2 * q) * w / q, y += h;
  } else {
    y += h - (s - 3 * q) * h / q;
  }
  return y << 16 | x;
}

// Before any write: the mode can hold the cursor, and both tuned buffers lie
// inside the blocks the firmware gave plane 1. Null, or why not.
const char* WcurPreCheck() {
  uint32_t lo = WcurBufStart(gWc.plane_buf), hi = WcurBufEnd(gWc.plane_buf);
  if (gN.w < 64 + 300 || gN.h < 64 + 300 || gN.w > 0x2000 || gN.h > 0x2000) return "the mode does not fit the cursor's path";
  constexpr uint32_t kBufs[] = {kWcTunePlaneBuf, kWcTuneCurBuf};
  for (uint32_t b : kBufs) {
    if (WcurBufStart(b) < lo || WcurBufEnd(b) > hi || lo > hi) return "a tuned buffer lies outside the blocks the firmware gave plane 1";
  }
  return nullptr;
}

// The images: two triangles, opaque premultiplied colour, transparent elsewhere.
bool WcurImages() {
  gWc.index = FreeGgttRun(kWcPages, gN.dg);  // below D's run (and so below G's)
  if (gWc.index == 0) {
    Say("gb7: cursor: no free GGTT entries for its images\n");
    return false;
  }
  if (!TakePages("the cursor images", kWcPages, &gWc.p)) {
    gWc.index = 0;
    return false;
  }
  for (uint64_t i = 0; i < kWcPages; ++i) SetPte(gWc.index + i, gWc.p.At(i) | 1);
  FlushGgtt();
  uint64_t ap = gFlip.aperture + (gWc.index << 12);
  // MapWriteCombining wants interrupts masked (no handler may touch the
  // range while its pages are not present; none touches this one anyway).
  uint64_t rflags = IrqSaveCli();
  MapWriteCombining(ap, kWcPages << 12);
  IrqRestore(rflags);
  constexpr uint64_t kColour[2] = {0xFFFFFFFFFFFFFFFFull, 0xFFFF0000FFFF0000ull};
  for (uint64_t k = 0; k < 2; ++k) {
    for (uint64_t y = 0; y < 64; ++y) {
      uint64_t row = ap + (k * 4 << 12) + y * 256, w = (y + 2) & ~1ull;  // pixels, even
      if (w > 64) w = 64;
      GfxWcFillSfence(row, kColour[k], w / 2);
      if (w < 64) GfxWcFillSfence(row + w * 4, 0, (64 - w) / 2);
    }
  }
  SayHex("gb7: cursor images at GGTT entry ", gWc.index, "");
  SayHex(gW.ram ? ", in frames from " : ", stolen memory ", gWc.p.At(0));
  return true;
}

// Before the first frame: read out, check, the images, plane 1's buffer
// shrunk (C0), the cursor on at its first position (C1). False: the
// cursor is left off and every register as read (the frames run without it).
bool WcurOn() {
  for (uint32_t i = 0; i < 6; ++i) gWc.plane_wm[i] = R(kWcPlaneWm0 + 4 * i);
  gWc.plane_trans = R(kWcPlaneWmTrans);
  gWc.plane_buf = R(kWcPlaneBufCfg);
  gWc.cur_ctl = R(kWcCtl);
  gWc.cur_base = R(kWcBase);
  gWc.cur_pos = R(kWcPos);
  gWc.cur_wm0 = R(kWcWm0);
  gWc.cur_wm1 = R(kWcWm1);
  gWc.cur_buf = R(kWcBufCfg);
  SayHex("gb7: cursor: read-out plane 1 buffer ", gWc.plane_buf, "");
  SayHex(" level 0 ", gWc.plane_wm[0], "");
  SayHex(", cursor control ", gWc.cur_ctl, "");
  SayHex(" buffer ", gWc.cur_buf);
  if (const char* why = WcurPreCheck()) {
    Say("gb7: cursor: ");
    Say(why);
    Say(": the frames run without it\n");
    return false;
  }
  if (!WcurImages()) return false;
  W(kWcPlaneWm0, kWcTunePlaneWm);
  for (uint32_t i = 1; i < 6; ++i) W(kWcPlaneWm0 + 4 * i, 0);
  W(kWcPlaneWmTrans, 0);
  W(kWcPlaneBufCfg, kWcTunePlaneBuf);
  if (!WcurArmPlane()) {
    Say("gb7: cursor: no flip done for plane 1's shrunk buffer\n");
    return false;
  }
  W(kWcWm0, kWcTuneCurWm);
  W(kWcWm1, kWcTuneCurWm & ~kWcWmEnable);
  W(kWcBufCfg, kWcTuneCurBuf);
  W(kWcCtl, kWc64Argb);
#if KRAKEN_GB7_WM
  gWc.last_pos = static_cast<uint32_t>(kWmPy0) << 16 | static_cast<uint32_t>(kWmPx0);
#else
  gWc.last_pos = WcurStep(0);
#endif
  gWc.last_base = WcurImage(0);
  W(kWcPos, gWc.last_pos);
  W(kWcBase, gWc.last_base);
  gWc.on = true;
  if (!WcurVblanks(2)) return false;
#if defined(KRAKEN_GB7_URUN)
  OrdStore32(&gUrunArmed, 1);  // plane 1's and the cursor's values latched
#endif
  SayHex("gb7: cursor on: plane 1 buffer ", R(kWcPlaneBufCfg), "");
  SayHex(", live base ", R(kWcSurfLive));
  return true;
}

void WcurMove(uint32_t f, bool dragging);
bool gWcDrag;  // a window is being dragged (WinScript's step 1)

// Frame()'s hook, after its flip done and the frame count's increment.
// GB7_WM=1: the pointer's position, image 1 while a capture is held.
void WcurMovePos(uint32_t pos, bool dragging);
#if KRAKEN_GB7_WM
void WcurFrame() { WcurMovePos(WmCursorPos(), WmCaptured()); }
#else
void WcurFrame() { WcurMove(gN.frames, gWcDrag); }
#endif

// After frame f's flip done: the cursor to its next position. The live
// base is checked against the base written one move earlier (latched at
// the vblank since).
void WcurMove(uint32_t f, bool dragging) { WcurMovePos(WcurStep(f), dragging); }
void WcurMovePos(uint32_t pos, bool dragging) {
  if (!gWc.on) return;
  ++gWc.live_checks;
  if (R(kWcSurfLive) == gWc.last_base) ++gWc.live_ok;
  gWc.last_pos = pos;
  gWc.last_base = WcurImage(dragging ? 1 : 0);
  W(kWcPos, gWc.last_pos);
  W(kWcBase, gWc.last_base);
  ++gWc.moves;
}

// After the flip back to the firmware's surface: the cursor off, every
// register as read, compared; the images' entries cleared.
void WcurOff() {
#if defined(KRAKEN_GB7_URUN)
  OrdStore32(&gUrunArmed, 0);
#endif
  if (gWc.on) {
    W(kWcCtl, 0);
    W(kWcBase, gWc.cur_base);
    bool ok = WcurVblanks(2);
    uint32_t shrunk = WcurBufEnd(kWcTunePlaneBuf) - WcurBufStart(kWcTunePlaneBuf) + 1;
    bool wm_first = true;  // every enabled kept level fits the shrunk buffer
    for (uint32_t i = 0; i < 6; ++i) {
      uint32_t wm = gWc.plane_wm[i];
      if ((wm & kWcWmEnable) != 0 && (wm & 0x7FF) >= shrunk) wm_first = false;
    }
    auto plane_wms = [] {
      for (uint32_t i = 0; i < 6; ++i) W(kWcPlaneWm0 + 4 * i, gWc.plane_wm[i]);
      W(kWcPlaneWmTrans, gWc.plane_trans);
    };
    if (ok && wm_first) {
      plane_wms();
      ok = WcurArmPlane();
    }
    W(kWcBufCfg, gWc.cur_buf);
    W(kWcWm0, gWc.cur_wm0);
    W(kWcWm1, gWc.cur_wm1);
    W(kWcPos, gWc.cur_pos);
    W(kWcCtl, gWc.cur_ctl);
    W(kWcBase, gWc.cur_base);
    ok = WcurVblanks(2) && ok;
    if (!wm_first) plane_wms();
    W(kWcPlaneBufCfg, gWc.plane_buf);
    ok = WcurArmPlane() && ok;
    bool same = R(kWcPlaneBufCfg) == gWc.plane_buf && R(kWcPlaneWmTrans) == gWc.plane_trans &&
                R(kWcCtl) == gWc.cur_ctl && R(kWcBufCfg) == gWc.cur_buf && R(kWcWm0) == gWc.cur_wm0 &&
                R(kWcWm1) == gWc.cur_wm1 && R(kWcPos) == gWc.cur_pos;
    for (uint32_t i = 0; i < 6; ++i) same = same && R(kWcPlaneWm0 + 4 * i) == gWc.plane_wm[i];
    gWc.restored = ok && same;
    Say(gWc.restored ? "gb7: cursor off; plane 1 and cursor registers as read\n"
                     : "gb7: cursor off; a register NOT as read (or a vblank/flip timed out)\n");
  }
  if (gWc.index != 0) {
    for (uint64_t i = 0; i < kWcPages; ++i) SetPte(gWc.index + i, 0);
    FlushGgtt();
    uint64_t left = 0;
    for (uint64_t i = 0; i < kWcPages; ++i) left += PteAt(gWc.index + i) & 1;
    gWc.cleared = left == 0;
    SayHex("gb7: cursor images' GGTT entries cleared ", kWcPages - left, "");
    SayHex(" of ", kWcPages);
  }
}

void WcurSummary() {
  Say("gb7: cursor summary: ");
  Say(gWc.on ? "on" : "NOT on");
  SayHex(", moves (hex) ", gWc.moves, "");
  SayHex(", live base as written ", gWc.live_ok, "");
  SayHex(" of ", gWc.live_checks, "");
  Say(gWc.restored ? ", registers restored" : ", registers NOT restored");
#if defined(KRAKEN_GB7_URUN)
  Say(gWc.cleared ? ", entries cleared" : ", entries NOT cleared");
  SayHex(", cursor level 0 watermark written ", kWcTuneCurWm, "");
  SayHex(", underruns ", OrdLoad32(&gUnderruns), "");
  SayHex(", underruns outside ", OrdLoad32(&gUnderrunsOut));
#else
  Say(gWc.cleared ? ", entries cleared\n" : ", entries NOT cleared\n");
#endif
}
