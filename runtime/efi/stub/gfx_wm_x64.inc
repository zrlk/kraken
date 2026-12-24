/*
 * Kraken EFI stub, x86-64: the window manager over the window scene
 * (GB7_WM=1 with GB7_CURSOR=1 and BOARD_GFX_WIN=2 or 3, build.sh; test
 * code). Included inside gfx_win_x64.inc's namespace, before
 * gfx_wcur_x64.inc; without the knob it is not compiled.
 *
 * Every window of the scene is a desktop window ("dwin") in one order
 * list, back to front: the three striped windows, the console, the cube
 * window (WIN=3) and the stats window (GB7_STATS=1). A pointer drives them,
 * once a frame (one report a frame from the scripted feeder below):
 *   button 0 pressed on a title bar: the dwin is raised and focused, and a
 *       move capture starts (the offset of the pointer in the dwin is kept);
 *       pressed in a client: raised and focused; in the cube's client a
 *       drag capture starts; elsewhere on the frame: raised and focused.
 *   motion under the move capture: the dwin follows the pointer (its frame
 *       kept on the screen); under the drag capture: the cube turns by the
 *       pointer's motion (yaw by dx / 4, pitch by dy / 4), wherever the
 *       pointer is, until the button goes up.
 *   keys: to the focused dwin only; the console types them, any other dwin
 *       drops them (counted).
 * The cube window and the stats window are not movable (their probes and
 * the cube's host replay use their fixed origins). The focused dwin's
 * title has its own colour, every other title one inactive grey. Every
 * frame is composed in full by the copy engine, as without the knob. The
 * cursor plane (gfx_wcur_x64.inc) shows the pointer: its image 1 while a
 * capture is held.
 * The feeder's script: drag window 1 by its title; click window 0's
 * client; drag the console by its title; drag in the cube's client, on
 * past its edge (WIN=3); keys while window 2 has the focus (dropped), then
 * a click on the console and keys typed. After each phase: the probes
 * (the buffer against the scene computed from the live table) and a check
 * of the table against the script's own constants (positions, the top
 * dwin, the focus, the cube's angles, the keys).
 * GB7_TEST: 10 the title bar tested one bar low (a press on it moves
 * nothing: check 1 fails); 11 composition never raises (the probes
 * fail); 12 keys to the console whatever has the focus (check 5 fails);
 * 13 the drag capture ends when the pointer leaves the cube's client
 * (check 4 fails); 14 the move's clamp left out (the corner drag puts
 * window 2's frame outside the mode: composition skips it, check 6 fails).
 * The console has the focus from boot (its title in its colour, the others
 * grey), so keys reach it before any press; a press on a dwin's border
 * moves it as one on its title. The cube's surface K is cleared
 * after its copy only while a drag is held (another draw follows), so the
 * last cube drawn stays in the window.
 * GB7_WM_MBOX=1 (with BOARD_HID_MBOX=1, beside the xHCI unit): after the
 * script and its checks, WmLive on the console thread (gfx_guc_x64.inc)
 * feeds the window manager from the HID mailbox: each poll takes the
 * mailbox's motion and buttons (HidMboxMotion, the one motion reader: the
 * cursor plane here has no mailbox handler) into WmReport and its keys
 * (HidMboxKey, the one key reader) into WmKey; a frame only when anything
 * changed, else a 16 ms park on the thread's own deadline entry
 * (ConSleepMs). gWm, the console and the scene are touched only by the
 * console thread from then on (WinRun has returned before its spawn). It
 * ends 10 s after the last input once a pointer report came (idle), 300 s
 * after its start (bound; 1800 s with GB7_WM_MBOX_TEST=1), or on a frame
 * error. GB7_WM_MBOX_TEST=1 (the QEMU row, hidmbox_test.py w1):
 * the start line also gives two targets from the post-script table (window
 * 2's client; a point of window 1's title outside window 2's frame whose
 * (+120, +80) drag keeps window 1's frame and the pointer inside the mode),
 * every report and key is printed, and check 8 (deltas from the
 * post-script table) ends it. GB7_TEST=15 (with GB7_WM_MBOX_TEST=1): the
 * buttons are dropped before WmReport (no raise, no move: check 8 fails).
 */

#if KRAKEN_BOARD_GFX_WIN < 2
#error "GB7_WM=1 needs BOARD_GFX_WIN=2 or 3 (runtime/efi/build.sh)"
#endif

enum : uint32_t { kWmW0, kWmW1, kWmW2, kWmCon, kWmCube, kWmStats, kWmMax };
enum : uint32_t { kWmNone, kWmTitle, kWmClient, kWmFrame };  // hit parts
enum : uint32_t { kWmCapNone, kWmCapMove, kWmCapDrag };
constexpr uint32_t kWmGrey = 0x00808080u;
constexpr uint32_t kWmAny = 0xFFFFFFFFu;  // WmExpect: the cube's visible client (kAny's value; CubeProbe checks it)
constexpr int32_t kWmPx0 = 960, kWmPy0 = 540;  // the pointer's start

struct WmWin {
  uint32_t x, y, w, h, title;  // client origin and size; title colour
  bool present, movable;
};
struct WmState {
  WmWin win[kWmMax];
  uint32_t order[kWmMax], draw[kWmMax], n;  // back to front; draw: composition's (GB7_TEST=11: never raised)
  uint32_t focus;
  int32_t px, py;
  uint32_t buttons, cap, cap_win;
  int32_t offx, offy, sdx, sdy;  // the move capture's offset; the cube drag's sums
  uint32_t reports, presses, moves, drags, keys, dropped, checks, checks_ok, outside;
  bool cube_ready, cube_skipped;
};
WmState gWm;

uint32_t WmCursorPos() { return static_cast<uint32_t>(gWm.py) << 16 | static_cast<uint32_t>(gWm.px); }
bool WmCaptured() { return gWm.cap != kWmCapNone; }
#if KRAKEN_BOARD_GFX_WIN == 3
uint32_t WmYaw() { return static_cast<uint32_t>(static_cast<int32_t>(kYaw0) + gWm.sdx / 4) & 255; }
uint32_t WmPitch() { return static_cast<uint32_t>(static_cast<int32_t>(kTilt) + gWm.sdy / 4) & 255; }
#endif

void WmInit() {
  for (uint32_t i = 0; i < 3; ++i) gWm.win[i] = {kX0[i], kY0[i], kWin[i].cw, kWin[i].ch, kWin[i].title, true, true};
  gWm.win[kWmCon] = {kConX, kConY, kConW, kConH, kConTitle, true, true};
  gWm.win[kWmCube] = {kCubeWX, kCubeWY, kKW, kKW, kCubeTitle, kCube, false};
#if defined(KRAKEN_GB7_STATS)
  gWm.win[kWmStats] = {kStatsX, kStatsY, kStatsW, kStatsH, kStatsTitle, true, false};
#else
  gWm.win[kWmStats] = {0, 0, 0, 0, 0, false, false};
#endif
  // Today's composition order: the striped windows (0, 2, 1), then the cube, the console, the stats.
  constexpr uint32_t kStart[kWmMax] = {kWmW0, kWmW2, kWmW1, kWmCube, kWmCon, kWmStats};
  gWm.n = 0;
  for (uint32_t i : kStart)
    if (gWm.win[i].present) gWm.order[gWm.n] = gWm.draw[gWm.n] = i, ++gWm.n;
  gWm.focus = kWmCon;  // the console has the focus from boot (keys work from frame 0)
  gWm.px = kWmPx0, gWm.py = kWmPy0;
}

uint32_t WmTop() { return gWm.order[gWm.n - 1]; }

void WmRaise(uint32_t i) {
  auto up = [&](uint32_t* o) {
    uint32_t j = 0;
    while (j < gWm.n && o[j] != i) ++j;
    for (; j + 1 < gWm.n; ++j) o[j] = o[j + 1];
    o[gWm.n - 1] = i;
  };
  up(gWm.order);
  if (KRAKEN_GB7_TEST != 11) up(gWm.draw);  // GB7_TEST=11: mutant, the buffer never shows a raise
}

// The dwin and part at (x, y), front to back.
uint32_t WmHit(int32_t x, int32_t y, uint32_t* part) {
  for (uint32_t j = gWm.n; j-- > 0;) {
    uint32_t i = gWm.order[j];
    const WmWin& d = gWm.win[i];
    int32_t wx = static_cast<int32_t>(d.x), wy = static_cast<int32_t>(d.y), w = static_cast<int32_t>(d.w),
            h = static_cast<int32_t>(d.h), b = kBorder, t = kTitle;
    if (x < wx - b || x >= wx + w + b || y < wy - t - b || y >= wy + h + b) continue;
    int32_t ty = KRAKEN_GB7_TEST == 10 ? wy : wy - t;  // GB7_TEST=10: mutant, the title bar tested one bar low
    if (x >= wx && x < wx + w && y >= ty && y < ty + t) {
      *part = kWmTitle;
    } else if (x < wx || x >= wx + w || y < wy - t || y >= wy + h) {
      *part = kWmFrame;  // the 2 px border: a press on it moves the dwin, as on its title
    } else {
      *part = kWmClient;  // (GB7_TEST=10: the real title bar lands here, so a press on it does not move)
    }
    return i;
  }
  *part = kWmNone;
  return kWmMax;
}

int32_t WmClamp(int32_t v, int32_t lo, int32_t hi) { return v < lo ? lo : (v > hi ? hi : v); }

// One pointer report.
void WmReport(int32_t dx, int32_t dy, uint32_t buttons) {
  ++gWm.reports;
  gWm.px = WmClamp(gWm.px + dx, 0, static_cast<int32_t>(gN.w) - 1);
  gWm.py = WmClamp(gWm.py + dy, 0, static_cast<int32_t>(gN.h) - 1);
  bool held = (gWm.buttons & 1) != 0 && (buttons & 1) != 0;
  if (held && gWm.cap == kWmCapMove) {
    WmWin& d = gWm.win[gWm.cap_win];
    int32_t x = gWm.px - gWm.offx, y = gWm.py - gWm.offy;
    if (KRAKEN_GB7_TEST != 14) {  // GB7_TEST=14: mutant, the frame not kept on the screen
      x = WmClamp(x, kBorder, static_cast<int32_t>(gN.w) - static_cast<int32_t>(d.w) - static_cast<int32_t>(kBorder));
      y = WmClamp(y, kTitle + kBorder, static_cast<int32_t>(gN.h) - static_cast<int32_t>(d.h) - static_cast<int32_t>(kBorder));
    }
    d.x = static_cast<uint32_t>(x);
    d.y = static_cast<uint32_t>(y);
  }
  if (held && gWm.cap == kWmCapDrag) {
    const WmWin& d = gWm.win[gWm.cap_win];
    bool in = gWm.px >= static_cast<int32_t>(d.x) && gWm.px < static_cast<int32_t>(d.x + d.w) &&
              gWm.py >= static_cast<int32_t>(d.y) && gWm.py < static_cast<int32_t>(d.y + d.h);
    if (KRAKEN_GB7_TEST == 13 && !in) {  // mutant: the capture ends at the client's edge
      gWm.cap = kWmCapNone;
    } else {
      gWm.sdx += dx, gWm.sdy += dy;
    }
  }
  if ((buttons & 1) != 0 && (gWm.buttons & 1) == 0) {
    uint32_t part, i = WmHit(gWm.px, gWm.py, &part);
    if (i != kWmMax) {
      ++gWm.presses;
      WmRaise(i);
      gWm.focus = i;
      if ((part == kWmTitle || part == kWmFrame) && gWm.win[i].movable) {
        gWm.cap = kWmCapMove, gWm.cap_win = i, ++gWm.moves;
        gWm.offx = gWm.px - static_cast<int32_t>(gWm.win[i].x);
        gWm.offy = gWm.py - static_cast<int32_t>(gWm.win[i].y);
      } else if (part == kWmClient && i == kWmCube) {
        gWm.cap = kWmCapDrag, gWm.cap_win = i, ++gWm.drags;
      }
    }
  }
  if ((buttons & 1) == 0) gWm.cap = kWmCapNone;
  gWm.buttons = buttons;
}

void WmKey(uint32_t key) {
  if (gWm.focus == kWmCon || KRAKEN_GB7_TEST == 12) {  // GB7_TEST=12: mutant, the focus ignored
    ConKey(key);
    ++gWm.keys;
  } else {
    ++gWm.dropped;
  }
}

// The whole frame into buffer k: the desktop, then each dwin back to front.
// clear_k: the cube's surface cleared after its copy (a draw follows next frame).
// A dwin whose frame is not inside the mode is not drawn (the blits do not
// clip) and is counted; the move's clamp keeps every frame inside.
bool WmInside(const WmWin& d) {
  return d.x >= kBorder && d.y >= kTitle + kBorder && uint64_t{d.x} + d.w + kBorder <= gN.w &&
         uint64_t{d.y} + d.h + kBorder <= gN.h;
}
void WmCompose(Cmd& e, uint32_t k, bool clear_k) {
  uint64_t va = VaB(k);
  e.Colour(va, gN.pitch, 0, 0, gN.w, gN.h, kDesk);
  for (uint32_t j = 0; j < gWm.n; ++j) {
    uint32_t i = gWm.draw[j];
    const WmWin& d = gWm.win[i];
    if (!WmInside(d)) {
      ++gWm.outside;
      continue;
    }
    e.Colour(va, gN.pitch, d.x - kBorder, d.y - kTitle - kBorder, d.w + 2 * kBorder, d.h + kTitle + 2 * kBorder,
             kFrameRgb);
    e.Colour(va, gN.pitch, d.x, d.y - kTitle, d.w, kTitle, gWm.focus == i ? d.title : kWmGrey);
    if (i < 3) {
      e.Copy(va, gN.pitch, d.x, d.y, d.w, d.h, VaC(), kCPitch, 0, kCRow[i]);
    } else if (i == kWmCon) {
      e.Copy(va, gN.pitch, d.x, d.y, d.w, d.h, VaT(), kTPitch, 0, 0);
#if KRAKEN_BOARD_GFX_WIN == 3
    } else if (i == kWmCube) {
      e.Copy(va, gN.pitch, d.x, d.y, d.w, d.h, VaK(), kKPitch, 0, 0);
      if (clear_k) {
        e.Flush(kScratchWinOff, 0, false);
        e.Colour(VaK(), kKPitch, 0, 0, kKW, kKW, kCubeBg);
      }
#endif
#if defined(KRAKEN_GB7_STATS)
    } else if (i == kWmStats) {
      e.Copy(va, gN.pitch, d.x, d.y, d.w, d.h, VaG(), kGPitch, 0, 0);
#endif
    }
  }
  (void)clear_k;
}

// What the scene shows at (x, y), from the live table.
uint32_t WmExpect(uint32_t x, uint32_t y) {
  for (uint32_t j = gWm.n; j-- > 0;) {
    uint32_t i = gWm.order[j];
    const WmWin& d = gWm.win[i];
    if (!WmInside(d)) continue;
    if (x + kBorder < d.x || x >= d.x + d.w + kBorder || y + kTitle + kBorder < d.y || y >= d.y + d.h + kBorder) continue;
    if (x >= d.x && x < d.x + d.w && y >= d.y && y < d.y + d.h) {
      if (i < 3) return Stripe(i, y - d.y + gN.scroll[i]);
      if (i == kWmCon) return ConPixel(x - d.x, y - d.y);
#if KRAKEN_BOARD_GFX_WIN == 3
      if (i == kWmCube) return gCube.frames == 0 ? kCubeBg : kWmAny;
#endif
#if defined(KRAKEN_GB7_STATS)
      if (i == kWmStats) return StatsPixel(x - d.x, y - d.y);
#endif
      return kWmAny;
    }
    if (x >= d.x && x < d.x + d.w && y + kTitle >= d.y && y < d.y) return gWm.focus == i ? d.title : kWmGrey;
    return kFrameRgb;
  }
  return kDesk;
}

// At a hold: a 6 x 4 grid, each dwin's client centre, three points of each
// title and one of each frame, the console's used cells and the stats cells.
void WmProbe(const char* phase, uint32_t k) {
  uint32_t ok = 0, n = 0, bad_x = 0, bad_y = 0, bad_got = 0, bad_want = 0;
  auto one = [&](uint32_t x, uint32_t y) {
    if (x >= gN.w || y >= gN.h) return;
    uint32_t want = WmExpect(x, y);
    if (want == kWmAny) return;  // the cube's client: CubeProbe's
    uint32_t got = Pixel(k, x, y);
    ++n;
    if (got == want) {
      ++ok;
    } else if (bad_got == 0 && bad_want == 0) {
      bad_x = x, bad_y = y, bad_got = got, bad_want = want | 0x1000000u;
    }
  };
  for (uint32_t j = 0; j < 4; ++j)
    for (uint32_t i = 0; i < 6; ++i) one((2 * i + 1) * gN.w / 12, (2 * j + 1) * gN.h / 8);
  for (uint32_t j = 0; j < gWm.n; ++j) {
    const WmWin& d = gWm.win[gWm.order[j]];
    one(d.x + d.w / 2, d.y + d.h / 2);
    one(d.x + 4, d.y - kTitle / 2);
    one(d.x + d.w / 2, d.y - kTitle / 2);
    one(d.x + d.w - 5, d.y - kTitle / 2);
    one(d.x - 1, d.y + d.h / 2);
  }
  const WmWin& c = gWm.win[kWmCon];
  for (uint32_t r = 0; r < gCon.rows; ++r)
    for (uint32_t col = 0; col < kConCols; ++col)
      for (uint32_t gy = 5; gy <= 10; gy += 5) one(c.x + col * 8 + 3, c.y + r * 16 + gy);
#if defined(KRAKEN_GB7_STATS)
  StatsSay("");
  const WmWin& s = gWm.win[kWmStats];
  for (uint32_t r = 0; r < kStatsRows; ++r)
    for (uint32_t col = 0; col < kStatsCols; ++col)
      for (uint32_t gy = 5; gy <= 10; gy += 5) one(s.x + col * 8 + 3, s.y + r * 16 + gy);
#endif
  gN.probes += n;
  gN.probes_ok += ok;
  ++gN.holds;
  if (ok == n) ++gN.holds_ok;
  Say("gb7: ");
  Say(phase);
  Say(ok == n ? " probes PASS" : " probes FAIL");
  SayHex(" (hex) ", ok, "");
  SayHex(" of ", n, "");
  if (ok != n) {
    SayHex("; first at ", bad_x, "");
    SayHex(",", bad_y, "");
    SayHex(" got ", bad_got, "");
    SayHex(" want ", bad_want & 0xFFFFFFu, "");
  }
  Say("\n");
}

void WmSayTable(const char* what) {
  Say("gb7: wm ");
  Say(what);
  SayHex(": pointer ", static_cast<uint32_t>(gWm.px), "");
  SayHex(",", static_cast<uint32_t>(gWm.py), "");
  SayHex(" focus ", gWm.focus, "");
  Say(" order");
  for (uint32_t j = 0; j < gWm.n; ++j) SayHex(" ", gWm.order[j], "");
  for (uint32_t i = 0; i < kWmMax; ++i) {
    if (!gWm.win[i].present) continue;
    SayHex(" | ", i, "");
    SayHex(" at ", gWm.win[i].x, "");
    SayHex(",", gWm.win[i].y, "");
  }
  Say("\n");
}

void WmCheck(uint32_t id, bool ok, const char* what) {
  ++gWm.checks;
  if (ok) ++gWm.checks_ok;
  SayHex("gb7: wm check ", id, ok ? " PASS: " : " FAIL: ");
  Say(what);
  Say("\n");
}

// The feeder's script: each row moves the pointer to (x, y) in `steps`
// reports (steps x 6 in the full image) with `buttons` held; a row with
// steps 0 is a key (x: the usage) or, with key 0, the check of a phase.
struct WmAct {
  int32_t x, y;
  uint32_t buttons, steps, key, check;
  bool cube;  // WIN=3 only
};
constexpr uint32_t kWmScale = KRAKEN_GB7_SHORT ? 1 : 6;
constexpr WmAct kWmScript[] = {
    // phase 0: a key and enter before any press: the console, focused from boot, types them.
    {0x1d, 0, 0, 0, 1, 0, false}, {0x28, 0, 0, 0, 1, 0, false}, {0, 0, 0, 0, 0, 7, false},
    // phase 1: window 1 dragged by its title, (900, 290) to (1200, 540).
    {900, 290, 0, 4, 0, 0, false}, {900, 290, 1, 1, 0, 0, false}, {1200, 540, 1, 6, 0, 0, false},
    {1200, 540, 0, 1, 0, 0, false}, {0, 0, 0, 0, 0, 1, false},
    // phase 2: a click in window 0's client.
    {400, 400, 0, 4, 0, 0, false}, {400, 400, 1, 1, 0, 0, false}, {400, 400, 0, 1, 0, 0, false},
    {0, 0, 0, 0, 0, 2, false},
    // phase 3: the console dragged by its title, (300, 630) to (340, 510).
    {300, 630, 0, 4, 0, 0, false}, {300, 630, 1, 1, 0, 0, false}, {340, 510, 1, 4, 0, 0, false},
    {340, 510, 0, 1, 0, 0, false}, {0, 0, 0, 0, 0, 3, false},
    // phase 4 (WIN=3): a drag in the cube's client, on past its right edge, then down.
    {1650, 300, 0, 4, 0, 0, true}, {1650, 300, 1, 1, 0, 0, true}, {1900, 300, 1, 4, 0, 0, true},
    {1900, 900, 1, 4, 0, 0, true}, {1900, 900, 0, 1, 0, 0, true}, {0, 0, 0, 0, 0, 4, true},
    // phase 5: keys while window 2 has the focus, then a click on the console and keys.
    {1580, 850, 0, 4, 0, 0, false}, {1580, 850, 1, 1, 0, 0, false}, {1580, 850, 0, 1, 0, 0, false},
    {0x04, 0, 0, 0, 1, 0, false}, {0x05, 0, 0, 0, 1, 0, false},
    {300, 700, 0, 4, 0, 0, false}, {300, 700, 1, 1, 0, 0, false}, {300, 700, 0, 1, 0, 0, false},
    {0x12, 0, 0, 0, 1, 0, false}, {0x0e, 0, 0, 0, 1, 0, false}, {0x28, 0, 0, 0, 1, 0, false},
    {0, 0, 0, 0, 0, 5, false},
    // phase 6: window 2 dragged by its title past the bottom right corner.
    {1580, 508, 0, 4, 0, 0, false}, {1580, 508, 1, 1, 0, 0, false}, {2500, 1500, 1, 4, 0, 0, false},
    {2500, 1500, 0, 1, 0, 0, false}, {0, 0, 0, 0, 0, 6, false},
};

// The table against the script's own constants after phase p.
void WmPhaseCheck(uint32_t p) {
  const WmWin* w = gWm.win;
  switch (p) {
    case 1:
      WmCheck(1, w[kWmW1].x == 1000 && w[kWmW1].y == 550 && WmTop() == kWmW1 && gWm.focus == kWmW1,
              "window 1 at 1000,550 (dragged 300,250 by its title), on top, focused");
      break;
    case 2:
      WmCheck(2, WmTop() == kWmW0 && gWm.focus == kWmW0 && w[kWmW1].x == 1000 && w[kWmW1].y == 550,
              "window 0 on top and focused, window 1 where it was dropped");
      break;
    case 3:
      WmCheck(3, w[kWmCon].x == 140 && w[kWmCon].y == 520 && WmTop() == kWmCon && gWm.focus == kWmCon,
              "the console at 140,520 (dragged 40,-120 by its title), on top, focused");
      break;
#if KRAKEN_BOARD_GFX_WIN == 3
    case 4:
      WmCheck(4, gWm.cube_skipped || (WmYaw() == ((kYaw0 + 62) & 255) && WmPitch() == ((kTilt + 150) & 255) &&
                                       w[kWmCube].x == kCubeWX && w[kWmCube].y == kCubeWY && WmTop() == kWmCube &&
                                       gWm.focus == kWmCube),
              "the cube turned by the whole drag (dx 250, dy 600: yaw +62, pitch +150), its window not moved, on top, focused");
      break;
#endif
    case 7: {
      const char* want = "> z";
      bool line = gCon.rows == 4;
      for (uint32_t c = 0; line && c <= 3; ++c) line = gCon.text[2][c] == want[c];
      WmCheck(7, line && gWm.focus == kWmCon && gWm.dropped == 0 && gWm.presses == 0,
              "a key and enter before any press reach the console (focused from boot)");
      break;
    }
    case 6:
      WmCheck(6, w[kWmW2].x == gN.w - kWin[2].cw - kBorder && w[kWmW2].y == gN.h - kWin[2].ch - kBorder &&
                     WmTop() == kWmW2 && gWm.outside == 0,
              "window 2 dragged past the corner stops with its frame at the mode's bottom right edge; no dwin ever outside");
      break;
    case 5: {
      const char* want = "> ok";
      bool line = gCon.rows == 5;
      for (uint32_t c = 0; line && c <= 4; ++c) line = gCon.text[3][c] == want[c];
      WmCheck(5, gWm.dropped == 2 && line && gWm.focus == kWmCon,
              "two keys dropped while window 2 had the focus; \"ok\" and enter typed into the console after the click");
      break;
    }
  }
}

// The cube drawn at the drag's angles (WIN=3), when a drag is or was held this frame.
bool WmCubeDraw() {
#if KRAKEN_BOARD_GFX_WIN == 3
  if (!gWm.cube_ready) {
    gWm.cube_ready = true;
    if (!CubeSetup()) {
      gWm.cube_skipped = gCube.skipped = true;
      return true;
    }
  }
  if (gWm.cube_skipped) return true;
  if (gCube.frames >= 0x100) return true;  // a cube frame's breadcrumb value is its own
  CubeProject(WmYaw(), WmPitch());
  CubeSay(gCube.frames, WmYaw(), WmPitch());
  CubeVertices();
  if (!CubeRcs(gCube.frames)) return false;
  ++gCube.frames;
#endif
  return true;
}

// One frame: the input, the cube when dragged, the composition, the flip.
bool WmFrame(Cmd& e, bool drag_before) {
  bool drag_after = gWm.cap == kWmCapDrag;
  if ((drag_before || drag_after) && !WmCubeDraw()) return false;
  WmCompose(e, Back(gN.frames), drag_after && !gWm.cube_skipped);
  return Frame(e);
}

bool WmScript() {
  Cmd e;
  WmInit();
  ConSet(0, "kraken console (test image)");
  ConSet(1, "ping 10.0.2.2: static line (no network in this image)");
  gCon.rows = 2;
  ConPrompt();
  ConDirty(0, kConRows);
  ConSay();
  FillC(e);
#if KRAKEN_BOARD_GFX_WIN == 3
  e.Colour(VaK(), kKPitch, 0, 0, kKW, kKW, kCubeBg);  // K starts clear
#endif
  e.Flush(kScratchWinOff, 0, false);
  WmCompose(e, 0, false);
  if (!Frame(e)) return false;
  WmSayTable("start");
  WmProbe("wm step 0", 0);
  Hold("wm step 0 the scene, the console focused from boot", kHold0S);
  for (const WmAct& a : kWmScript) {
    if (a.cube && !kCube) continue;
    if (a.steps == 0 && a.check != 0) {
      WmSayTable("phase");
      if (kCon) ConSay();
      WmProbe("wm phase", Back(gN.frames - 1));
#if KRAKEN_BOARD_GFX_WIN == 3
      if (a.cube && !gWm.cube_skipped && gCube.frames != 0) {
        const WmWin& c = gWm.win[kWmCube];
        bool clear = WmExpect(c.x, c.y) == kWmAny && WmExpect(c.x + c.w - 1, c.y) == kWmAny &&
                     WmExpect(c.x, c.y + c.h - 1) == kWmAny && WmExpect(c.x + c.w - 1, c.y + c.h - 1) == kWmAny;
        if (clear) {
          CubeProbe("wm cube", Back(gN.frames - 1));  // its fixed origin is the dwin's (not movable)
        } else {
          Say("gb7: wm cube probe skipped: another dwin overlaps the cube's client\n");
        }
      }
#endif
      WmPhaseCheck(a.check);
      Hold("wm phase held", KRAKEN_GB7_SHORT ? 2 : 5);
      continue;
    }
    if (a.steps == 0) {  // a key, with no pointer report
      WmKey(static_cast<uint32_t>(a.x));
      if (!WmFrame(e, false)) return false;
      continue;
    }
    uint32_t steps = a.steps == 1 ? 1 : a.steps * kWmScale;
    int32_t x0 = gWm.px, y0 = gWm.py;
    for (uint32_t s = 1; s <= steps; ++s) {
      int32_t tx = x0 + (a.x - x0) * static_cast<int32_t>(s) / static_cast<int32_t>(steps);
      int32_t ty = y0 + (a.y - y0) * static_cast<int32_t>(s) / static_cast<int32_t>(steps);
      bool drag_before = gWm.cap == kWmCapDrag;
      WmReport(tx - gWm.px, ty - gWm.py, a.buttons);
      if (!WmFrame(e, drag_before)) return false;
    }
  }
#if !defined(KRAKEN_GB7_WM_MBOX)  // GB7_WM_MBOX=1: the cube stays on for WmLive, which holds nothing here
#if KRAKEN_BOARD_GFX_WIN == 3
  if (gCube.live) CubeOff();
#endif
  Hold("wm final scene", kHold4S);
#endif
  return true;
}

#if defined(KRAKEN_GB7_WM_MBOX)
void ConSleepMs(uint64_t ms);  // gfx_win_x64.inc, after this file: the console thread's park
// The idle end is armed by the first pointer report: the xHCI unit serves
// its keyboard first and its mouse after the keyboard's live time, so keys
// alone must not end the step before the mouse is live. The QEMU row's
// bound is longer: under TCG the mouse goes live minutes after the keyboard.
#if defined(KRAKEN_GB7_WM_MBOX_TEST)
constexpr uint64_t kWmIdleS = 10, kWmBoundS = 1800;
#else
constexpr uint64_t kWmIdleS = 10, kWmBoundS = 300;
#endif
constexpr int32_t kWmDragX = 120, kWmDragY = 80;  // check 8's drag of window 1 (the w1 row's feed)

void WmSayAt(const char* what, int32_t x, int32_t y) {
  SayHex(what, static_cast<uint32_t>(x), "");
  SayHex(",", static_cast<uint32_t>(y), "");
}

#if defined(KRAKEN_GB7_WM_MBOX_TEST)
// The w1 row's two targets, from the post-script table. why: none found.
struct WmTargets {
  int32_t x2, y2, x1, y1;
  const char* why;
};
WmTargets WmPickTargets() {
  WmTargets t = {0, 0, 0, 0, nullptr};
  uint32_t part;
  if (WmTop() != kWmW2) {
    t.why = "window 2 is not on top after the script";
    return t;
  }
  const WmWin& w2 = gWm.win[kWmW2];
  t.x2 = static_cast<int32_t>(w2.x + w2.w / 2), t.y2 = static_cast<int32_t>(w2.y + w2.h / 2);
  if (WmHit(t.x2, t.y2, &part) != kWmW2 || part != kWmClient) {
    t.why = "window 2's client centre is not its client";
    return t;
  }
  // The drag must not meet the move's clamp: window 1's frame stays
  // inside the mode after (+120, +80), as WmReport's clamp bounds it.
  const WmWin& w1 = gWm.win[kWmW1];
  int32_t mw = static_cast<int32_t>(gN.w), mh = static_cast<int32_t>(gN.h);
  int32_t x1 = static_cast<int32_t>(w1.x), y1 = static_cast<int32_t>(w1.y), b = kBorder;
  if (x1 + kWmDragX + static_cast<int32_t>(w1.w) + b > mw || y1 + kWmDragY + static_cast<int32_t>(w1.h) + b > mh) {
    t.why = "window 1's frame would reach the mode's edge (the clamp would act)";
    return t;
  }
  // A point of window 1's title, the topmost dwin there, outside window 2's
  // frame (window 2 is on top), with the pointer inside the mode after the drag.
  int32_t x2l = static_cast<int32_t>(w2.x) - b, x2r = static_cast<int32_t>(w2.x + w2.w) + b;
  int32_t y2t = static_cast<int32_t>(w2.y) - static_cast<int32_t>(kTitle) - b, y2b = static_cast<int32_t>(w2.y + w2.h) + b;
  int32_t y = y1 - static_cast<int32_t>(kTitle) / 2;
  for (int32_t x = x1 + 4; x + 4 < x1 + static_cast<int32_t>(w1.w); x += 8) {
    bool out2 = x < x2l || x >= x2r || y < y2t || y >= y2b;
    if (out2 && x + kWmDragX < mw && y + kWmDragY < mh && WmHit(x, y, &part) == kWmW1 && part == kWmTitle) {
      t.x1 = x, t.y1 = y;
      return t;
    }
  }
  t.why = "no point of window 1's title is uncovered";
  return t;
}
#endif

// The console thread's step (GB7_WM_MBOX=1), after WmScript: the window
// manager fed by the HID mailbox until idle (10 s after the last input,
// once a pointer report came), bound (300 s; 1800 s in the QEMU row's
// image) or a frame error.
bool WmLive() {
  Cmd e;
  int32_t dx, dy;
  uint32_t b;
  (void)HidMboxMotion(&dx, &dy, &b);  // the baseline: motion summed before the start is not the person's
  const WmState s0 = gWm;             // the post-script table
  WmSayAt("gb7: wm live: start, pointer ", gWm.px, gWm.py);
#if defined(KRAKEN_GB7_WM_MBOX_TEST)
  WmTargets t = WmPickTargets();
  if (t.why == nullptr) {
    WmSayAt(", targets 2 at ", t.x2, t.y2);
    WmSayAt(" 1 at ", t.x1, t.y1);
  } else {
    Say(", no target: ");
    Say(t.why);
  }
#endif
  Say("\n");
  uint64_t t0 = rdtsc(), last = 0;
  uint64_t idle = gTicksPerSecond * kWmIdleS, bound = gTicksPerSecond * kWmBoundS;
  uint32_t frames = 0, polls = 0;
  const char* end = "bound";
#if defined(KRAKEN_GB7_WM_MBOX_TEST)
  if (t.why != nullptr) end = "no target";
  for (; t.why == nullptr;) {
#else
  for (;;) {
#endif
    uint64_t now = rdtsc();
    if (last != 0 && now - last >= idle) {
      end = "idle";
      break;
    }
    if (now - t0 >= bound) break;
    ++polls;
    bool drag_before = gWm.cap == kWmCapDrag, changed = false;
    if (HidMboxMotion(&dx, &dy, &b) != 0) {
      WmReport(dx, dy, KRAKEN_GB7_TEST == 15 ? 0 : b);  // GB7_TEST=15: mutant, the buttons dropped
      changed = true;
#if defined(KRAKEN_GB7_WM_MBOX_TEST)
      uint32_t part, i = WmHit(gWm.px, gWm.py, &part);
      WmSayAt("gb7: wm live: at ", gWm.px, gWm.py);
      SayHex(" buttons ", b, "");
      SayHex(" win ", i, "");
      SayHex(" part ", part);
#endif
    }
    HidMboxKeyFrame();
    uint32_t k = 0;
    while (HidMboxKey(&k) != 0) {
      uint32_t d0 = gWm.dropped;
      WmKey(k);
      changed = true;
#if defined(KRAKEN_GB7_WM_MBOX_TEST)
      SayHex("gb7: wm live: key ", k, gWm.dropped != d0 ? " dropped\n" : " typed\n");
#else
      (void)d0;
#endif
    }
    if (!changed) {
      ConSleepMs(16);
      continue;
    }
    if (!WmFrame(e, drag_before)) {
      end = "error";
      break;
    }
    ++frames;
    if (gWm.reports != s0.reports) last = rdtsc();  // idle counts from the frame's end, once a pointer report came
  }
#if KRAKEN_BOARD_GFX_WIN == 3
  if (gCube.live) CubeOff();
#endif
  SayHex("gb7: wm live: reports ", gWm.reports - s0.reports, "");
  SayHex(", presses ", gWm.presses - s0.presses, "");
  SayHex(", move captures ", gWm.moves - s0.moves, "");
  SayHex(", drag captures ", gWm.drags - s0.drags, "");
  SayHex(", keys typed ", gWm.keys - s0.keys, "");
  SayHex(", keys dropped ", gWm.dropped - s0.dropped, "");
  SayHex(", kdrop ", HidMboxKeyDrops(), "");
  SayHex(", frames ", frames, "");
  SayHex(", polls ", polls, ", ended ");
  Say(end);
  Say("\n");
  WmSayTable("live end");
#if defined(KRAKEN_GB7_WM_MBOX_TEST)
  if (t.why != nullptr) {
    WmCheck(8, false, "no target for the live feed (see the start line)");
  } else {
    const WmWin &a = s0.win[kWmW1], &z = gWm.win[kWmW1], &a2 = s0.win[kWmW2], &z2 = gWm.win[kWmW2];
    WmCheck(8,
            static_cast<int32_t>(z.x - a.x) == kWmDragX && static_cast<int32_t>(z.y - a.y) == kWmDragY && WmTop() == kWmW1 &&
                gWm.focus == kWmW1 && z2.x == a2.x && z2.y == a2.y && gWm.dropped == s0.dropped + 2 &&
                HidMboxKeyDrops() == 0 && end[0] == 'i',
            "live: window 1 moved by (+120, +80) by its title, on top and focused; window 2 not moved by the click in its "
            "client; two keys dropped while window 2 had the focus; kdrop 0; ended idle");
  }
#endif
  return end[0] != 'e';
}
#endif

void WmSummary() {
  Say("gb7: wm summary: ");
  SayHex("checks passing (hex) ", gWm.checks_ok, "");
  SayHex(" of ", gWm.checks, "");
  SayHex(", reports ", gWm.reports, "");
  SayHex(", presses ", gWm.presses, "");
  SayHex(", move captures ", gWm.moves, "");
  SayHex(", drag captures ", gWm.drags, "");
  SayHex(", keys typed ", gWm.keys, "");
  SayHex(", keys dropped ", gWm.dropped, "");
  SayHex(", dwins not drawn (outside the mode) ", gWm.outside);
}
