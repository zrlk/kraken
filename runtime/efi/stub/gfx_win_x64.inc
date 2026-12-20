/*
 * Kraken EFI stub, x86-64: the window test (BOARD_GFX_WIN=1 with
 * BOARD_GFX_GUC=1, build.sh; test code). Included inside gfx_guc_x64.inc's
 * namespace after GB-5's copy engine run, whose GuC, context transport and
 * helpers it reuses; without the knob it is not compiled and the GuC image
 * is unchanged.
 *
 * Three overlapping windows (frame, title bar, striped client) on a desktop,
 * composed in full each frame by the copy engine into the buffer not shown,
 * then flipped to at the next vblank:
 *   step 0  the clients' contents drawn once into surface C, and the first frame;
 *       held for the photo.
 *   step 1  window 1 dragged across windows 0 and 2 (it is on top), one step a
 *       frame.
 *   step 2  window 2 raised to the top; held.
 *   step 3  window 0's client scrolled in place inside C (a copy whose source
 *       and destination overlap on the same surface), one step a frame.
 *   step 4  held, then the plane back on the firmware's surface.
 * D (the second buffer) and C are pages of their own, outside the GuC
 * window: free stolen memory on the board, 2 MiB frames with test mappings
 * in QEMU (the early allocator's block is too small for them there); D
 * gets a run of free GGTT entries (the plane scans it, the CPU reads its
 * probes through it), C only PPGTT entries. D's entries are cleared at the
 * end, as the window's are.
 * One context (its own ring, PPGTT over B, D and C) submitted through the
 * GuC: the first frame by the enable, each later one by SCHED_CONTEXT after
 * its commands and the context's ring tail are written. A frame is drawn
 * only into the buffer the plane has flipped away from (its flip done seen),
 * and flipped to only after its breadcrumb. At each hold, probe pixels of
 * the shown buffer are read back and compared with the scene the CPU
 * computes from the same tables.
 *
 * BOARD_GFX_WIN=2 adds a console window on top of the three: the CPU
 * renders its text lines from the font (DisplayGlyph8x16) into surface T,
 * pages of the GuC window (written as the window's other WC pages are), and
 * the copy engine copies T into each frame. Lines: a title, a static ping
 * line (no network in this image), then prompt lines "> " into which a
 * scripted feeder types HID key usages (usage | modifiers << 8, the form the
 * pointer mailbox delivers) one a frame in the typing step, after step 3:
 * letters, digits, space, shift, backspace and enter, scrolling when full.
 * Each changed line is rendered again; at each hold the console's text is
 * printed and its pixels are among the probes.
 *
 * GB7_TEST (build.sh): 1 the windows composed in the wrong order (the
 * probes must fail); 2 the scroll by a fast copy, whose source and
 * destination overlap (the model must refuse it); 3 every frame after the
 * first drawn into the buffer on the screen (the model's --scanout-write
 * must flag it); 4 one SCHED_CONTEXT sent
 * after the context is disabled (the model must flag it); 5 (console) the
 * shift key ignored (the printed line differs from the script's); 6
 * (console) each changed line rendered one row low (the probes must fail).
 */


#if !defined(KRAKEN_GB7_TEST) || !defined(KRAKEN_GB7_SHORT)
#error "build with runtime/efi/build.sh BOARD_GFX_WIN=1"
#endif

constexpr uint32_t kCtxWin = 7;
constexpr uint32_t kASched = 0x1000;  // SCHED_CONTEXT (uc/abi/guc_actions_abi.h)
// Window pages, from gN.base: the context image, the ring, the PPGTT.
constexpr uint64_t kNLrc = 0, kNRing = 2, kNRingPages = 4, kNPpgtt = 6;
constexpr uint32_t kMaxFrames = 8;  // QEMU: D and C in 2 MiB frames
constexpr uint64_t kVaW = 0x20000000;  // B, D and C in the window context's PPGTT
constexpr uint32_t kCrumbWinOff = 0x110, kScratchWinOff = 0x118, kCrumbWin = 0x00D4A700u;
constexpr uint64_t kWinCrumbMs = 1000;

struct WinDef {
  uint32_t cw, ch, title, a, b;  // client size; title colour; client stripe colours
};
constexpr WinDef kWin[3] = {{600, 400, 0x00C04040u, 0x00FFE0E0u, 0x00E08080u},
                            {560, 360, 0x0040A040u, 0x00E0FFE0u, 0x0080E080u},
                            {600, 380, 0x004040C0u, 0x00E0E0FFu, 0x008080E0u}};
constexpr uint32_t kBorder = 2, kTitle = 20, kStripe = 8;
constexpr uint32_t kDesk = 0x00306080u, kFrameRgb = 0x00202020u;
// C: the three clients stacked, one pitch.
constexpr uint32_t kCPitch = 600 * 4, kCRow[3] = {0, 400, 760}, kCRows = 1140;
constexpr uint64_t kCPages = (uint64_t{kCPitch} * kCRows + 4095) / 4096;
// The script: start positions (client origin); window 1's step per frame
// in step 1; window 0's scroll in rows per frame in step 3; frames per phase.
constexpr uint32_t kX0[3] = {160, 700, 1000}, kY0[3] = {200, 300, 520};
// GB7_SHORT=1 (QEMU rows): the same paths in fewer, larger steps (a frame
// costs seconds under TCG).
constexpr uint32_t kDragN = KRAKEN_GB7_SHORT ? 12 : 240, kDragDx = KRAKEN_GB7_SHORT ? 40 : 2,
                   kDragDy = KRAKEN_GB7_SHORT ? 20 : 1;
constexpr uint32_t kScrollN = KRAKEN_GB7_SHORT ? 6 : 60, kScrollStep = 4;
constexpr uint64_t kHold0S = 10, kHold2S = 5, kHold4S = 10;
constexpr uint32_t kMinW = 1920, kMinH = 1080;
constexpr uint32_t kRingDw = kNRingPages * 1024, kFrameMaxDw = 1536;

// The console (BOARD_GFX_WIN=2): 72 x 24 cells of 8 x 16 pixels in T.
constexpr bool kCon = KRAKEN_BOARD_GFX_WIN == 2;
constexpr uint32_t kConCols = 72, kConRows = 24, kConW = kConCols * 8, kConH = kConRows * 16;
constexpr uint32_t kTPitch = kConW * 4;
constexpr uint64_t kTPages = kCon ? (uint64_t{kTPitch} * kConH + 4095) / 4096 : 0;
constexpr uint32_t kConX = 100, kConY = 640, kConTitle = 0x00A0A040u;
constexpr uint32_t kConFg = 0x00E0E0E0u, kConBg = 0x00101010u;
// The scripted keys: usage | modifiers << 8 (0x02 left shift).
constexpr uint32_t kShift = 0x02u << 8;
constexpr uint32_t kKeys[] = {
    0x0b, 0x08, 0x0f, 0x0f, 0x12, 0x2c,                     // "hello "
    0x0e | kShift, 0x15, 0x04, 0x0e, 0x08, 0x11, 0x28,       // "Kraken", enter
    0x13, 0x0c, 0x11, 0x09, 0x2a, 0x0a, 0x28,                 // "pinf", backspace, "g", enter
    0x1e, 0x1f, 0x20, 0x2c, 0x04 | kShift, 0x05 | kShift, 0x28,  // "123 AB", enter
    0x28, 0x28, 0x28, 0x28, 0x28, 0x28, 0x28, 0x28, 0x28, 0x28,  // ten enters
    0x28, 0x28, 0x28, 0x28, 0x28, 0x28, 0x28, 0x28, 0x28, 0x28,  // ten more: the console scrolls
    0x08, 0x11, 0x07,                                          // "end"
};
constexpr uint32_t kNKeys = sizeof kKeys / sizeof kKeys[0];
// The rows a scroll step adds start on a step boundary, so they lie in one stripe.
static_assert(kStripe % kScrollStep == 0 && kWin[0].ch % kScrollStep == 0, "scroll rows stay in one stripe");

// Where an object's pages are: one run of stolen memory (board), or 2 MiB
// frames (QEMU), page i at frame[i / 512] + (i % 512) * 4096.
struct Pages {
  uint64_t run;                  // stolen: the run's first byte; 0 with frames
  uint64_t frame[kMaxFrames];
  uint64_t n;
  uint64_t At(uint64_t i) const { return run != 0 ? run + (i << 12) : frame[i >> 9] + ((i & 511) << 12); }
};

struct WinRunState {
  uint64_t base, dg;  // first window page; D's first GGTT entry
  Pages d, c;
  uint32_t w, h, pitch;
  uint32_t x[3], y[3], scroll[3], z[3];  // z: back to front
  uint32_t tail, frames, missed, max_vb, probes_ok, probes, holds_ok, holds;
  uint64_t max_us;
  bool ctx_on, all_crumbs, all_flips, cat, off, skipped;
  uint32_t *lrc, *ring, *ppgtt, *cmd;  // WB staging
};
WinRunState gN;

uint64_t WinPpgttPages(uint64_t b_pages) { return 3 + (2 * b_pages + kCPages + kTPages + 511) / 512; }
uint64_t WinPages(uint64_t b_pages) { return kNPpgtt + WinPpgttPages(b_pages) + kTPages; }
uint64_t TOff() { return kNPpgtt + WinPpgttPages(gFlip.b_pages); }  // T's first page from gN.base
// Carve: the window test's pages appended to the WC part of the window.
void WinGrow(uint64_t b_pages) {
  gN.base = gW.l.total;
  gW.l.wc_pages += WinPages(b_pages);
  gW.l.total += WinPages(b_pages);
}
uint32_t NGgtt(uint64_t off) { return Ggtt(gN.base + off); }
uint64_t NPhys(uint64_t off) { return Phys(gN.base + off); }
uint64_t VaB(uint32_t k) { return kVaW + (k == 0 ? 0 : gFlip.b_pages << 12); }
uint64_t VaC() { return kVaW + (2 * gFlip.b_pages << 12); }
uint64_t VaT() { return kVaW + ((2 * gFlip.b_pages + kCPages) << 12); }
uint32_t Surf(uint32_t k) { return k == 0 ? BSurf() : static_cast<uint32_t>(gN.dg << 12); }

// n pages for an object: a free stolen run (board; marked used, inside the
// reserved region) or frames with test mappings (QEMU). False: say why.
bool TakePages(const char* what, uint64_t n, Pages* p) {
  p->n = n;
  p->run = 0;
  if (!gW.ram) {
    uint64_t first = FreeDsmRun(n);
    if (first == gFlip.dsm_pages) {
      Say("gb7: no free stolen memory for ");
      Say(what);
      Say(": the run stops\n");
      return false;
    }
    for (uint64_t i = 0; i < n; ++i) MarkUsed(first + i);
    p->run = gFlip.dsm + (first << 12);
    if (KRAKEN_GB_FORCE_DSM) {
      for (uint64_t i = 0; i < n; ++i) DmarTestMapPage(kGpu, p->At(i));
      return true;
    }
    return Contained(what, p->run, p->run + (n << 12));
  }
  uint64_t frames = (n + 511) / 512;
  if (frames > kMaxFrames) return false;
  for (uint64_t k = 0; k < frames; ++k) {
    p->frame[k] = FrameAlloc();
    if (p->frame[k] == 0) {
      Say("gb7: no free frame for ");
      Say(what);
      Say(": the run stops\n");
      return false;
    }
  }
  for (uint64_t i = 0; i < n; ++i) DmarTestMapPage(kGpu, p->At(i));
  return true;
}

void WinPpgtt() {
  uint64_t pml4 = NPhys(kNPpgtt), pdpt = pml4 + 4096, pd = pml4 + 8192;
  uint64_t* t = reinterpret_cast<uint64_t*>(gN.ppgtt);
  uint64_t n = 2 * gFlip.b_pages + kCPages + kTPages, pts = (n + 511) / 512;
  t[0] = pdpt | 3;
  t[512 + (kVaW >> 30)] = pd | 3;
  for (uint64_t k = 0; k < pts; ++k) t[1024 + ((kVaW >> 21) & 511) + k] = (pd + 4096 * (1 + k)) | 3;
  for (uint64_t i = 0; i < n; ++i) {
    uint64_t pa = i < gFlip.b_pages ? gFlip.b_dsm + (i << 12)
                : i < 2 * gFlip.b_pages ? gN.d.At(i - gFlip.b_pages)
                : i < 2 * gFlip.b_pages + kCPages ? gN.c.At(i - 2 * gFlip.b_pages)
                : NPhys(TOff() + i - 2 * gFlip.b_pages - kCPages);
    t[1536 + i] = pa | 3;
  }
  Put(gN.base + kNPpgtt, gN.ppgtt, 0, 3 + pts);
}

// The context image (as BuildLrc), with this test's ring and PPGTT.
void WinLrc(uint32_t tail) {
  static const uint16_t kNames[][2] = {
      {2, 0x244},     {4, 0x034},     {6, 0x030},     {8, 0x038},     {0xA, 0x03C},   {0xC, 0x168},
      {0xE, 0x140},   {0x10, 0x110},  {0x12, 0x1C0},  {0x14, 0x1C4},  {0x16, 0x1C8},  {0x18, 0x180},
      {0x1A, 0x2B4},  {0x22, 0x3A8},  {0x24, 0x28C},  {0x26, 0x288},  {0x28, 0x284},  {0x2A, 0x280},
      {0x2C, 0x27C},  {0x2E, 0x278},  {0x30, 0x274},  {0x32, 0x270},  {0x60, 0x09C},
  };
  uint32_t* s = gN.lrc + 1024;
  s[0x01] = 0x11081019u;
  s[0x21] = 0x11081011u;
  for (const auto& n : kNames) s[n[0]] = 0x22000u + n[1];
  s[0x34] = (0x0Au << 23) | 1u;  // MI_BATCH_BUFFER_END
  s[0x03] = 0x00090009u;         // inhibit sync switch and the engine restore
  s[0x07] = tail;
  s[0x09] = NGgtt(kNRing);
  s[0x0B] = static_cast<uint32_t>((kNRingPages - 1) << 12) | 1u;
  uint64_t pml4 = NPhys(kNPpgtt);
  s[0x31] = static_cast<uint32_t>(pml4 >> 32);
  s[0x33] = static_cast<uint32_t>(pml4);
  Put(gN.base + kNLrc, gN.lrc, 0, 2);
}

// Commands of one frame, into gN.cmd.
struct Cmd {
  uint32_t n = 0;
  void operator()(uint32_t v) { if (n < kFrameMaxDw) gN.cmd[n++] = v; }
  void Colour(uint64_t va, uint32_t pitch, uint32_t x, uint32_t y, uint32_t w, uint32_t h, uint32_t c) {
    (*this)((2u << 29) | (0x50u << 22) | (3u << 20) | 5);  // XY_COLOR_BLT, 32 bpp
    (*this)((3u << 24) | (0xF0u << 16) | pitch);
    (*this)(y << 16 | x);
    (*this)((y + h) << 16 | (x + w));
    (*this)(static_cast<uint32_t>(va));
    (*this)(static_cast<uint32_t>(va >> 32));
    (*this)(c);
  }
  // XY_SRC_COPY_BLT (T2i:58005-58116): the engine picks the direction when
  // source and destination overlap on the same base and pitch.
  void Copy(uint64_t dva, uint32_t dp, uint32_t dx, uint32_t dy, uint32_t w, uint32_t h, uint64_t sva, uint32_t sp,
            uint32_t sx, uint32_t sy) {
    (*this)((2u << 29) | (0x53u << 22) | (3u << 20) | 8);
    (*this)((3u << 24) | (0xCCu << 16) | dp);
    (*this)(dy << 16 | dx);
    (*this)((dy + h) << 16 | (dx + w));
    (*this)(static_cast<uint32_t>(dva));
    (*this)(static_cast<uint32_t>(dva >> 32));
    (*this)(sy << 16 | sx);
    (*this)(sp);
    (*this)(static_cast<uint32_t>(sva));
    (*this)(static_cast<uint32_t>(sva >> 32));
  }
  // XY_FAST_COPY_BLT (T2i:55961-56092), linear 32 bpp: GB7_TEST=2 only.
  void FastCopy(uint64_t dva, uint32_t dp, uint32_t dx, uint32_t dy, uint32_t w, uint32_t h, uint64_t sva,
                uint32_t sp, uint32_t sx, uint32_t sy) {
    (*this)((2u << 29) | (0x42u << 22) | 8);
    (*this)((3u << 24) | dp);
    (*this)(dy << 16 | dx);
    (*this)((dy + h) << 16 | (dx + w));
    (*this)(static_cast<uint32_t>(dva));
    (*this)(static_cast<uint32_t>(dva >> 32));
    (*this)(sy << 16 | sx);
    (*this)(sp);
    (*this)(static_cast<uint32_t>(sva));
    (*this)(static_cast<uint32_t>(sva >> 32));
  }
  void Flush(uint32_t off, uint32_t value, bool notify) {
    (*this)((0x26u << 23) | (1u << 21) | (1u << 14) | (notify ? 1u << 8 : 0) | 2);  // MI_FLUSH_DW, store index
    (*this)(off | 4);
    (*this)(0);
    (*this)(value);
  }
};

uint32_t Stripe(uint32_t i, uint32_t row) { return (row / kStripe) % 2 == 0 ? kWin[i].a : kWin[i].b; }

// The console's text (the CPU's copy; what T shows once rendered).
struct Console {
  char text[kConRows][kConCols + 1];
  uint32_t rows;        // lines in use; the last is the prompt
  uint32_t dirty_lo, dirty_hi;  // lines to render again [lo, hi)
  uint32_t keys;        // keys taken from the feeder
  uint32_t* line;       // WB staging: one text line of pixels
};
Console gCon;

uint32_t ConLen(uint32_t r) {
  uint32_t n = 0;
  while (n < kConCols && gCon.text[r][n] != 0) ++n;
  return n;
}
void ConDirty(uint32_t lo, uint32_t hi) {
  if (gCon.dirty_lo >= gCon.dirty_hi) {
    gCon.dirty_lo = lo, gCon.dirty_hi = hi;
  } else {
    if (lo < gCon.dirty_lo) gCon.dirty_lo = lo;
    if (hi > gCon.dirty_hi) gCon.dirty_hi = hi;
  }
}
void ConSet(uint32_t r, const char* t) {
  uint32_t n = 0;
  for (; t[n] != 0 && n < kConCols; ++n) gCon.text[r][n] = t[n];
  for (uint32_t k = n; k <= kConCols; ++k) gCon.text[r][k] = 0;
  ConDirty(r, r + 1);
}
// A new prompt line, scrolling the lines below the two fixed ones when full.
void ConPrompt() {
  if (gCon.rows == kConRows) {
    for (uint32_t r = 2; r + 1 < kConRows; ++r) {
      for (uint32_t k = 0; k <= kConCols; ++k) gCon.text[r][k] = gCon.text[r + 1][k];
    }
    gCon.rows = kConRows - 1;
    ConDirty(2, kConRows);
  }
  ConSet(gCon.rows++, "> ");
}
// One key: usage | modifiers << 8 (USB HID usage page 7).
void ConKey(uint32_t key) {
  uint32_t u = key & 0xFF, r = gCon.rows - 1, n = ConLen(r);
  bool shift = KRAKEN_GB7_TEST != 5 && (key & (0x22u << 8)) != 0;
  char c = 0;
  if (u >= 0x04 && u <= 0x1D) {
    c = static_cast<char>((shift ? 'A' : 'a') + (u - 0x04));
  } else if (u >= 0x1E && u <= 0x26) {
    c = static_cast<char>('1' + (u - 0x1E));
  } else if (u == 0x27) {
    c = '0';
  } else if (u == 0x2C) {
    c = ' ';
  } else if (u == 0x2A) {  // backspace: not into the prompt
    if (n > 2) {
      gCon.text[r][n - 1] = 0;
      ConDirty(r, r + 1);
    }
    return;
  } else if (u == 0x28) {  // enter
    ConPrompt();
    return;
  }
  if (c != 0 && n < kConCols) {
    gCon.text[r][n] = c;
    ConDirty(r, r + 1);
  }
}
// The pixel of the console's client at (x, y): the glyph bit of its cell.
uint32_t ConPixel(uint32_t x, uint32_t y) {
  uint32_t r = y / 16, col = x / 8;
  char ch = r < kConRows ? gCon.text[r][col] : 0;
  if (ch == 0) return kConBg;
#if KRAKEN_BOARD_GFX_WIN == 2
  const unsigned char* g = DisplayGlyph8x16(static_cast<uint8_t>(ch));
  if (g == nullptr) return kConBg;
  return (g[y % 16] >> (7 - x % 8)) & 1 ? kConFg : kConBg;
#else
  return kConBg;
#endif
}
// The dirty lines into T: each rendered in staging, then copied (WC + SFENCE
// on the board's aperture, as the window's other WC pages are written).
void ConRender() {
  for (uint32_t r = gCon.dirty_lo; r < gCon.dirty_hi; ++r) {
    uint32_t at = KRAKEN_GB7_TEST == 6 && r + 1 < kConRows ? r + 1 : r;  // mutant: one row low
    for (uint32_t y = 0; y < 16; ++y)
      for (uint32_t x = 0; x < kConW; ++x) gCon.line[y * kConW + x] = ConPixel(x, r * 16 + y);
    GfxWcCopySfence(Dst(gN.base + TOff()) + uint64_t{at} * 16 * kTPitch, reinterpret_cast<uint64_t>(gCon.line),
                    uint64_t{kTPitch} * 16 / 8);
  }
  gCon.dirty_lo = gCon.dirty_hi = 0;
}
void ConSay() {
  for (uint32_t r = 0; r < gCon.rows; ++r) {
    SayHex("gb7: console row ", r, " '");
    Say(gCon.text[r]);
    Say("'\n");
  }
}

// The clients' stripes in C (frame 0 only).
void FillC(Cmd& e) {
  for (uint32_t i = 0; i < 3; ++i) {
    for (uint32_t r = 0; r < kWin[i].ch; r += kStripe) {
      uint32_t h = kWin[i].ch - r < kStripe ? kWin[i].ch - r : kStripe;  // the last stripe ends with the client
      e.Colour(VaC(), kCPitch, 0, kCRow[i] + r, kWin[i].cw, h, Stripe(i, r));
    }
  }
}

// One scroll step of window 0's client in C: rows [step, ch) up to [0,
// ch - step), then the new bottom rows in the stripe they continue.
void ScrollC(Cmd& e) {
  const WinDef& d = kWin[0];
  uint32_t top = kCRow[0], s = gN.scroll[0] + kScrollStep;
  if (KRAKEN_GB7_TEST == 2) {
    e.FastCopy(VaC(), kCPitch, 0, top, d.cw, d.ch - kScrollStep, VaC(), kCPitch, 0, top + kScrollStep);
  } else {
    e.Copy(VaC(), kCPitch, 0, top, d.cw, d.ch - kScrollStep, VaC(), kCPitch, 0, top + kScrollStep);
  }
  e.Flush(kScratchWinOff, 0, false);
  e.Colour(VaC(), kCPitch, 0, top + d.ch - kScrollStep, d.cw, kScrollStep, Stripe(0, d.ch - kScrollStep + s));
  e.Flush(kScratchWinOff, 0, false);
  gN.scroll[0] = s;
}

// The whole frame into buffer k: desktop, then each window back to front.
void Compose(Cmd& e, uint32_t k) {
  uint64_t va = VaB(k);
  e.Colour(va, gN.pitch, 0, 0, gN.w, gN.h, kDesk);
  for (uint32_t j = 0; j < 3; ++j) {
    uint32_t i = gN.z[KRAKEN_GB7_TEST == 1 ? 2 - j : j];
    const WinDef& d = kWin[i];
    uint32_t x = gN.x[i], y = gN.y[i];
    e.Colour(va, gN.pitch, x - kBorder, y - kTitle - kBorder, d.cw + 2 * kBorder, d.ch + kTitle + 2 * kBorder,
             kFrameRgb);
    e.Colour(va, gN.pitch, x, y - kTitle, d.cw, kTitle, d.title);
    e.Copy(va, gN.pitch, x, y, d.cw, d.ch, VaC(), kCPitch, 0, kCRow[i]);
  }
  if (kCon) {
    e.Colour(va, gN.pitch, kConX - kBorder, kConY - kTitle - kBorder, kConW + 2 * kBorder,
             kConH + kTitle + 2 * kBorder, kFrameRgb);
    e.Colour(va, gN.pitch, kConX, kConY - kTitle, kConW, kTitle, kConTitle);
    e.Copy(va, gN.pitch, kConX, kConY, kConW, kConH, VaT(), kTPitch, 0, 0);
  }
}

// What the scene shows at (x, y), from the same tables.
uint32_t Expect(uint32_t x, uint32_t y) {
  if (kCon && x + kBorder >= kConX && x < kConX + kConW + kBorder && y + kTitle + kBorder >= kConY &&
      y < kConY + kConH + kBorder) {
    if (x >= kConX && x < kConX + kConW && y >= kConY && y < kConY + kConH) return ConPixel(x - kConX, y - kConY);
    if (x >= kConX && x < kConX + kConW && y + kTitle >= kConY && y < kConY) return kConTitle;
    return kFrameRgb;
  }
  for (uint32_t j = 3; j-- > 0;) {
    uint32_t i = gN.z[j];
    const WinDef& d = kWin[i];
    uint32_t wx = gN.x[i], wy = gN.y[i];
    if (x + kBorder < wx || x >= wx + d.cw + kBorder || y + kTitle + kBorder < wy || y >= wy + d.ch + kBorder) continue;
    if (x >= wx && x < wx + d.cw && y >= wy && y < wy + d.ch) return Stripe(i, y - wy + gN.scroll[i]);
    if (x >= wx && x < wx + d.cw && y + kTitle >= wy && y < wy) return d.title;
    return kFrameRgb;
  }
  return kDesk;
}

// The buffer frame f is drawn into (GB7_TEST=3: the one on the screen).
uint32_t Back(uint32_t f) { return KRAKEN_GB7_TEST == 3 && f != 0 ? (f - 1) & 1 : f & 1; }

uint32_t Pixel(uint32_t k, uint32_t x, uint32_t y) {
  uint64_t entry = k == 0 ? gFlip.b_index : gN.dg;
  return GfxMmioRead32(gFlip.aperture + (entry << 12) + uint64_t{y} * gN.pitch + 4 * x) & 0xFFFFFFu;
}

// At a hold: a 6 x 4 grid of probes and each overlap's centre, buffer k.
void Probe(const char* phase, uint32_t k) {
  uint32_t ok = 0, n = 0, bad_x = 0, bad_y = 0, bad_got = 0, bad_want = 0;
  auto one = [&](uint32_t x, uint32_t y) {
    uint32_t got = Pixel(k, x, y), want = Expect(x, y);
    ++n;
    if (got == want) {
      ++ok;
    } else if (bad_got == 0 && bad_want == 0) {
      bad_x = x, bad_y = y, bad_got = got, bad_want = want | 0x1000000u;
    }
  };
  for (uint32_t j = 0; j < 4; ++j)
    for (uint32_t i = 0; i < 6; ++i) one((2 * i + 1) * gN.w / 12, (2 * j + 1) * gN.h / 8);
  for (uint32_t a = 0; a < 3; ++a) {
    for (uint32_t b = a + 1; b < 3; ++b) {
      uint32_t x0 = gN.x[a] > gN.x[b] ? gN.x[a] : gN.x[b], y0 = gN.y[a] > gN.y[b] ? gN.y[a] : gN.y[b];
      uint32_t xa = gN.x[a] + kWin[a].cw, xb = gN.x[b] + kWin[b].cw, ya = gN.y[a] + kWin[a].ch, yb = gN.y[b] + kWin[b].ch;
      uint32_t x1 = xa < xb ? xa : xb, y1 = ya < yb ? ya : yb;
      if (x0 < x1 && y0 < y1) one((x0 + x1) / 2, (y0 + y1) / 2);
    }
  }
  if (kCon) {
    // Every cell of the used lines at two inked rows of a glyph (5 and 10),
    // column 3, and a grid over the rest of the console.
    for (uint32_t r = 0; r < gCon.rows; ++r)
      for (uint32_t col = 0; col < kConCols; col += 1)
        for (uint32_t gy = 5; gy <= 10; gy += 5) one(kConX + col * 8 + 3, kConY + r * 16 + gy);
    for (uint32_t j = 0; j < 4; ++j)
      for (uint32_t i = 0; i < 8; ++i) one(kConX + (2 * i + 1) * kConW / 16, kConY + (2 * j + 1) * kConH / 8);
  }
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

// A flip done, allowing a late one: WaitFlip's bound (8 frames or 1 s) up to
// four times (a loaded QEMU host can deliver it late; on the board it comes
// at the next vblank). The count of late ones is printed.
uint32_t gLateFlips;
bool WinWaitFlip(uint32_t n) {
  for (uint32_t i = 0; i < 4; ++i) {
    if (WaitFlip(n)) {
      if (i != 0) ++gLateFlips;
      return true;
    }
  }
  return false;
}

bool WinCrumb(uint32_t v) {
  Bound b(kWinCrumbMs);
  while (Uc32(gW.l.hwsp, kCrumbWinOff) != v) {
    if (b.Over()) return false;
  }
  return true;
}

// Frame f into buffer f & 1: its commands at the ring's tail (wrapped with
// MI_NOOPs when they do not fit before the end), submitted, its breadcrumb
// waited for, then the flip and its flip done.
bool Frame(Cmd& e) {
  if (kCon) ConRender();  // before the submission: this frame's copy reads T
  uint32_t f = gN.frames, k = KRAKEN_GB7_TEST == 3 && f != 0 ? (f - 1) & 1 : f & 1;
  e.Flush(kCrumbWinOff, kCrumbWin + f, true);
  e(0x02u << 23);  // MI_USER_INTERRUPT
  if (e.n & 1) e(0);
  if (e.n >= kFrameMaxDw) {
    Say("gb7: a frame's commands overflow the frame buffer: the run stops\n");
    return false;
  }
  uint32_t at = gN.tail / 4;
  if (at + e.n > kRingDw) {
    for (uint32_t i = at; i < kRingDw; ++i) gN.ring[i] = 0;  // MI_NOOP
    at = 0;
  }
  for (uint32_t i = 0; i < e.n; ++i) gN.ring[at + i] = gN.cmd[i];
  gN.tail = ((at + e.n) % kRingDw) * 4;
  Put(gN.base + kNRing, gN.ring, 0, kNRingPages);
  uint32_t v0 = OrdLoad32(&gVblanks);
  uint64_t t0 = rdtsc();
  if (f == 0) {
    WinLrc(gN.tail);
    uint32_t lrca = NGgtt(kNLrc);
    uint32_t reg[12] = {Evt(kARegister), 1, kCtxWin, 3, 1, 0, 0, 0, 0, 0, lrca | 1u | 3u << 3 | 1u << 8, 0};
    uint32_t pol[8] = {Evt(kACtxPol), kCtxWin, 0x2001u << 16 | 1, 1000, 0x2002u << 16 | 1, 640000, 0x2003u << 16 | 1, 2};
    H2g(0, reg, 12);
    H2g(0, pol, 8);
    Event3(kAModeSet, kCtxWin, 1);
    gN.ctx_on = G2hIs(kAModeDone, kCtxWin, 1, 4);
    if (!gN.ctx_on) return false;
  } else {
    // Only the ring tail: the engine wrote the head back into the image
    // after the last frame, and the rest of the image is its own.
    gN.lrc[1024 + 0x07] = gN.tail;
    UcW32(gN.base + kNLrc + 1, 0x07 * 4, gN.tail);
    uint32_t sched[2] = {Evt(kASched), kCtxWin};
    H2g(0, sched, 2);
  }
  if (!WinCrumb(kCrumbWin + f)) {
    SayHex("gb7: no breadcrumb for frame ", f);
    gN.all_crumbs = false;
    return false;
  }
  uint64_t us = gTicksPerSecond != 0 ? (rdtsc() - t0) * 1000000 / gTicksPerSecond : 0;
  if (us > gN.max_us) gN.max_us = us;
  uint32_t n = OrdLoad32(&gFlipDone);
  W(kPlaneSurf, Surf(k));
  if (!WinWaitFlip(n)) {
    SayHex("gb7: no flip done for frame ", f);
    gN.all_flips = false;
    return false;
  }
  uint32_t vb = OrdLoad32(&gVblanks) - v0;
  if (vb > gN.max_vb) gN.max_vb = vb;
  if (f != 0 && vb > 1) gN.missed += vb - 1;
  ++gN.frames;
  e.n = 0;
  return true;
}

void Hold(const char* what, uint64_t s) {
  Say("gb7: ");
  Say(what);
  SayHex(", held for the photo, seconds ", s);
  WaitMsec(s * 1000);
}

bool WinScript() {
  Cmd e;
  if (kCon) {
    ConSet(0, "kraken console (test image)");
    ConSet(1, "ping 10.0.2.2: static line (no network in this image)");
    gCon.rows = 2;
    ConPrompt();
    ConDirty(0, kConRows);  // every line, the empty ones too, into T once
    ConSay();
  }
  // step 0: the clients, the first frame.
  FillC(e);
  e.Flush(kScratchWinOff, 0, false);
  Compose(e, 0);
  if (!Frame(e)) return false;
  Probe("step 0", 0);
  Hold("step 0 three windows, window 1 on top", kHold0S);
  // step 1: window 1 dragged.
  uint32_t vb0 = gN.missed;
  for (uint32_t s = 0; s < kDragN; ++s) {
    gN.x[1] += kDragDx;
    gN.y[1] += kDragDy;
    Compose(e, Back(gN.frames));
    if (!Frame(e)) return false;
  }
  SayHex("gb7: step 1 window 1 dragged, frames ", kDragN, "");
  SayHex(", missed vblanks ", gN.missed - vb0);
  Probe("step 1", Back(gN.frames - 1));
  // step 2: window 2 raised.
  gN.z[0] = 0, gN.z[1] = 1, gN.z[2] = 2;
  Compose(e, Back(gN.frames));
  if (!Frame(e)) return false;
  Probe("step 2", Back(gN.frames - 1));
  Hold("step 2 window 2 raised", kHold2S);
  // step 3: window 0's client scrolled in place.
  vb0 = gN.missed;
  for (uint32_t s = 0; s < kScrollN; ++s) {
    ScrollC(e);
    Compose(e, Back(gN.frames));
    if (!Frame(e)) return false;
  }
  SayHex("gb7: step 3 window 0 scrolled, frames ", kScrollN, "");
  SayHex(", missed vblanks ", gN.missed - vb0);
  Probe("step 3", Back(gN.frames - 1));
#if !defined(KRAKEN_GB7_KEYS)
  if (kCon) {
    // Typing: one key a frame (the feeder; the mailbox's key reader takes
    // its place in the combined image).
    vb0 = gN.missed;
    constexpr uint32_t kPerFrame = KRAKEN_GB7_SHORT ? 7 : 1;  // keys a frame
    for (uint32_t k = 0; k < kNKeys;) {
      for (uint32_t j = 0; j < kPerFrame && k < kNKeys; ++j, ++k) {
        ConKey(kKeys[k]);
        ++gCon.keys;
      }
      Compose(e, Back(gN.frames));
      if (!Frame(e)) return false;
    }
    SayHex("gb7: typing, keys ", gCon.keys, "");
    SayHex(", missed vblanks ", gN.missed - vb0);
    ConSay();
    Probe("typing", Back(gN.frames - 1));
  }
  Hold("step 4 final scene", kHold4S);
#endif
  return true;
}

#if defined(KRAKEN_GB7_KEYS)
// GB7_KEYS=1: the typing step from the HID mailbox, on the console thread
// (gfx_guc_x64.inc), the one key reader. Each poll is one key frame
// (HidMboxKeyFrame, which HID_MBOX_KSTALL counts); a frame is composed and
// shown only when keys came. It ends 5 s after the last key (idle) or 120 s
// after the start (bound). The waits are TSC spins and frame waits, all
// preemptible, and no lock is held across them: the gfx code takes none,
// and Say holds the serial lock only while it prints (interrupts saved).
constexpr uint64_t kTypeIdleS = 5, kTypeBoundS = 120;
void WinEnd(bool ok);
bool gConLive;  // WinRun stopped after step 3 with the console thread to come
// The console thread's sleeps: parked until its own deadline-queue entry
// fires on its CPU (as the rseq self-test's probe), never a spin, so that
// the unit's threads on the same CPU run meanwhile. A wake before the
// deadline (a stale permit) parks again.
TimerEntry gConTick;
void ConTickFire(TimerEntry* e) { ThreadUnparkTcb(reinterpret_cast<SccTcb*>(e->arg)); }
void ConSleepMs(uint64_t ms) {
  uint64_t until = rdtsc() + gTicksPerSecond / 1000 * ms;
  gConTick.fire = &ConTickFire;
  gConTick.arg = reinterpret_cast<uint64_t>(GfxCurrentTcb());
  while (rdtsc() < until) {
    TimerInsert(&gConTick, until);
    GfxPark();
  }
}
void ConHold(const char* what, uint64_t s) {
  Say("gb7: ");
  Say(what);
  SayHex(", held for the photo (the console thread parked), seconds ", s);
  ConSleepMs(s * 1000);
}
bool WinTypeMailbox() {
  Cmd e;
  uint32_t cpu0 = ThisCpuIndex(), moved = 0;
  uint64_t p0 = ThreadPreemptions(), mid = 0;
  uint64_t r0 = readgsqword(offsetof(Cpu, rq_switch_retry)), s0 = readgsqword(offsetof(Cpu, rq_switch_resched));
  SayHex("gb7: typing (mailbox): start, cpu ", cpu0);
  uint64_t t0 = rdtsc(), last = 0;
  uint64_t idle = gTicksPerSecond * kTypeIdleS, bound = gTicksPerSecond * kTypeBoundS;
  uint32_t vb0 = gN.missed, polls = 0;
  const char* end = "bound";
  for (;;) {
    uint64_t now = rdtsc();
    if (last != 0 && now - last >= idle) {
      end = "idle";
      break;
    }
    if (now - t0 >= bound) break;
    HidMboxKeyFrame();
    ++polls;
    uint32_t k = 0, got = 0;
    while (HidMboxKey(&k) != 0) {
      ConKey(k);
      ++gCon.keys;
      ++got;
    }
    if (got == 0) {
      ConSleepMs(16);
      continue;
    }
    uint32_t c = ThisCpuIndex();
    uint64_t q = ThreadPreemptions();
    Compose(e, Back(gN.frames));
    bool f = Frame(e);
    if (ThisCpuIndex() == c) {
      mid += ThreadPreemptions() - q;
    } else {
      ++moved;
    }
    if (!f) {
      end = "error";
      break;
    }
    last = rdtsc();  // idle counts from the frame's end
  }
  SayHex("gb7: typing (mailbox): keys ", gCon.keys, "");
  SayHex(", kdrop ", HidMboxKeyDrops(), ", ended ");
  Say(end);
  Say("\n");
  uint32_t cpu1 = ThisCpuIndex();
  SayHex("gb7: console thread: cpu ", cpu0, "");
  SayHex(" at the start, ", cpu1, " at the end");
  SayHex(", key polls ", polls, "");
  SayHex(", frames moved between cpus ", moved, "");
  SayHex(", this cpu's preemptions during frames ", mid, "");
  SayHex(", during the step ", cpu1 == cpu0 ? ThreadPreemptions() - p0 : 0, cpu1 == cpu0 ? "" : " (moved)");
  SayHex(", switch retries ", cpu1 == cpu0 ? readgsqword(offsetof(Cpu, rq_switch_retry)) - r0 : 0, "");
  SayHex(", switch resched ", cpu1 == cpu0 ? readgsqword(offsetof(Cpu, rq_switch_resched)) - s0 : 0, "");
  SayHex(", missed vblanks ", gN.missed - vb0);
  ConSay();
  Probe("typing", Back(gN.frames - 1));
  return end[0] != 'e';
}
#endif

// After GB-5's copy engine run: the script, then the plane back, the
// context disabled and deregistered.
void WinRun() {
  gN.w = (gFlip.size & 0x1FFF) + 1;
  gN.h = (gFlip.size >> 16 & 0x1FFF) + 1;
  gN.pitch = (gFlip.stride & 0xFFF) * 64;
  gN.all_crumbs = gN.all_flips = true;
  if (!gW.breadcrumb || gW.cat || !gW.off) {
    Say("gb7: the copy engine run did not complete: the window test is skipped\n");
    gN.skipped = true;
    return;
  }
  if (gN.w < kMinW || gN.h < kMinH) {
    SayHex("gb7: the mode is smaller than 1920x1080: the window test is skipped; size ", gFlip.size);
    gN.skipped = true;
    return;
  }
  // The window's pages are in use too, then D and C, then D's entries.
  if (!gW.ram) {
    for (uint64_t i = 0; i < gW.pages; ++i) MarkUsed(((gW.dsm - gFlip.dsm) >> 12) + i);
  }
  gN.dg = FreeGgttRun(gFlip.b_pages, gW.g);
  if (gN.dg == 0) {
    Say("gb7: no free GGTT entries for buffer D: the window test is skipped\n");
    gN.skipped = true;
    return;
  }
  if (!TakePages("buffer D", gFlip.b_pages, &gN.d) || !TakePages("surface C", kCPages, &gN.c)) {
    gN.skipped = true;
    return;
  }
  for (uint64_t i = 0; i < gFlip.b_pages; ++i) SetPte(gN.dg + i, gN.d.At(i) | 1);
  FlushGgtt();
  gN.lrc = Staging(2);
  gN.ring = Staging(kNRingPages);
  gN.ppgtt = Staging(WinPpgttPages(gFlip.b_pages));
  gN.cmd = Staging((kFrameMaxDw * 4 + 4095) / 4096);
  if (kCon) gCon.line = Staging((uint64_t{kTPitch} * 16 + 4095) / 4096);
  for (uint32_t i = 0; i < 3; ++i) gN.x[i] = kX0[i], gN.y[i] = kY0[i], gN.scroll[i] = 0;
  gN.z[0] = 0, gN.z[1] = 2, gN.z[2] = 1;
  SayHex("gb7: window test: D at GGTT entry ", gN.dg, "");
  SayHex(gW.ram ? ", in frames from " : ", stolen memory ", gN.d.At(0), "");
  SayHex(", C pages ", kCPages, "");
  SayHex(gW.ram ? " in frames from " : " stolen memory ", gN.c.At(0));
  WinPpgtt();
  UcW32(gW.l.hwsp, kCrumbWinOff, 0);
  bool cat0 = gW.cat;
  bool ok = WinScript();
#if defined(KRAKEN_GB7_KEYS)
  (void)cat0;  // false: the script runs only after a copy engine run with no CAT
  if (ok) {  // the console thread types, holds and ends the test (WinEnd)
    gConLive = true;
    return;
  }
  WinEnd(ok);
}

// After the script (GB7_KEYS=1: on the console thread): the plane back, the
// context disabled and deregistered, D's entries cleared.
void WinEnd(bool ok) {
  bool cat0 = false;  // as WinRun's: the script runs only with no CAT so far
#endif
  uint32_t n = OrdLoad32(&gFlipDone);
  W(kPlaneSurf, gFlip.surf0);
  Say(WinWaitFlip(n) ? "gb7: flipped back to the firmware's surface\n" : "gb7: flip back: no flip done\n");
  if (gN.ctx_on) {
    WaitMsec(20);
    uint32_t m[8];
    if (!gW.cat && Uc32(gW.l.ct_desc, 0x800 + 4) != gW.g2h_head) (void)G2h(m);  // a CAT error after the frames
    Event3(kAModeSet, kCtxWin, 0);
    gN.off = G2hIs(kAModeDone, kCtxWin, 0, 4);
    if (KRAKEN_GB7_TEST == 4) {  // mutant: a submission after the disable
      uint32_t sched[2] = {Evt(kASched), kCtxWin};
      H2g(0, sched, 2);
    }
    Event2(kADereg, kCtxWin);
    gN.off = G2hIs(kADeregDone, kCtxWin, 0, 3) && gN.off;
  }
  gN.cat = gW.cat && !cat0;
  for (uint64_t i = 0; i < gFlip.b_pages; ++i) SetPte(gN.dg + i, 0);
  FlushGgtt();
  uint64_t left = 0;
  for (uint64_t i = 0; i < gFlip.b_pages; ++i) left += PteAt(gN.dg + i) & 1;
  SayHex("gb7: buffer D's GGTT entries cleared ", gFlip.b_pages - left, "");
  SayHex(" of ", gFlip.b_pages);
  Say(ok ? "gb7: script done" : "gb7: script stopped");
  SayHex(" (hex): frames ", gN.frames, "");
  SayHex(", missed vblanks ", gN.missed, "");
  SayHex(", most vblanks a frame ", gN.max_vb, "");
  SayHex(", slowest frame us ", gN.max_us, "");
  SayHex(", late flip dones ", gLateFlips);
  SayHex("gb7: RING_FAULT ", R(kRingFault));
}

void WinSummary() {
  Say("gb7: summary: window context ");
  Say(gN.skipped ? "skipped" : gN.ctx_on ? "enabled" : "no");
  SayHex(", frames (hex) ", gN.frames, "");
  Say(gN.all_crumbs ? ", every breadcrumb" : ", a breadcrumb MISSING");
  Say(gN.all_flips ? ", every flip done" : ", a flip done MISSING");
  SayHex(", holds passing ", gN.holds_ok, "");
  SayHex(" of ", gN.holds, "");
  SayHex(", probes ", gN.probes_ok, "");
  SayHex(" of ", gN.probes, "");
  Say(gN.cat ? ", CAT" : ", no CAT");
  Say(gN.off ? ", disabled and deregistered\n" : ", disable/deregister not confirmed\n");
}
