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
 * BOARD_GFX_WIN=3 (GB-7t; needs BOARD_GFX_RCS=1, after GB-6's own run) adds
 * a fifth window whose client, surface K (384 x 384, pages of its own, as
 * C's), the render engine draws each frame of step 5: a cube the CPU turns
 * (integer, a sine table of 14 fraction bits) and projects, drawn with GB-6's state into K by
 * one render context kept across the frames (GB7T_RCS_ONESHOT=1: GB-6's
 * register / enable / disable / deregister each frame), its breadcrumb
 * waited for before the copy engine composes the frame, K copied in and then
 * cleared. Each cube frame prints its visible faces and their centroids,
 * which the host replays (cube_expect.py); the cube probes check K's corners
 * and each visible face's centroid against the image's own vertices.
 *
 * GB7_TEST (build.sh): 1 the windows composed in the wrong order (the
 * probes must fail); 2 the scroll by a fast copy, whose source and
 * destination overlap (the model must refuse it); 3 every frame after the
 * first drawn into the buffer on the screen (the model's --scanout-write
 * must flag it); 4 one SCHED_CONTEXT sent
 * after the context is disabled (the model must flag it); 5 (console) the
 * shift key ignored (the printed line differs from the script's); 6
 * (console) each changed line rendered one row low (the probes must fail);
 * 7 (cube) Front Winding CCW, the back faces drawn (the cube probes must
 * fail); 8 (cube) turned the other way (the printed lines differ from the
 * replay, the probes pass).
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
constexpr uint32_t kWinMinW = 1920, kWinMinH = 1080;
constexpr uint32_t kRingDw = kNRingPages * 1024, kFrameMaxDw = 1536;

// The console (BOARD_GFX_WIN=2): 72 x 24 cells of 8 x 16 pixels in T.
constexpr bool kCon = KRAKEN_BOARD_GFX_WIN >= 2;  // WIN=3 keeps the console
constexpr uint32_t kConCols = 72, kConRows = 24, kConW = kConCols * 8, kConH = kConRows * 16;
constexpr uint32_t kTPitch = kConW * 4, kCapBands = KRAKEN_HOL(6, 0), kTRows = kConH + KRAKEN_HOL(kTitle, 0);  // + captions
constexpr uint64_t kTPages = kCon ? (uint64_t{kTPitch} * kTRows + 4095) / 4096 : 0;
constexpr uint32_t kConX = 100, kConY = 640, kConTitle = 0x00A0A040u;
constexpr uint32_t kConFg = 0x00E0E0E0u, kConBg = 0x00101010u;
// The cube window (BOARD_GFX_WIN=3): surface K, 384 x 384, the render
// engine's target; pages of its own, as C's (a free stolen run on the board,
// frames in QEMU, where the bump's block cannot hold it beside the window).
constexpr bool kCube = KRAKEN_BOARD_GFX_WIN == 3;
constexpr uint32_t kKW = 384, kKPitch = kKW * 4;
constexpr uint64_t kKPages = kCube ? uint64_t{kKPitch} * kKW / 4096 : 0;
constexpr uint32_t kCubeWX = 1460, kCubeWY = 100, kCubeTitle = KRAKEN_HOL(0x00A01818u, 0x00808080u), kCubeBg = KRAKEN_HOL(0x00101830u, 0x00182028u);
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

#if KRAKEN_BOARD_GFX_WIN == 3
// The window test's staging pages from 2 MiB frames (WB, as Staging's): with
// GB-6's run beside it the bump's block cannot hold them in QEMU.
uint64_t gStageFrame, gStageUsed;
uint32_t* WinStaging(uint64_t pages) {
  if (gStageFrame == 0 || gStageUsed + pages > 512) {
    gStageFrame = FrameAlloc();
    gStageUsed = 0;
    if (gStageFrame == 0 || pages > 512) PANIC("gb7: no frame for the window test's staging");
  }
  auto* w = reinterpret_cast<uint32_t*>(gStageFrame + (gStageUsed << 12));
  gStageUsed += pages;
  for (uint64_t i = 0; i < pages * 1024; ++i) w[i] = 0;
  return w;
}
#define WIN_STAGING WinStaging
#else
#define WIN_STAGING Staging
#endif
// GB7_STATS=1 (gfx_stats_x64.inc, M-e): the stats window, on top. Its
// surface G is pages of its own, as D's (not the GuC window's: in QEMU that
// window is the bump's, which has no room left for G): frames in QEMU,
// written by the CPU in place; a free stolen run on the board with GGTT
// entries of its own, written through the aperture (WC + SFENCE, as T).
#if defined(KRAKEN_GB7_STATS)
constexpr uint32_t kStatsCols = 40, kStatsRows = 8, kStatsW = kStatsCols * 8, kStatsH = kStatsRows * 16;
constexpr uint32_t kGPitch = kStatsW * 4;
constexpr uint64_t kGPages = (uint64_t{kGPitch} * kStatsH + 4095) / 4096;
constexpr uint32_t kStatsX = 1460, kStatsY = 640, kStatsTitle = 0x00406080u;
constexpr uint32_t kStatsFg = 0x00E0E0A0u, kStatsBg = 0x00101820u;
uint32_t StatsPixel(uint32_t x, uint32_t y);
void StatsUpdate();
void StatsSay(const char* what);
void StatsSummary();
Pages gStatsG;      // surface G
uint64_t gStatsGg;  // G's first GGTT entry (board); 0 in QEMU
bool StatsTake();
void StatsAperture();
void StatsEnd();
#else
constexpr uint64_t kGPages = 0;
#endif

struct WinRunState {
  uint64_t base, dg;  // first window page; D's first GGTT entry
  Pages d, c;
#if KRAKEN_BOARD_GFX_WIN == 3
  Pages k;  // the cube window's surface K
#endif
  uint32_t w, h, pitch;
  uint32_t x[3], y[3], scroll[3], z[3];  // z: back to front
  uint32_t tail, frames, missed, max_vb, probes_ok, probes, holds_ok, holds;
  uint64_t max_us;
  bool ctx_on, all_crumbs, all_flips, cat, off, skipped;
  uint32_t *lrc, *ring, *ppgtt, *cmd;  // WB staging
};
WinRunState gN;

uint64_t WinPpgttPages(uint64_t b_pages) { return 3 + (2 * b_pages + kCPages + kTPages + kKPages + kGPages + 511) / 512; }
uint64_t WinPages(uint64_t b_pages) { return kNPpgtt + WinPpgttPages(b_pages) + kTPages; }
uint64_t TOff() { return kNPpgtt + WinPpgttPages(gFlip.b_pages); }  // T's first page from gN.base
#if defined(KRAKEN_GB7_STATS)
uint64_t VaG() { return kVaW + ((2 * gFlip.b_pages + kCPages + kTPages + kKPages) << 12); }
#endif
#if KRAKEN_BOARD_GFX_WIN == 3
uint64_t VaK() { return kVaW + ((2 * gFlip.b_pages + kCPages + kTPages) << 12); }
#endif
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
  uint64_t n = 2 * gFlip.b_pages + kCPages + kTPages + kKPages + kGPages, pts = (n + 511) / 512;
  t[0] = pdpt | 3;
  t[512 + (kVaW >> 30)] = pd | 3;
  for (uint64_t k = 0; k < pts; ++k) t[1024 + ((kVaW >> 21) & 511) + k] = (pd + 4096 * (1 + k)) | 3;
  for (uint64_t i = 0; i < n; ++i) {
    uint64_t pa = i < gFlip.b_pages ? gFlip.b_dsm + (i << 12)
                : i < 2 * gFlip.b_pages ? gN.d.At(i - gFlip.b_pages)
                : i < 2 * gFlip.b_pages + kCPages ? gN.c.At(i - 2 * gFlip.b_pages)
#if defined(KRAKEN_GB7_STATS)
                : i >= 2 * gFlip.b_pages + kCPages + kTPages + kKPages
                    ? gStatsG.At(i - 2 * gFlip.b_pages - kCPages - kTPages - kKPages)
#endif
#if KRAKEN_BOARD_GFX_WIN == 3
                : i >= 2 * gFlip.b_pages + kCPages + kTPages ? gN.k.At(i - 2 * gFlip.b_pages - kCPages - kTPages)
#endif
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
#if KRAKEN_BOARD_GFX_WIN >= 2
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
    WIN_WC_COPY(Dst(gN.base + TOff()) + uint64_t{at} * 16 * kTPitch, reinterpret_cast<uint64_t>(gCon.line),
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

#if defined(KRAKEN_GB7_HOLIDAY)
// SYS2_HOLIDAY: italic window captions. A caption's letters are the font's
// Mathematical Italic ones (A-Z from U+1D434, a-z from U+1D44E, 16 wide; h
// is U+210E, the block's slot U+1D455 being a reserved hole); any other
// character is its own 8-wide glyph sheared right by (15 - row) / 4 pixels.
// Every window has one (stage 2): the tree's, the console's, the three
// windows' and the stats window's (GB7_STATS=1; else its strip stays empty).
// Each caption is drawn once by the CPU into a strip of T below the
// console's rows (kTitle rows, the title colour behind the text; the strips
// side by side in that one band, which is all the memory QEMU's block has
// room for), and the copy engine copies the strip over its window's title
// fill each frame; Expect reads the same pixels.
constexpr uint32_t kCapFg = 0x00FFFFFFu, kCapPad = 6, kCapTop = 2;
enum : uint32_t { kCapTree, kCapCon, kCapWin0, kCapStats = kCapWin0 + 3 };
constexpr const char* kCapText[kCapBands] = {"Happy holidays", "Console",      "Red",
                                             "Green",          "Blue",         "GC statistics"};
constexpr uint32_t kCapMaxChars = 16;
uint32_t gCapW[kCapBands];      // each strip's width: the text's, with the padding
uint32_t gCapX[kCapBands];      // each strip's first column in T's caption band
uint32_t gCapTitle[kCapBands];  // the title colour behind the text
uint32_t CapCode(char ch, bool* oblique) {
  *oblique = false;
  if (ch >= 'A' && ch <= 'Z') return 0x1D434u + static_cast<uint32_t>(ch - 'A');
  if (ch == 'h') return 0x210Eu;
  if (ch >= 'a' && ch <= 'z') return 0x1D44Eu + static_cast<uint32_t>(ch - 'a');
  *oblique = true;
  return static_cast<uint8_t>(ch);
}
// A caption glyph, spaced proportionally: its ink columns (after the
// oblique shear) lo..hi found from its bits, drawn from lo and advancing
// by its ink width + kCapGap; a glyph without ink (space) advances kCapSpace.
constexpr uint32_t kCapGap = 2, kCapSpace = 7;
struct CapGlyph {
  const unsigned char* g = nullptr;
  bool oblique = false, wide = false;
  uint32_t w = 8, lo = 0, adv = kCapSpace;
  CapGlyph() = default;
  uint32_t Shift(uint32_t gy) const { return oblique && !wide ? (15 - gy) / 4 : 0; }
  bool Ink(uint32_t gx, uint32_t gy) const { return ((wide ? g[2 * gy + gx / 8] : g[gy]) >> (7 - gx % 8)) & 1; }
  explicit CapGlyph(char ch) {
    g = DisplayGlyphAny(CapCode(ch, &oblique), &wide);
    w = wide ? 16 : 8;
    if (g == nullptr) return;
    uint32_t l = 32, h = 0;
    for (uint32_t gy = 0; gy < 16; ++gy)
      for (uint32_t gx = 0; gx < w; ++gx)
        if (Ink(gx, gy)) {
          uint32_t sx = gx + Shift(gy);
          l = sx < l ? sx : l;
          h = sx > h ? sx : h;
        }
    if (l <= h) lo = l, adv = h - l + 1 + kCapGap;
  }
};
CapGlyph gCapG[kCapBands][kCapMaxChars];  // each caption's glyphs, measured once by CapInit
uint32_t gCapN[kCapBands];
// Pixel (x, y) of caption j's strip (y < kTitle).
uint32_t CapPixel(uint32_t j, uint32_t x, uint32_t y) {
  uint32_t pen = kCapPad;
  for (uint32_t k = 0; k < gCapN[j]; ++k) {
    const CapGlyph& c = gCapG[j][k];
    if (c.g != nullptr && y >= kCapTop && y < kCapTop + 16 && x >= pen && x < pen + c.adv) {
      uint32_t gy = y - kCapTop, gx = x - pen + c.lo;  // gx: the sheared column
      if (gx >= c.Shift(gy) && gx - c.Shift(gy) < c.w && c.Ink(gx - c.Shift(gy), gy)) return kCapFg;
    }
    pen += c.adv;
  }
  return gCapTitle[j];
}
uint32_t CapExpect(uint32_t j, uint32_t x, uint32_t y) { return x < gCapW[j] ? CapPixel(j, x, y) : gCapTitle[j]; }
void CapInit(uint32_t j, uint32_t title, uint32_t max_w) {
  uint32_t w = 2 * kCapPad, n = 0;
  for (const char* p = kCapText[j]; *p != 0 && n < kCapMaxChars; ++p, ++n) {
    gCapG[j][n] = CapGlyph(*p);
    w += gCapG[j][n].adv;
  }
  gCapN[j] = n;
  gCapW[j] = max_w == 0 ? 0 : w < max_w ? w : max_w;  // 0: no such window
  gCapX[j] = j == 0 ? 0 : gCapX[j - 1] + gCapW[j - 1];
  if (gCapX[j] + gCapW[j] > kConW) PANIC("gb7: the captions do not fit T's caption band");
  gCapTitle[j] = title;
}
// Every strip into T once: rendered in staging, then copied (WC + SFENCE on
// the board's aperture, as the console's lines).
void CapRender() {
  uint32_t* st = WIN_STAGING((uint64_t{kTPitch} * kTitle + 4095) / 4096);
  for (uint32_t y = 0; y < kTitle; ++y)
    for (uint32_t x = 0; x < kConW; ++x) {
      uint32_t j = 0;
      while (j < kCapBands && x >= gCapX[j] + gCapW[j]) ++j;
      st[y * kConW + x] = j < kCapBands ? CapPixel(j, x - gCapX[j], y) : 0;
    }
  WIN_WC_COPY(Dst(gN.base + TOff()) + uint64_t{kConH} * kTPitch, reinterpret_cast<uint64_t>(st),
              uint64_t{kTPitch} * kTitle / 8);
}
void CapSay() {
  for (uint32_t j = 0; j < kCapBands; ++j) {
    if (gCapW[j] == 0) continue;
    Say("gb7: caption '");
    Say(kCapText[j]);
    SayHex("', italic, strip width ", gCapW[j]);
  }
}
#endif

#if KRAKEN_BOARD_GFX_WIN == 3
// GB-7t (BOARD_GFX_WIN=3): the cube window. Each cube frame the CPU turns
// the cube's 8 corners (integer: a sine table of 256 steps, 14 fraction bits, no FPU),
// projects them orthographically into surface K and writes its 36
// vertices (GB-6's format, two triangles a face) into the render engine's
// vertex page; the render context (GB-6's state, render target K, cull
// BACK, Front Winding CW) draws them, its breadcrumb is waited for, and
// only then the copy engine composes the frame, K copied in as a fifth
// window's client and cleared for the next draw (an MI_FLUSH_DW between the
// copy and the clear, both before the frame's breadcrumb). No depth buffer:
// the front faces of a convex solid do not overlap. The context is
// registered once and each later frame is its ring tail and a
// SCHED_CONTEXT, as the window context's; GB7T_RCS_ONESHOT=1 submits each
// frame as GB-6 does (register, enable, breadcrumb, disable, deregister).
// The sine (14 fraction bits), a quarter wave: round(16384 sin(2 pi i / 256)), i = 0..64
// (cube_expect.py computes it again and checks it).
constexpr int32_t kSinQ[65] = {
    0,     402,   804,   1205,  1606,  2006,  2404,  2801,  3196,  3590,  3981,  4370,  4756,
    5139,  5520,  5897,  6270,  6639,  7005,  7366,  7723,  8076,  8423,  8765,  9102,  9434,
    9760,  10080, 10394, 10702, 11003, 11297, 11585, 11866, 12140, 12406, 12665, 12916, 13160,
    13395, 13623, 13842, 14053, 14256, 14449, 14635, 14811, 14978, 15137, 15286, 15426, 15557,
    15679, 15791, 15893, 15986, 16069, 16143, 16207, 16261, 16305, 16340, 16364, 16379, 16384};
constexpr int32_t SinQ(uint32_t a) {
  a &= 255;
  return a <= 64 ? kSinQ[a] : a <= 128 ? kSinQ[128 - a] : a <= 192 ? -kSinQ[a - 128] : -kSinQ[256 - a];
}
constexpr int32_t CosQ(uint32_t a) { return SinQ(a + 64); }
// Corner i at (+-kHalf) on each axis, + where bit (x 1, y 2, z 4) is set;
// faces +x, -x, +y, -y, +z, -z (GB-6's colours, kCubeRgb), each corner
// list counter-clockwise seen from outside, so clockwise on the screen (y
// down) when the face is towards the viewer: Front Winding CW.
constexpr int32_t kHalf = 100;
constexpr uint8_t kFace[6][4] = {{1, 3, 7, 5}, {0, 4, 6, 2}, {2, 6, 7, 3}, {0, 1, 5, 4}, {4, 5, 7, 6}, {0, 2, 3, 1}};
constexpr int32_t Cc(uint32_t i, uint32_t axis) { return (i >> axis & 1) != 0 ? 1 : -1; }
constexpr bool FacesOutward() {
  for (uint32_t f = 0; f < 6; ++f) {
    uint32_t ax = f / 2;
    int32_t sg = f % 2 == 0 ? 1 : -1, a[3] = {}, b[3] = {};
    for (uint32_t k = 0; k < 4; ++k)
      if (Cc(kFace[f][k], ax) != sg) return false;
    for (uint32_t j = 0; j < 3; ++j) {
      a[j] = Cc(kFace[f][1], j) - Cc(kFace[f][0], j);
      b[j] = Cc(kFace[f][2], j) - Cc(kFace[f][0], j);
    }
    int32_t n[3] = {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]};
    if (n[ax] * sg <= 0) return false;
  }
  return true;
}
static_assert(FacesOutward(), "every face's corners counter-clockwise seen from outside");
// Guard band: a corner is at most kHalf * sqrt(3) (< 173.3) from K's centre
// in any rotation; with the fixed point's floor and the 2-pixel probe margin
// every projected vertex stays inside K's [0, 384) for every frame.
static_assert(kHalf * 17321 / 10000 + 1 + 1 + 2 <= int32_t{kKW / 2}, "the cube stays inside K");
// The script (step 5): spin frame s at yaw kYaw0 + kSpinStep s, pitch
// kTilt; then the scripted drag, frame s at yaw kYaw0 + kSpinStep (kSpinN - 1)
// + kArcYaw (s + 1), pitch kTilt + kArcPitch (s + 1) (dx: yaw, dy: pitch).
constexpr uint32_t kSpinN = KRAKEN_GB7_SHORT ? 8 : 120, kArcN = KRAKEN_GB7_SHORT ? 6 : 60;
constexpr uint32_t kYaw0 = 10, kTilt = 20, kSpinStep = 3, kArcYaw = 2, kArcPitch = 1;
static_assert(kSpinN + kArcN <= 0x100, "a cube frame's breadcrumb value is its own");
constexpr uint64_t kHold5S = 10;
constexpr uint32_t kCrumbCubeT = 0x00D4A800u;  // + the cube frame, at kCrumbCubeOff
// A cube frame's render breadcrumb wait. On the board a 384 x 384 draw takes
// microseconds; under QEMU the device model draws it on the host, and a
// loaded host has taken more than GB-6's 3 s (kRcsCrumbMs) for one frame
// of 180, so the cube waits up to 30 s (the bound only matters on failure).
constexpr uint64_t kCubeCrumbMs = 30000;
#if defined(KRAKEN_GB7T_RCS_ONESHOT)
constexpr bool kOneShot = true;
#else
constexpr bool kOneShot = false;
#endif
constexpr uint32_t kAny = 0xFFFFFFFFu;  // Expect: the cube's client (CubeProbe checks it)

struct CubeState {
  int32_t sx[8], sy[8];       // the corners in K
  uint32_t mask, pmask;       // visible faces; those probed (area and margin)
  uint32_t cx[6], cy[6];      // face centroids in K
  uint32_t frames, rtail, probes, probes_ok;
  uint64_t max_us;
  bool ctx_on, live, off, all_off, all_crumbs, skipped;
  uint32_t* cmd;              // WB staging: one frame's render commands
};
CubeState gCube;

// The corners at (yaw, pitch): y about the vertical axis, then x (14 fraction bits,
// arithmetic shifts), x right and y up into K (y down). Then each face:
// visible when clockwise on the screen (twice its signed area > 0); its
// centroid; probed when its area is 64 pixels or more and the centroid is 2
// pixels or more inside each edge.
void CubeProject(uint32_t yaw, uint32_t pitch) {
  uint32_t a = KRAKEN_GB7_TEST == 8 ? 256 - (yaw & 255) : yaw;  // NEG: turned the other way
  int64_t cy = CosQ(a), sy = SinQ(a), cp = CosQ(pitch), sp = SinQ(pitch);
  for (uint32_t i = 0; i < 8; ++i) {
    int64_t x = kHalf * Cc(i, 0), y = kHalf * Cc(i, 1), z = kHalf * Cc(i, 2);
    int64_t x1 = (cy * x + sy * z) >> 14, z1 = (cy * z - sy * x) >> 14;
    int64_t y2 = (cp * y - sp * z1) >> 14;
    gCube.sx[i] = static_cast<int32_t>(int64_t{kKW / 2} + x1);
    gCube.sy[i] = static_cast<int32_t>(int64_t{kKW / 2} - y2);
  }
  gCube.mask = gCube.pmask = 0;
  for (uint32_t f = 0; f < 6; ++f) {
    const uint8_t* q = kFace[f];
    int64_t s2 = 0, ax = 0, ay = 0;
    for (uint32_t k = 0; k < 4; ++k) {
      int64_t x0 = gCube.sx[q[k]], y0 = gCube.sy[q[k]], x1 = gCube.sx[q[(k + 1) % 4]], y1 = gCube.sy[q[(k + 1) % 4]];
      s2 += x0 * y1 - x1 * y0;
      ax += x0;
      ay += y0;
    }
    gCube.cx[f] = static_cast<uint32_t>(ax / 4);
    gCube.cy[f] = static_cast<uint32_t>(ay / 4);
    if (s2 <= 0) continue;
    gCube.mask |= 1u << f;
    bool inside = s2 >= 128;
    for (uint32_t k = 0; k < 4 && inside; ++k) {
      int64_t px = gCube.sx[q[k]], py = gCube.sy[q[k]];
      int64_t dx = gCube.sx[q[(k + 1) % 4]] - px, dy = gCube.sy[q[(k + 1) % 4]] - py;
      int64_t cr = dx * (int64_t{gCube.cy[f]} - py) - dy * (int64_t{gCube.cx[f]} - px);
      inside = cr * cr >= 4 * (dx * dx + dy * dy);
    }
    if (inside) gCube.pmask |= 1u << f;
  }
}

// The frame's line (cube_expect.py replays it): the script's yaw and
// pitch, the visible faces, each one's centroid in K.
void CubeSay(uint32_t f, uint32_t yaw, uint32_t pitch) {
  SayHex("gb7: cube frame ", f, "");
  SayHex(" yaw ", yaw & 255, "");
  SayHex(" pitch ", pitch & 255, "");
  SayHex(" faces ", gCube.mask, "");
  for (uint32_t i = 0; i < 6; ++i) {
    if ((gCube.mask >> i & 1) == 0) continue;
    SayHex(" ", i, "");
    SayHex(" at ", gCube.cx[i], "");
    SayHex(",", gCube.cy[i], "");
  }
  Say("\n");
}

// The 36 vertices (R16G16_SSCALED x, y in K; RGBA float), every face, into the vertex page.
void CubeVertices() {
  uint32_t* c = gR.vb + kVbCube / 4;
  uint32_t n = 0;
  for (uint32_t f = 0; f < 6; ++f) {
    const uint8_t* q = kFace[f];
    const uint8_t tri[6] = {q[0], q[1], q[2], q[0], q[2], q[3]};
    uint32_t rgb = kCubeRgb[f];
    for (uint32_t v : tri) {
      c[5 * n] = static_cast<uint32_t>(gCube.sy[v]) << 16 | static_cast<uint32_t>(gCube.sx[v]);
      c[5 * n + 1] = (rgb >> 16 & 0xFF) ? kOne : 0;
      c[5 * n + 2] = (rgb >> 8 & 0xFF) ? kOne : 0;
      c[5 * n + 3] = (rgb & 0xFF) ? kOne : 0;
      c[5 * n + 4] = kOne;
      ++n;
    }
  }
  Put(gR.base + kRVb, gR.vb, 0, kRVbPages);
}

// After GB-6's run: the render target becomes K (surface state, and K's
// pages at kVa in the render PPGTT instead of B's first ones).
bool CubeSetup() {
  if (gR.skipped || !gR.ran || !gR.off) {
    Say("gb7: GB-6's render run did not complete: the cube steps are skipped\n");
    return false;
  }
  gR.w = gR.h = kKW;
  gR.pitch = kKPitch;
  Rss(0x40, kVa, kKW, kKW);
  Put(gR.base + kRSsb, gR.ssb, 0, 1);
  uint64_t* t = reinterpret_cast<uint64_t*>(gR.ppgtt);
  for (uint64_t i = 0; i < 512; ++i) t[2048 + i] = i < kKPages ? gN.k.At(i) | 3 : 0;
  Put(gR.base + kRPpgtt, gR.ppgtt, 0, RcsPpgttPages(gFlip.b_pages));
  gCube.cmd = WIN_STAGING(1);
  gCube.all_crumbs = gCube.all_off = true;
  UcW32(gW.l.hwsp, kCrumbCubeOff, 0);
  SayHex("gb7: cube window: K pages ", kKPages, "");
  SayHex(", render context ", kCtxRcs, kOneShot ? ", one submission a frame (GB7T_RCS_ONESHOT=1)\n"
                                                 : ", kept across the frames\n");
  return true;
}

// The render context off: disabled and deregistered.
void CubeOff() {
  WaitMsec(20);
  uint32_t m[8];
  if (!gW.cat && Uc32(gW.l.ct_desc, 0x800 + 4) != gW.g2h_head) (void)G2h(m);  // a CAT error after the draw
  Event3(kAModeSet, kCtxRcs, 0);
  bool off = G2hIs(kAModeDone, kCtxRcs, 0, 4);
  Event2(kADereg, kCtxRcs);
  off = G2hIs(kADeregDone, kCtxRcs, 0, 3) && off;
  gCube.live = false;
  gCube.off = off;
  gCube.all_off = gCube.all_off && off;
}

// Cube frame f on the render engine: its commands at the ring's tail
// (one-shot: at 0), submitted, its breadcrumb waited for.
bool CubeRcs(uint32_t f) {
  bool fresh = kOneShot || f == 0;
  Emit e{gCube.cmd};
  uint32_t hwsp = Ggtt(gW.l.hwsp);
  e((0x05u << 23) | (1u << 8) | 1);  // MI_ARB_CHECK, pre-parser off
  e.Pc(0, (1u << 29) | (1u << 18) | (1u << 11) | (1u << 10) | (1u << 4) | (1u << 3) | (1u << 2),
       hwsp + kScratchOff, 0x11);    // invalidate (the vertex cache too: new vertices each frame)
  e((0x05u << 23) | (1u << 8));
  if (fresh && kWaOn && gR.wa_ctx != 0) {  // a new context: its workarounds, as RcsRing
    e(0x11000000u | (2 * gR.wa_ctx - 1));
    for (uint32_t i = 0; i < kWaN; ++i) {
      const Wa& a = kWa[i];
      if (!a.ctx) continue;
      e(a.reg);
      e(a.kind == kMasked ? a.bits << 16 | a.bits : a.kind == kField ? a.mask << 16 | a.bits :
        a.kind == kOr ? gR.wm_chicken2 | a.bits : a.bits);
    }
  }
#if KRAKEN_GB7_TEST == 7
  gCubeDraw = true;
#endif
  Draw(e, true);
#if KRAKEN_GB7_TEST == 7
  gCubeDraw = false;
#endif
  uint32_t flush = (1u << 28) | (1u << 27) | (1u << 12) | (1u << 13) | (1u << 5) | (1u << 7) | (1u << 0);
  e.Pc(1u << 9, flush, hwsp + kScratchOff + 16, 0x33);
  if (KRAKEN_GB7_HOL_FLUSH2) e.Pc(0, 0, hwsp + kScratchOff + 24, kCrumbCubeT + f), e.Pc(1u << 9, flush, hwsp + kScratchOff + 16, 0x44);  e.Pc(0, 0, hwsp + kCrumbCubeOff, kCrumbCubeT + f);  // GB7_HOL_FLUSH2: HolKnobs (one line: PANIC line numbers below stay)
  if (e.n & 1) e(0);
  if (e.n > 1024) {
    SayHex("gb7: a cube frame needs ring dwords ", e.n, ", more than the ring: the run stops\n");
    return false;
  }
  uint32_t at = kOneShot ? 0 : gCube.rtail / 4;
  if (at + e.n > 1024) {
    for (uint32_t i = at; i < 1024; ++i) gR.ring[i] = 0;  // MI_NOOP
    at = 0;
  }
  for (uint32_t i = 0; i < e.n; ++i) gR.ring[at + i] = gCube.cmd[i];
  gCube.rtail = ((at + e.n) % 1024) * 4;
  Put(gR.base + kRRing, gR.ring, 0, 1);
  uint64_t t0 = rdtsc();
  if (fresh) {
    RcsLrc(gCube.rtail);
    Zero(gR.base + kRLrc, kRLrcPages);
    Put(gR.base + kRLrc, gR.lrc, 0, 2);
    uint32_t lrca = RGgtt(kRLrc);
    uint32_t reg[12] = {Evt(kARegister), 1, kCtxRcs, 0, 1, 0, 0, 0, 0, 0, lrca | 1u | 3u << 3 | 1u << 8, 0};
    uint32_t pol[8] = {Evt(kACtxPol), kCtxRcs, 0x2001u << 16 | 1, 1000, 0x2002u << 16 | 1, 640000, 0x2003u << 16 | 1, 2};
    H2g(0, reg, 12);
    H2g(0, pol, 8);
    Event3(kAModeSet, kCtxRcs, 1);
    bool on = G2hIs(kAModeDone, kCtxRcs, 1, 4);
    gCube.ctx_on = f == 0 ? on : gCube.ctx_on && on;
    if (!on) {
      SayHex("gb7: cube frame ", f, ": render context: no MODE_DONE(enable)\n");
      return false;
    }
    gCube.live = true;
  } else {
    gR.lrc[1024 + 0x07] = gCube.rtail;  // only the tail, as the window context's frames
    UcW32(gR.base + kRLrc + 1, 0x07 * 4, gCube.rtail);
    uint32_t sched[2] = {Evt(kASched), kCtxRcs};
    H2g(0, sched, 2);
  }
  bool ok = true;
  for (Bound b(kCubeCrumbMs); Uc32(gW.l.hwsp, kCrumbCubeOff) != kCrumbCubeT + f;) {
    if (b.Over()) {
      ok = false;
      break;
    }
  }
  uint64_t us = gTicksPerSecond != 0 ? (rdtsc() - t0) * 1000000 / gTicksPerSecond : 0;
  if (us > gCube.max_us) gCube.max_us = us;
  if (!ok) {
    SayHex("gb7: no render breadcrumb for cube frame ", f);
    gCube.all_crumbs = false;
  }
  if (kOneShot) CubeOff();
  return ok;
}
#endif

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
#if defined(KRAKEN_GB7_HOLIDAY)
    e.Copy(va, gN.pitch, x, y - kTitle, gCapW[kCapWin0 + i], kTitle, VaT(), kTPitch, gCapX[kCapWin0 + i], kConH);
#endif
    e.Copy(va, gN.pitch, x, y, d.cw, d.ch, VaC(), kCPitch, 0, kCRow[i]);
  }
#if KRAKEN_BOARD_GFX_WIN == 3
  // The cube window: K copied in, then cleared for the next draw. The flush
  // between them orders the clear after the copy's reads; both come before
  // the frame's breadcrumb, which the next render draw waits behind.
  e.Colour(va, gN.pitch, kCubeWX - kBorder, kCubeWY - kTitle - kBorder, kKW + 2 * kBorder, kKW + kTitle + 2 * kBorder,
           kFrameRgb);
  e.Colour(va, gN.pitch, kCubeWX, kCubeWY - kTitle, kKW, kTitle, kCubeTitle);
#if defined(KRAKEN_GB7_HOLIDAY)
  e.Copy(va, gN.pitch, kCubeWX, kCubeWY - kTitle, gCapW[kCapTree], kTitle, VaT(), kTPitch, gCapX[kCapTree], kConH);  // the caption
#endif
  e.Copy(va, gN.pitch, kCubeWX, kCubeWY, kKW, kKW, VaK(), kKPitch, 0, 0);
  e.Flush(kScratchWinOff, 0, false);
  e.Colour(VaK(), kKPitch, 0, 0, kKW, kKW, kCubeBg);
#endif
  if (kCon) {
    e.Colour(va, gN.pitch, kConX - kBorder, kConY - kTitle - kBorder, kConW + 2 * kBorder,
             kConH + kTitle + 2 * kBorder, kFrameRgb);
    e.Colour(va, gN.pitch, kConX, kConY - kTitle, kConW, kTitle, kConTitle);
#if defined(KRAKEN_GB7_HOLIDAY)
    e.Copy(va, gN.pitch, kConX, kConY - kTitle, gCapW[kCapCon], kTitle, VaT(), kTPitch, gCapX[kCapCon], kConH);
#endif
    e.Copy(va, gN.pitch, kConX, kConY, kConW, kConH, VaT(), kTPitch, 0, 0);
  }
#if defined(KRAKEN_GB7_STATS)
  e.Colour(va, gN.pitch, kStatsX - kBorder, kStatsY - kTitle - kBorder, kStatsW + 2 * kBorder,
           kStatsH + kTitle + 2 * kBorder, kFrameRgb);
  e.Colour(va, gN.pitch, kStatsX, kStatsY - kTitle, kStatsW, kTitle, kStatsTitle);
#if defined(KRAKEN_GB7_HOLIDAY)
  e.Copy(va, gN.pitch, kStatsX, kStatsY - kTitle, gCapW[kCapStats], kTitle, VaT(), kTPitch, gCapX[kCapStats], kConH);
#endif
  e.Copy(va, gN.pitch, kStatsX, kStatsY, kStatsW, kStatsH, VaG(), kGPitch, 0, 0);
#endif
}

// What the scene shows at (x, y), from the same tables.
uint32_t Expect(uint32_t x, uint32_t y) {
#if defined(KRAKEN_GB7_STATS)
  if (x + kBorder >= kStatsX && x < kStatsX + kStatsW + kBorder && y + kTitle + kBorder >= kStatsY &&
      y < kStatsY + kStatsH + kBorder) {  // the stats window, on top: its current (printed) text
    if (x >= kStatsX && x < kStatsX + kStatsW && y >= kStatsY && y < kStatsY + kStatsH)
      return StatsPixel(x - kStatsX, y - kStatsY);
    if (x >= kStatsX && x < kStatsX + kStatsW && y + kTitle >= kStatsY && y < kStatsY)
      return KRAKEN_HOL(CapExpect(kCapStats, x - kStatsX, y + kTitle - kStatsY), kStatsTitle);
    return kFrameRgb;
  }
#endif
  if (kCon && x + kBorder >= kConX && x < kConX + kConW + kBorder && y + kTitle + kBorder >= kConY &&
      y < kConY + kConH + kBorder) {
    if (x >= kConX && x < kConX + kConW && y >= kConY && y < kConY + kConH) return ConPixel(x - kConX, y - kConY);
    if (x >= kConX && x < kConX + kConW && y + kTitle >= kConY && y < kConY)
      return KRAKEN_HOL(CapExpect(kCapCon, x - kConX, y + kTitle - kConY), kConTitle);
    return kFrameRgb;
  }
#if KRAKEN_BOARD_GFX_WIN == 3
  if (x + kBorder >= kCubeWX && x < kCubeWX + kKW + kBorder && y + kTitle + kBorder >= kCubeWY &&
      y < kCubeWY + kKW + kBorder) {
    if (x >= kCubeWX && x < kCubeWX + kKW && y >= kCubeWY && y < kCubeWY + kKW) return gCube.frames == 0 ? kCubeBg : kAny;
#if defined(KRAKEN_GB7_HOLIDAY)
    if (x >= kCubeWX && x < kCubeWX + kKW && y + kTitle >= kCubeWY && y < kCubeWY)
      return CapExpect(kCapTree, x - kCubeWX, y + kTitle - kCubeWY);
#else
    if (x >= kCubeWX && x < kCubeWX + kKW && y + kTitle >= kCubeWY && y < kCubeWY) return kCubeTitle;
#endif
    return kFrameRgb;
  }
#endif
  for (uint32_t j = 3; j-- > 0;) {
    uint32_t i = gN.z[j];
    const WinDef& d = kWin[i];
    uint32_t wx = gN.x[i], wy = gN.y[i];
    if (x + kBorder < wx || x >= wx + d.cw + kBorder || y + kTitle + kBorder < wy || y >= wy + d.ch + kBorder) continue;
    if (x >= wx && x < wx + d.cw && y >= wy && y < wy + d.ch) return Stripe(i, y - wy + gN.scroll[i]);
    if (x >= wx && x < wx + d.cw && y + kTitle >= wy && y < wy)
      return KRAKEN_HOL(CapExpect(kCapWin0 + i, x - wx, y + kTitle - wy), d.title);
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
#if KRAKEN_BOARD_GFX_WIN == 3
    if (Expect(x, y) == kAny) return;  // the cube's client: CubeProbe's
#endif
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
#if defined(KRAKEN_GB7_STATS)
  StatsSay("");  // the text the stats probes expect: every cell at glyph rows 5 and 10, column 3
  for (uint32_t r = 0; r < kStatsRows; ++r)
    for (uint32_t col = 0; col < kStatsCols; ++col)
      for (uint32_t gy = 5; gy <= 10; gy += 5) one(kStatsX + col * 8 + 3, kStatsY + r * 16 + gy);
#endif
#if defined(KRAKEN_GB7_HOLIDAY)
  // Every caption: every third column of its strip at glyph rows 5 and 10
  // (where a window is covered, Expect gives what covers it).
  auto cap = [&](uint32_t j, uint32_t wx, uint32_t wy) {
    for (uint32_t x = 0; x < gCapW[j]; x += 3)
      for (uint32_t gy = 5; gy <= 10; gy += 5) one(wx + x, wy - kTitle + kCapTop + gy);
  };
  cap(kCapTree, kCubeWX, kCubeWY);
  cap(kCapCon, kConX, kConY);
  for (uint32_t i = 0; i < 3; ++i) cap(kCapWin0 + i, gN.x[i], gN.y[i]);
#if defined(KRAKEN_GB7_STATS)
  cap(kCapStats, kStatsX, kStatsY);
#endif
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
#if defined(KRAKEN_GB7_STATS)
  StatsUpdate();  // and G
#endif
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

#if KRAKEN_BOARD_GFX_WIN == 3
// The cube's probes in buffer k (the frame of the last CubeProject): K's
// four corners (2 pixels in) the background, each probed face's centroid
// its colour. They check the raster against the image's own vertices, not
// the rotation (the replay does that; GB7_TEST=8 shows it).
void CubeProbe(const char* phase, uint32_t k) {
  uint32_t ok = 0, n = 0, bad_x = 0, bad_y = 0, bad_got = 0, bad_want = 0;
  auto one = [&](uint32_t x, uint32_t y, uint32_t want) {
    uint32_t got = Pixel(k, kCubeWX + x, kCubeWY + y);
    ++n;
    if (got == want) {
      ++ok;
    } else if (bad_got == 0 && bad_want == 0) {
      bad_x = x, bad_y = y, bad_got = got, bad_want = want | 0x1000000u;
    }
  };
  for (uint32_t c = 0; c < 4; ++c) one(c & 1 ? kKW - 3 : 2, c & 2 ? kKW - 3 : 2, kCubeBg);
  for (uint32_t f = 0; f < 6; ++f)
    if (gCube.pmask >> f & 1) one(gCube.cx[f], gCube.cy[f], kCubeRgb[f]);
  gCube.probes += n;
  gCube.probes_ok += ok;
  Say("gb7: ");
  Say(phase);
  Say(ok == n ? " cube probes PASS" : " cube probes FAIL");
  SayHex(" (hex) ", ok, "");
  SayHex(" of ", n, "");
  SayHex(", faces probed ", gCube.pmask, "");
  if (ok != n) {
    SayHex("; first at ", bad_x, "");
    SayHex(",", bad_y, "");
    SayHex(" got ", bad_got, "");
    SayHex(" want ", bad_want & 0xFFFFFFu, "");
  }
  Say("\n");
}

#if defined(KRAKEN_GB7_HOLIDAY)
// SYS2_HOLIDAY (GB7_HOLIDAY=1): a Christmas tree in the cube window instead
// of the cube. Its triangles are built once (integer, pixels of K, y up):
// a brown trunk (a frustum), three green cones stacked, two red spheres
// (icosahedra) and a gold five-pointed star (one face, always turned to the
// viewer), each
// triangle's corners counter-clockwise seen from outside (as the cube's
// faces) and its unit normal (14 fraction bits). Each frame the CPU turns
// them about the vertical axis (yaw), tilts them (pitch: seen from a little
// above), projects them orthographically into K as the cube's corners, keeps
// those clockwise on the screen (the hardware's cull agrees), lights each
// (Lambert, 0.45 + 0.55 max(0, n.l)) and writes them in drawing order. No
// depth buffer: the order is by object, back to front for this view from
// above: the trunk, then each green cone from the bottom up (an upper cone
// covers the one below where they overlap, and a cone's own front faces do
// not overlap), each sphere just before its cone when it is behind the
// tree's axis and just after when in front, and the star last.
constexpr uint32_t kTreeSeg = 12;  // a cone's segments
constexpr uint32_t kTreeTris = 2 * kTreeSeg + 3 * kTreeSeg + 2 * 20 + 10;
static_assert(kVbCube + 3 * kTreeTris * 20 <= kRVbPages * 4096, "the tree's vertices fit the vertex page");
constexpr uint32_t kTreeN = KRAKEN_GB7_SHORT ? 8 : 0x400;  // frames: two turns (512 yaw steps) at half a step a frame
static_assert(kTreeN < 0x800, "a tree frame's breadcrumb stays in the cube's 0x00D4A8xx-0x00D4AFxx range");
constexpr uint32_t kTreePitch = 246;  // -10 of 256: seen from above
constexpr uint64_t kTreeHoldS = 20;
constexpr uint32_t kBrown = 0x6B4423u, kGreen = 0x1E8C3Cu, kRed = 0xD01010u, kGold = 0xFFD700u;
constexpr int32_t kLight[3] = {-6580, 9212, -11844};  // towards the light, unit (14 bits): upper left, the viewer's side
struct TreeTri {
  int32_t v[3][3], n[3];
  uint32_t rgb;
};
struct TreeDraw {
  int32_t sx[3], sy[3];
  uint32_t rgb;  // lit
};
struct TreeObj {
  uint32_t lo, hi;
};
enum : uint32_t { kObjTrunk, kObjCone1, kObjCone2, kObjCone3, kObjBall1, kObjBall2, kObjStar, kObjN };
TreeTri gTree[kTreeTris];
TreeDraw gTD[kTreeTris];
TreeObj gObj[kObjN];
uint32_t gTreeN, gTDn, gTreeClip;
constexpr int32_t kBall[2][3] = {{61, -80, 61}, {-49, -15, -49}};  // at cones 1 and 2's rims, outside their surfaces

uint64_t Isqrt(uint64_t v) {
  uint64_t r = 0, b = uint64_t{1} << 62;
  while (b > v) b >>= 2;
  while (b != 0) {
    if (v >= r + b) {
      v -= r + b;
      r = (r >> 1) + b;
    } else {
      r >>= 1;
    }
    b >>= 2;
  }
  return r;
}
// Triangle a, b, c of a solid with centre (cx, cy, cz): b and c swapped when
// the normal points inwards.
void TreeAdd(const int32_t* a, const int32_t* b, const int32_t* c, int32_t cx, int32_t cy, int32_t cz, uint32_t rgb) {
  if (gTreeN == kTreeTris) PANIC("gb7: the tree has more triangles than its table");
  int64_t ux = b[0] - a[0], uy = b[1] - a[1], uz = b[2] - a[2], wx = c[0] - a[0], wy = c[1] - a[1], wz = c[2] - a[2];
  int64_t nx = uy * wz - uz * wy, ny = uz * wx - ux * wz, nz = ux * wy - uy * wx;
  int64_t gx = int64_t{a[0]} + b[0] + c[0] - 3 * cx, gy = int64_t{a[1]} + b[1] + c[1] - 3 * cy,
          gz = int64_t{a[2]} + b[2] + c[2] - 3 * cz;
  bool flip = nx * gx + ny * gy + nz * gz < 0;
  int64_t len = static_cast<int64_t>(Isqrt(static_cast<uint64_t>(nx * nx + ny * ny + nz * nz)));
  if (len == 0) return;
  TreeTri& t = gTree[gTreeN++];
  for (uint32_t k = 0; k < 3; ++k) {
    t.v[0][k] = a[k];
    t.v[1][k] = flip ? c[k] : b[k];
    t.v[2][k] = flip ? b[k] : c[k];
  }
  int64_t sg = flip ? -1 : 1;
  t.n[0] = static_cast<int32_t>(sg * nx * 16384 / len);
  t.n[1] = static_cast<int32_t>(sg * ny * 16384 / len);
  t.n[2] = static_cast<int32_t>(sg * nz * 16384 / len);
  t.rgb = rgb;
}
void TreeRing(int32_t* p, uint32_t k, int32_t r, int32_t y) {
  uint32_t a = ((k % kTreeSeg) * 256 + kTreeSeg / 2) / kTreeSeg;
  p[0] = (r * SinQ(a + 64) + 8192) >> 14;
  p[1] = y;
  p[2] = (r * SinQ(a) + 8192) >> 14;
}
// A cone (r1 = 0) or a frustum's side, base at y0, top at y1.
void TreeCone(int32_t y0, int32_t r0, int32_t y1, int32_t r1, uint32_t rgb) {
  int32_t cy = (y0 + y1) / 2;
  for (uint32_t k = 0; k < kTreeSeg; ++k) {
    int32_t b0[3], b1[3], t0[3], t1[3];
    TreeRing(b0, k, r0, y0);
    TreeRing(b1, k + 1, r0, y0);
    TreeRing(t0, k, r1, y1);
    TreeRing(t1, k + 1, r1, y1);
    TreeAdd(b0, b1, t0, 0, cy, 0, rgb);
    if (r1 != 0) TreeAdd(b1, t1, t0, 0, cy, 0, rgb);
  }
}
// An icosahedron of radius about 18 at c.
constexpr int8_t kIco[12][3] = {{-10, 15, 0}, {10, 15, 0},  {-10, -15, 0}, {10, -15, 0}, {0, -10, 15},  {0, 10, 15},
                                {0, -10, -15}, {0, 10, -15}, {15, 0, -10},  {15, 0, 10},  {-15, 0, -10}, {-15, 0, 10}};
constexpr uint8_t kIcoF[20][3] = {{0, 11, 5}, {0, 5, 1},  {0, 1, 7},   {0, 7, 10}, {0, 10, 11}, {1, 5, 9}, {5, 11, 4},
                                  {11, 10, 2}, {10, 7, 6}, {7, 1, 8},  {3, 9, 4},  {3, 4, 2},  {3, 2, 6}, {3, 6, 8},
                                  {3, 8, 9},  {4, 9, 5},  {2, 4, 11}, {6, 2, 10}, {8, 6, 7},  {9, 8, 1}};
void TreeBall(const int32_t* c) {
  for (const auto& f : kIcoF) {
    int32_t p[3][3];
    for (uint32_t i = 0; i < 3; ++i)
      for (uint32_t k = 0; k < 3; ++k) p[i][k] = kIco[f[i]][k] + c[k];
    TreeAdd(p[0], p[1], p[2], c[0], c[1], c[2], kRed);
  }
}
// The star: five points (radius ro, inner radius ri) at height y, its
// centre at z = -h before them, ten triangles: only its front, which
// TreeProject does not turn (a billboard: the star always faces the viewer).
void TreeStarPoint(int32_t* p, uint32_t j, int32_t ro, int32_t ri, int32_t y, int32_t z) {
  uint32_t a = ((j % 10) * 256 + 5) / 10 + 64;  // the first point up
  int32_t r = j % 2 == 0 ? ro : ri;
  p[0] = (r * SinQ(a + 64) + 8192) >> 14;
  p[1] = y + ((r * SinQ(a) + 8192) >> 14);
  p[2] = z;
}
void TreeStar(int32_t y, int32_t ro, int32_t ri, int32_t h) {
  int32_t c[3] = {0, y, -h};
  for (uint32_t j = 0; j < 10; ++j) {
    int32_t p0[3], p1[3];
    TreeStarPoint(p0, j, ro, ri, y, -h);
    TreeStarPoint(p1, j + 1, ro, ri, y, -h);
    TreeAdd(c, p0, p1, 0, y, 0, kGold);
  }
}
void TreeBuild() {
  if (gTreeN != 0) return;
  gObj[kObjTrunk].lo = gTreeN;
  TreeCone(-150, 22, -110, 18, kBrown);
  gObj[kObjTrunk].hi = gObj[kObjCone1].lo = gTreeN;
  TreeCone(-118, 110, 0, 0, kGreen);
  gObj[kObjCone1].hi = gObj[kObjCone2].lo = gTreeN;
  TreeCone(-50, 88, 62, 0, kGreen);
  gObj[kObjCone2].hi = gObj[kObjCone3].lo = gTreeN;
  TreeCone(10, 64, 118, 0, kGreen);
  gObj[kObjCone3].hi = gObj[kObjBall1].lo = gTreeN;
  TreeBall(kBall[0]);
  gObj[kObjBall1].hi = gObj[kObjBall2].lo = gTreeN;
  TreeBall(kBall[1]);
  gObj[kObjBall2].hi = gObj[kObjStar].lo = gTreeN;
  TreeStar(140, 20, 8, 3);
  gObj[kObjStar].hi = gTreeN;
  SayHex("gb7: tree: triangles ", gTreeN, "");
  SayHex(" of ", kTreeTris, "");
  SayHex(", vertex page bytes ", kVbCube + 3 * gTreeN * 20);
}
// The frame at (yaw, pitch): the visible triangles, lit, in drawing order.
void TreeProject(uint32_t yaw, uint32_t pitch) {
  int64_t cy = SinQ(yaw + 64), sy = SinQ(yaw), cp = SinQ(pitch + 64), sp = SinQ(pitch);
  auto front = [&](uint32_t b) { return cy * kBall[b][2] - sy * kBall[b][0] < 0; };  // nearer than the axis
  uint32_t order[kObjN], m = 0;
  order[m++] = kObjTrunk;
  if (!front(0)) order[m++] = kObjBall1;
  order[m++] = kObjCone1;
  if (front(0)) order[m++] = kObjBall1;
  if (!front(1)) order[m++] = kObjBall2;
  order[m++] = kObjCone2;
  if (front(1)) order[m++] = kObjBall2;
  order[m++] = kObjCone3;
  order[m++] = kObjStar;
  gTDn = 0;
  for (uint32_t o = 0; o < m; ++o) {
    bool bb = order[o] == kObjStar;  // the billboard: not turned
    int64_t oc = bb ? 16384 : cy, os = bb ? 0 : sy;
    for (uint32_t i = gObj[order[o]].lo; i < gObj[order[o]].hi; ++i) {
      const TreeTri& t = gTree[i];
      TreeDraw& d = gTD[gTDn];
      bool in = true;
      for (uint32_t v = 0; v < 3; ++v) {
        int64_t x = t.v[v][0], y = t.v[v][1], z = t.v[v][2];
        int64_t x1 = (oc * x + os * z) >> 14, z1 = (oc * z - os * x) >> 14;
        int64_t y2 = (cp * y - sp * z1) >> 14;
        d.sx[v] = static_cast<int32_t>(int64_t{kKW / 2} + x1);
        d.sy[v] = static_cast<int32_t>(int64_t{kKW / 2} - y2);
        in = in && d.sx[v] >= 0 && d.sx[v] < int32_t{kKW} && d.sy[v] >= 0 && d.sy[v] < int32_t{kKW};
      }
      int64_t s2 = int64_t{d.sx[1] - d.sx[0]} * (d.sy[2] - d.sy[0]) - int64_t{d.sy[1] - d.sy[0]} * (d.sx[2] - d.sx[0]);
      if (s2 <= 0) continue;  // facing away (or edge on)
      if (!in) {
        ++gTreeClip;
        continue;
      }
      int64_t nx = t.n[0], ny = t.n[1], nz = t.n[2];
      int64_t nx1 = (oc * nx + os * nz) >> 14, nz1 = (oc * nz - os * nx) >> 14;
      int64_t ny2 = (cp * ny - sp * nz1) >> 14, nz2 = (sp * ny + cp * nz1) >> 14;
      int64_t dot = (nx1 * kLight[0] + ny2 * kLight[1] + nz2 * kLight[2]) >> 14;
      uint32_t shade = 7373 + (dot > 0 ? static_cast<uint32_t>(9011 * dot >> 14) : 0);
      uint32_t r = (t.rgb >> 16 & 0xFF) * shade >> 14, g = (t.rgb >> 8 & 0xFF) * shade >> 14, b = (t.rgb & 0xFF) * shade >> 14;
      d.rgb = r << 16 | g << 8 | b;
      ++gTDn;
    }
  }
}
// c / 255 as an IEEE single (integer only): what the render target's UNORM8 rounds back to c.
uint32_t Unorm8Float(uint32_t c) {
  if (c == 0) return 0;
  if (c >= 255) return kOne;
  uint32_t k = 1;
  while ((c << k) < 255) ++k;
  uint64_t m = (uint64_t{c} << (23 + k)) / 255;  // in [2^23, 2^24)
  return (127 - k) << 23 | static_cast<uint32_t>(m - (uint64_t{1} << 23));
}
void TreeVertices() {
  uint32_t* c = gR.vb + kVbCube / 4;
  uint32_t n = 0;
  for (uint32_t i = 0; i < gTDn; ++i) {
    const TreeDraw& t = gTD[i];
    uint32_t r = Unorm8Float(t.rgb >> 16 & 0xFF), g = Unorm8Float(t.rgb >> 8 & 0xFF), b = Unorm8Float(t.rgb & 0xFF);
    for (uint32_t v = 0; v < 3; ++v, ++n) {
      c[5 * n] = static_cast<uint32_t>(t.sy[v]) << 16 | static_cast<uint32_t>(t.sx[v]);
      c[5 * n + 1] = r;
      c[5 * n + 2] = g;
      c[5 * n + 3] = b;
      c[5 * n + 4] = kOne;
    }
  }
  gCubeVerts = 3 * gTDn;
  Put(gR.base + kRVb, gR.vb, 0, kRVbPages);
}
void TreeSay(uint32_t f, uint32_t yaw) {
  SayHex("gb7: tree frame ", f, "");
  SayHex(" yaw ", yaw & 255, "");
  SayHex(" triangles drawn ", gTDn, "");
  SayHex(" clipped ", gTreeClip);
}
// Edge e of drawn triangle t at (x, y): > 0 on the triangle's side.
int64_t TreeEdge(const TreeDraw& t, uint32_t e, int64_t x, int64_t y) {
  uint32_t f = (e + 1) % 3;
  return int64_t{t.sx[f] - t.sx[e]} * (y - t.sy[e]) - int64_t{t.sy[f] - t.sy[e]} * (x - t.sx[e]);
}
int64_t TreeLen2(const TreeDraw& t, uint32_t e) {
  uint32_t f = (e + 1) % 3;
  int64_t dx = t.sx[f] - t.sx[e], dy = t.sy[f] - t.sy[e];
  return dx * dx + dy * dy;
}
// (x, y) 2 pixels or more inside t (in) or outside one of its edges (!in).
bool TreeClear(const TreeDraw& t, int64_t x, int64_t y, bool in) {
  for (uint32_t e = 0; e < 3; ++e) {
    int64_t c = TreeEdge(t, e, x, y);
    bool far = c * c >= 4 * TreeLen2(t, e);
    if (in && (c <= 0 || !far)) return false;
    if (!in && c < 0 && far) return true;
  }
  return in;
}
// The tree's probes in buffer k (the frame of the last TreeProject): K's
// four corners (2 pixels in) the background; then, from the last drawn
// back, up to 8 triangles of 128 pixels or more whose centroid is 2 pixels
// inside them and 2 pixels clear of every triangle drawn after them: their
// lit colour.
void TreeProbe(const char* phase, uint32_t k) {
  uint32_t ok = 0, n = 0, bad_x = 0, bad_y = 0, bad_got = 0, bad_want = 0, tris = 0;
  auto one = [&](uint32_t x, uint32_t y, uint32_t want) {
    uint32_t got = Pixel(k, kCubeWX + x, kCubeWY + y);
    ++n;
    if (got == want) {
      ++ok;
    } else if (bad_got == 0 && bad_want == 0) {
      bad_x = x, bad_y = y, bad_got = got, bad_want = want | 0x1000000u;
    }
  };
  for (uint32_t c = 0; c < 4; ++c) one(c & 1 ? kKW - 3 : 2, c & 2 ? kKW - 3 : 2, kCubeBg);
  for (uint32_t i = gTDn; i-- > 0 && tris < 8;) {
    const TreeDraw& t = gTD[i];
    if (TreeEdge(t, 0, t.sx[2], t.sy[2]) < 256) continue;
    int64_t cx = (int64_t{t.sx[0]} + t.sx[1] + t.sx[2]) / 3, cy = (int64_t{t.sy[0]} + t.sy[1] + t.sy[2]) / 3;
    if (!TreeClear(t, cx, cy, true)) continue;
    bool clear = true;
    for (uint32_t j = i + 1; j < gTDn && clear; ++j) clear = TreeClear(gTD[j], cx, cy, false);
    if (!clear) continue;
    one(static_cast<uint32_t>(cx), static_cast<uint32_t>(cy), t.rgb);
    ++tris;
  }
  gCube.probes += n;
  gCube.probes_ok += ok;
  Say("gb7: ");
  Say(phase);
  Say(ok == n ? " tree probes PASS" : " tree probes FAIL");
  SayHex(" (hex) ", ok, "");
  SayHex(" of ", n, "");
  SayHex(", triangles probed ", tris, "");
  if (ok != n) {
    SayHex("; first at ", bad_x, "");
    SayHex(",", bad_y, "");
    SayHex(" got ", bad_got, "");
    SayHex(" want ", bad_want & 0xFFFFFFu, "");
  }
  Say("\n");
}
// HolKnobs: the HOLIDAY decider knobs (test code; images without them are
// byte-equal: they are coded below the file's last PANIC, whose message
// carries its line, except the one-line GB7_HOL_FLUSH2 hook in CubeRcs).
// GB7_HOL_FLUSH2=1: each tree frame's render submission ends with a
// first breadcrumb (scratch), the same full flush again, then the frame's
// breadcrumb, which the CPU waits for before the copy engine is given the
// frame. build.sh defines KRAKEN_GB7_HOL_FLUSH2 (0 or 1) in every window build.
// CubeRcs draws only tree frames in a HOLIDAY image (CubeScript hands over
// to TreeScript), and the knob needs GB7_HOLIDAY=1, so only tree frames
// get the second flush.
static_assert(KRAKEN_GB7_HOL_FLUSH2 == 0 || KRAKEN_GB7_HOL_FLUSH2 == 1, "GB7_HOL_FLUSH2: 0 or 1");
#if defined(KRAKEN_GB7_HOL_HOLD)
// GB7_HOL_HOLD=3: each yaw held for three frames, not two, so the
// buffer a frame is drawn into (f & 1) no longer coincides with the first
// frame of a yaw. Two turns are then 0x600 frames; QEMU's short form draws
// 9 frames, three yaws 32 apart.
static_assert(KRAKEN_GB7_HOL_HOLD == 3, "GB7_HOL_HOLD: 3 only");
constexpr uint32_t kTreeRun = KRAKEN_GB7_SHORT ? 9 : 0x600;
uint32_t TreeYaw(uint32_t s) { return KRAKEN_GB7_SHORT ? 32 * (s / 3) : s / 3; }
#else
constexpr uint32_t kTreeRun = kTreeN;
uint32_t TreeYaw(uint32_t s) { return KRAKEN_GB7_SHORT ? 32 * s : s / 2; }
#endif
static_assert(kTreeRun < 0x800, "a tree frame's breadcrumb stays in the cube's 0x00D4A8xx-0x00D4AFxx range");
#if defined(KRAKEN_GB7_HOL_KPROBE)
// GB7_HOL_KPROBE=1 (HOLIDAY decider KP, test code): where the next4 board
// run showed a dark-red patch (the far ball through the middle cone, about
// K (181, 200), near yaw 85 of each turn), count the ball-red pixels in a box
// of K twice for each frame of the yaws around it: in K itself, read by the
// CPU after the render breadcrumb and before the copy engine copies K into
// the frame (through GGTT entries of K's own, taken here: K is otherwise
// mapped only in the PPGTTs), and in the frame's buffer after its flip
// (Pixel). A frame's line is printed only when either count is non-zero.
// GB7_HOL_KPROBE=2 (its mutant): the CPU paints a red square into K at the
// box's centre before the K read, so both counts must be non-zero.
// The box is 32x16 (0x200 UC reads of K per probed frame) to keep the
// delay it adds between the render breadcrumb and the copy small; the
// summary says the vblanks missed over the probed frames so a sheet can
// read any shift. Its GGTT run is taken below D's, and D's lies below G's
// (StatsAperture) when GB7_STATS=1: FreeGgttRun's run ends at or below
// `below`, so the runs are disjoint.
static_assert(KRAKEN_GB7_HOL_KPROBE == 1 || KRAKEN_GB7_HOL_KPROBE == 2, "GB7_HOL_KPROBE: 1 or 2");
constexpr uint32_t kKpX = 165, kKpY = 192, kKpW = 32, kKpH = 16;  // the box in K, centred on (181, 200)
constexpr uint32_t kKpYaw0 = 72, kKpYaw1 = 100;  // yaws probed (each turn)
struct KProbe {
  uint64_t gg;  // K's GGTT run; 0: none (the probe is skipped, said)
  uint32_t frames, k_red, shown_red, max_k, max_shown, missed;
};
KProbe gKp;
// A lit ball's colour: red at least 0x40, green and blue under 0x20 (the
// balls' kRed lit 0.45-1.0; no other object's lit colour qualifies).
bool KpRed(uint32_t c) { return (c >> 16 & 0xFF) >= 0x40 && (c >> 8 & 0xFF) < 0x20 && (c & 0xFF) < 0x20; }
uint64_t KpAt(uint32_t x, uint32_t y) { return gFlip.aperture + (gKp.gg << 12) + uint64_t{y} * kKPitch + 4 * x; }
void KpTake() {
  gKp.gg = FreeGgttRun(kKPages, gN.dg);  // below D's run
  if (gKp.gg == 0) {
    Say("gb7: kprobe: no free GGTT entries for K: the probe is skipped\n");
    return;
  }
  for (uint64_t i = 0; i < kKPages; ++i) SetPte(gKp.gg + i, gN.k.At(i) | 1);
  FlushGgtt();
  SayHex("gb7: kprobe: K at GGTT entry ", gKp.gg, "");
  SayHex(", box ", kKpX, "");
  SayHex(",", kKpY, "");
  SayHex(" size ", kKpW, "");
  SayHex("x", kKpH, "");
  SayHex(", yaws ", kKpYaw0, "");
  SayHex("-", kKpYaw1, KRAKEN_GB7_HOL_KPROBE == 2 ? ", MUTANT: a red square painted into K\n" : "\n");
}
void KpEnd() {
  if (gKp.gg == 0) return;
  for (uint64_t i = 0; i < kKPages; ++i) SetPte(gKp.gg + i, 0);
  FlushGgtt();
  uint64_t left = 0;
  for (uint64_t i = 0; i < kKPages; ++i) left += PteAt(gKp.gg + i) & 1;
  SayHex("gb7: kprobe: K's GGTT entries cleared ", kKPages - left, "");
  SayHex(" of ", kKPages);
}
bool KpYaw(uint32_t yaw) { return (yaw & 255) >= kKpYaw0 && (yaw & 255) <= kKpYaw1; }
// After the render breadcrumb, before the frame's copy: K's box.
uint32_t KpK() {
  if (KRAKEN_GB7_HOL_KPROBE == 2) {
    for (uint32_t y = kKpY + kKpH / 2 - 4; y < kKpY + kKpH / 2 + 4; ++y)
      for (uint32_t x = kKpX + kKpW / 2 - 4; x < kKpX + kKpW / 2 + 4; ++x) GfxMmioWrite32(KpAt(x, y), kRed);
  }
  uint32_t n = 0;
  for (uint32_t y = kKpY; y < kKpY + kKpH; ++y)
    for (uint32_t x = kKpX; x < kKpX + kKpW; ++x) n += KpRed(GfxMmioRead32(KpAt(x, y)) & 0xFFFFFFu);
  return n;
}
// After the frame's flip: the same box in buffer k.
uint32_t KpShown(uint32_t k) {
  uint32_t n = 0;
  for (uint32_t y = kKpY; y < kKpY + kKpH; ++y)
    for (uint32_t x = kKpX; x < kKpX + kKpW; ++x) n += KpRed(Pixel(k, kCubeWX + x, kCubeWY + y));
  return n;
}
void KpFrame(uint32_t f, uint32_t yaw, uint32_t nk, uint32_t ns, uint32_t missed) {
  ++gKp.frames;
  gKp.missed += missed;
  gKp.k_red += nk != 0;
  gKp.shown_red += ns != 0;
  if (nk > gKp.max_k) gKp.max_k = nk;
  if (ns > gKp.max_shown) gKp.max_shown = ns;
  if (nk == 0 && ns == 0) return;
  SayHex("gb7: kprobe frame ", f, "");
  SayHex(" yaw ", yaw & 255, "");
  SayHex(" K red ", nk, "");
  SayHex(" shown red ", ns);
}
void KpSummary() {
  if (gKp.gg == 0) return;
  SayHex("gb7: kprobe summary (hex): frames probed ", gKp.frames, "");
  SayHex(", with K red ", gKp.k_red, "");
  SayHex(", with shown red ", gKp.shown_red, "");
  SayHex(", most K red ", gKp.max_k, "");
  SayHex(", most shown red ", gKp.max_shown, "");
  SayHex(", missed vblanks over the probed frames ", gKp.missed);
}
#endif
// Step 5 (SYS2_HOLIDAY): the tree turned, each frame drawn by the render
// engine, then composed and flipped; tree probes every 64th frame (every
// frame in QEMU's short form) and at the hold.
bool TreeScript(Cmd& e) {
  TreeBuild();
  uint32_t vb0 = gN.missed;
  bool ok = true;
#if defined(KRAKEN_GB7_HOL_KPROBE)
  KpTake();
#endif
  for (uint32_t s = 0; ok && s < kTreeRun; ++s) {
    uint32_t yaw = TreeYaw(s);
    TreeProject(yaw, kTreePitch);
    if (KRAKEN_GB7_SHORT || s % 32 == 0 || s + 1 == kTreeRun) TreeSay(gCube.frames, yaw);
    TreeVertices();
    if (!CubeRcs(gCube.frames)) {
      ok = false;
      break;
    }
#if defined(KRAKEN_GB7_HOL_KPROBE)
    bool kp = gKp.gg != 0 && KpYaw(yaw);
    uint32_t kp_f = gCube.frames, kp_k = kp ? KpK() : 0, kp_vb = gN.missed;
#endif
    ++gCube.frames;
    Compose(e, Back(gN.frames));
    ok = Frame(e);
#if defined(KRAKEN_GB7_HOL_KPROBE)
    if (ok && kp) KpFrame(kp_f, yaw, kp_k, KpShown(Back(gN.frames - 1)), gN.missed - kp_vb);
#endif
    if (ok && (KRAKEN_GB7_SHORT || s % 64 == 63)) TreeProbe("turn", Back(gN.frames - 1));
  }
  if (gCube.live) CubeOff();
#if defined(KRAKEN_GB7_HOL_KPROBE)
  KpSummary();
  KpEnd();
#endif
  if (!ok) return false;
  SayHex("gb7: step 5 tree turned, frames ", gCube.frames, "");
  SayHex(", missed vblanks ", gN.missed - vb0);
  Probe("step 5", Back(gN.frames - 1));
  TreeProbe("step 5", Back(gN.frames - 1));
  Hold("step 5 tree", kTreeHoldS);
  return true;
}
#endif

// Step 5: the cube spun, then turned by the scripted drag; each frame drawn
// by the render engine, then composed and flipped; cube probes every 4th
// spin frame and at the hold.
bool CubeScript(Cmd& e) {
  if (!CubeSetup()) {
    gCube.skipped = true;
    return true;
  }
#if defined(KRAKEN_GB7_HOLIDAY)
  return TreeScript(e);
#else
  uint32_t vb0 = gN.missed;
  auto frame = [&](uint32_t yaw, uint32_t pitch) {
    CubeProject(yaw, pitch);
    CubeSay(gCube.frames, yaw, pitch);
    CubeVertices();
    if (!CubeRcs(gCube.frames)) return false;
    ++gCube.frames;
    Compose(e, Back(gN.frames));
    return Frame(e);
  };
  bool ok = true;
  for (uint32_t s = 0; ok && s < kSpinN; ++s) {
    ok = frame(kYaw0 + kSpinStep * s, kTilt);
    if (ok && s % 4 == 3) CubeProbe("spin", Back(gN.frames - 1));
  }
  for (uint32_t s = 0; ok && s < kArcN; ++s) ok = frame(kYaw0 + kSpinStep * (kSpinN - 1) + kArcYaw * (s + 1), kTilt + kArcPitch * (s + 1));
  if (gCube.live) CubeOff();
  if (!ok) return false;
  SayHex("gb7: step 5 cube spun and turned, frames ", gCube.frames, "");
  SayHex(", missed vblanks ", gN.missed - vb0);
  Probe("step 5", Back(gN.frames - 1));
  CubeProbe("step 5", Back(gN.frames - 1));
  Hold("step 5 cube", kHold5S);
  return true;
#endif
}

void CubeSummary() {
  Say("gb7: cube summary: ");
  if (gCube.skipped) {
    Say("skipped\n");
    return;
  }
  SayHex("frames (hex) ", gCube.frames, "");
  Say(kOneShot ? ", one submission a frame" : ", one context kept");
  Say(gCube.ctx_on ? ", enabled" : ", NOT enabled");
  Say(gCube.all_crumbs ? ", every breadcrumb" : ", a breadcrumb MISSING");
  SayHex(", probes ", gCube.probes_ok, "");
  SayHex(" of ", gCube.probes, "");
  SayHex(", slowest render frame us ", gCube.max_us, "");
  Say(gCube.all_off ? ", disabled and deregistered\n" : ", disable/deregister not confirmed\n");
}
#endif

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
#if defined(KRAKEN_GB7_HOLIDAY)
  CapInit(kCapTree, kCubeTitle, kKW);
  CapInit(kCapCon, kConTitle, kConW);
  for (uint32_t i = 0; i < 3; ++i) CapInit(kCapWin0 + i, kWin[i].title, kWin[i].cw);
#if defined(KRAKEN_GB7_STATS)
  CapInit(kCapStats, kStatsTitle, kStatsW);
#else
  CapInit(kCapStats, 0, 0);
#endif
  CapRender();
  CapSay();
#endif
  // step 0: the clients, the first frame.
  FillC(e);
#if KRAKEN_BOARD_GFX_WIN == 3
  e.Colour(VaK(), kKPitch, 0, 0, kKW, kKW, kCubeBg);  // K starts clear
#endif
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
#if KRAKEN_BOARD_GFX_WIN == 3
  if (!CubeScript(e)) return false;
#endif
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
  if (gN.w < kWinMinW || gN.h < kWinMinH) {
    SayHex("gb7: the mode is smaller than 1920x1080: the window test is skipped; size ", gFlip.size);
    gN.skipped = true;
    return;
  }
  // The window's pages are in use too, then D and C, then D's entries.
  if (!gW.ram) {
    for (uint64_t i = 0; i < gW.pages; ++i) MarkUsed(((gW.dsm - gFlip.dsm) >> 12) + i);
  }
#if defined(KRAKEN_GB7_STATS)
  gN.dg = FreeGgttRun(gFlip.b_pages, gStatsGg != 0 ? gStatsGg : gW.g);  // board: below G's run (StatsAperture)
#else
  gN.dg = FreeGgttRun(gFlip.b_pages, gW.g);
#endif
  if (gN.dg == 0) {
    Say("gb7: no free GGTT entries for buffer D: the window test is skipped\n");
    gN.skipped = true;
    return;
  }
  if (!TakePages("buffer D", gFlip.b_pages, &gN.d) || !TakePages("surface C", kCPages, &gN.c)) {
    gN.skipped = true;
    return;
  }
#if KRAKEN_BOARD_GFX_WIN == 3
  if (!TakePages("surface K", kKPages, &gN.k)) {
    gN.skipped = true;
    return;
  }
#endif
#if defined(KRAKEN_GB7_STATS)
  if (!StatsTake()) {
    gN.skipped = true;
    return;
  }
#endif
  for (uint64_t i = 0; i < gFlip.b_pages; ++i) SetPte(gN.dg + i, gN.d.At(i) | 1);
  FlushGgtt();
  gN.lrc = WIN_STAGING(2);
  gN.ring = WIN_STAGING(kNRingPages);
  gN.ppgtt = WIN_STAGING(WinPpgttPages(gFlip.b_pages));
  gN.cmd = WIN_STAGING((kFrameMaxDw * 4 + 4095) / 4096);
  if (kCon) gCon.line = WIN_STAGING((uint64_t{kTPitch} * 16 + 4095) / 4096);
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
#if defined(KRAKEN_GB7_STATS)
  StatsEnd();  // G's entries too
#endif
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
#if KRAKEN_BOARD_GFX_WIN == 3
  CubeSummary();
#endif
#if defined(KRAKEN_GB7_STATS)
  StatsSummary();
#endif
}

#if defined(KRAKEN_GB7_STATS)
#include "gfx_stats_x64.inc"  // M-e (GB7_STATS=1): the stats window, after every PANIC above
#endif
