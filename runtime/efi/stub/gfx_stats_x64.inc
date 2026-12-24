/*
 * Kraken EFI stub, x86-64: the stats window (M-e; GB7_STATS=1, build.sh;
 * test code). Included at the end of gfx_win_x64.inc, inside its
 * namespace, after every PANIC there; without the knob it is not compiled
 * and every image is unchanged.
 *
 * Counters only: runtime counters read through accessors that exist in
 * every image (gfx_flip_x64.cc declares them), and the window test's own.
 * No collector numbers: every gfx image is built without DOMAINS, so the
 * collector's counters are absent; the last line says so.
 *
 * The CPU keeps the text (kStatsRows lines of kStatsCols cells) and renders
 * each changed line from the font (DisplayGlyph8x16) into staging, then
 * into surface G (pages of its own, TakePages: frames in QEMU, written in
 * place; a free stolen run on the board, written through GGTT entries of
 * its own (below the window's, D's below them; chosen and mapped WC before
 * interrupts are on, StatsAperture) with WC + SFENCE, cleared at the end as
 * D's are);
 * the copy engine copies G into each frame (Compose). StatsUpdate runs in
 * Frame before the submission, at most once a second by the TSC (every
 * frame with no calibrated TSC); each changed line is printed. At each
 * probe hold all lines are printed and every used cell is probed (glyph
 * rows 5 and 10, column 3) against the printed text (StatsPixel).
 *
 * GB7_TEST=9: each changed line is rendered with its previous text (one
 * update stale), so the drawn text differs from the printed one and the
 * stats probes must fail.
 */

struct Stats {
  char text[kStatsRows][kStatsCols + 1];  // the current (printed) text
  char prev[kStatsRows][kStatsCols + 1];  // the text before the last update
  uint32_t* line;  // WB staging: one text line of pixels
  uint64_t last;   // TSC of the last update; 0 before the first
  uint32_t updates, rendered;
  uint64_t frames_shown;  // the frames line's value at the last update
  bool frames_back;       // the frames line went backwards (never expected)
};
Stats gStats;

#if defined(KRAKEN_GB_FORCE_DSM) && KRAKEN_GB_FORCE_DSM
// GB_FORCE_DSM=1 (QEMU rows only): as the window's bulk writes (gfx_guc_x64.inc,
// WinWcCopy), G's rows go to its pages when they are identity-mapped
// write-back, except row 0 (the title, probed in every frame G is copied
// into), which keeps the aperture path covered.
bool gStatsPhys;
#define KRAKEN_STATS_FDSM_PHYS(r) (gStatsPhys && (r) != 0)
#else
#define KRAKEN_STATS_FDSM_PHYS(r) false
#endif
// The board (gW.ram false): G's GGTT run, the highest free one below the
// window's, chosen and its aperture range mapped WC in the GuC run right
// after Carve, while interrupts are still off (MapWriteCombining refuses
// otherwise; WinRun runs with them on). Its entries stay as they are until
// StatsTake; D's run is then taken below it. gStatsGg 0: none (StatsTake
// says so and the window test is skipped). QEMU (RAM): nothing.
void StatsAperture() {
  if (gW.ram) return;
  gStatsGg = FreeGgttRun(kGPages, gW.g);
  if (gStatsGg != 0) MapWriteCombining(gFlip.aperture + (gStatsGg << 12), kGPages << 12);
}

// G's pages and, on the board, its GGTT entries (StatsAperture's run, above
// D's). False: the window test is skipped (said).
// Its line staging from a frame too (WB; the bump has no room for it in QEMU).
bool StatsTake() {
  if (!TakePages("surface G", kGPages, &gStatsG)) return false;
  uint64_t line = FrameAlloc();
  if (line == 0) {
    Say("gb7: no free frame for the stats window's staging: the window test is skipped\n");
    return false;
  }
  gStats.line = reinterpret_cast<uint32_t*>(line);
  if (!gW.ram) {
    if (gStatsGg == 0) {
      Say("gb7: no free GGTT entries for surface G: the window test is skipped\n");
      return false;
    }
    for (uint64_t i = 0; i < kGPages; ++i) {
      if (!Reusable(PteAt(gStatsGg + i), gStatsGg + i)) {
        Say("gb7: surface G's GGTT entries are no longer free: the window test is skipped\n");
        gStatsGg = 0;  // StatsEnd leaves them
        return false;
      }
    }
    for (uint64_t i = 0; i < kGPages; ++i) SetPte(gStatsGg + i, gStatsG.At(i) | 1);
    FlushGgtt();
#if defined(KRAKEN_GB_FORCE_DSM) && KRAKEN_GB_FORCE_DSM
    gStatsPhys = gFdsmPhys && IdentityMappedWriteBack(gStatsG.At(0), gStatsG.At(0) + (kGPages << 12));
    Say(gStatsPhys ? "gb7: GB_FORCE_DSM: G's rows to its pages, row 0 through the aperture\n"
                   : "gb7: GB_FORCE_DSM: G's pages are not identity-mapped write-back: every row through the aperture\n");
#endif
  }
  SayHex("gb7: stats window: G pages ", kGPages, "");
  SayHex(gW.ram ? " in frames from " : " stolen memory ", gStatsG.At(0), "");
  SayHex(", GGTT entry ", gStatsGg);
  return true;
}
// The byte where G's row of glyphs r starts, for the CPU's writes.
uint64_t StatsDst(uint32_t r) {
  uint64_t off = uint64_t{r} * 16 * kGPitch;
  return gW.ram || KRAKEN_STATS_FDSM_PHYS(r) ? gStatsG.At(0) + off : gFlip.aperture + (gStatsGg << 12) + off;
}
// At the end (WinEnd, before its GGTT flush): G's entries cleared.
void StatsEnd() {
  if (gStatsGg == 0) return;
  for (uint64_t i = 0; i < kGPages; ++i) SetPte(gStatsGg + i, 0);
  SayHex("gb7: stats window: G's GGTT entries cleared ", kGPages);
}

// t[at..] = v in hex (no prefix, at least one digit); returns the new end.
uint32_t StatsHex(char* t, uint32_t at, uint64_t v) {
  char d[16];
  uint32_t n = 0;
  do {
    d[n++] = "0123456789abcdef"[v & 15];
    v >>= 4;
  } while (v != 0);
  while (n != 0 && at < kStatsCols) t[at++] = d[--n];
  return at;
}
uint32_t StatsStr(char* t, uint32_t at, const char* s) {
  while (*s != 0 && at < kStatsCols) t[at++] = *s++;
  return at;
}

// The pixel of the stats window's client at (x, y), from the current text.
uint32_t StatsGlyphPixel(const char (*text)[kStatsCols + 1], uint32_t x, uint32_t y) {
  char ch = text[y / 16][x / 8];
  if (ch == 0) return kStatsBg;
  const unsigned char* g = DisplayGlyph8x16(static_cast<uint8_t>(ch));
  if (g == nullptr) return kStatsBg;
  return (g[y % 16] >> (7 - x % 8)) & 1 ? kStatsFg : kStatsBg;
}
uint32_t StatsPixel(uint32_t x, uint32_t y) { return StatsGlyphPixel(gStats.text, x, y); }

void StatsSayRow(uint32_t r) {
  SayHex("gb7: stats row ", r, " '");
  Say(gStats.text[r]);
  Say("'\n");
}
void StatsSay(const char*) {
  for (uint32_t r = 0; r < kStatsRows; ++r) StatsSayRow(r);
}

// The lines' text now (hex numbers).
void StatsText(char (*t)[kStatsCols + 1]) {
  for (uint32_t r = 0; r < kStatsRows; ++r)
    for (uint32_t k = 0; k <= kStatsCols; ++k) t[r][k] = 0;
  uint32_t a;
  StatsStr(t[0], 0, "kraken stats (hex, test image)");
  a = StatsStr(t[1], 0, "frames shown ");
  a = StatsHex(t[1], a, gN.frames);
  a = StatsStr(t[1], a, " missed vb ");
  StatsHex(t[1], a, gN.missed);
  a = StatsStr(t[2], 0, "mem frames free ");
  a = StatsHex(t[2], a, FramesFree());
  a = StatsStr(t[2], a, " of ");
  StatsHex(t[2], a, FrameCount());
  a = StatsStr(t[3], 0, "page cache ");
  a = StatsHex(t[3], a, PageCacheCount());
  a = StatsStr(t[3], a, " trims ");
  a = StatsHex(t[3], a, StackTrims());
  a = StatsStr(t[3], a, " pages ");
  StatsHex(t[3], a, StackTrimPages());
  a = StatsStr(t[4], 0, "preempt (this cpu) ");
  a = StatsHex(t[4], a, ThreadPreemptions());
  a = StatsStr(t[4], a, " yields ");
  StatsHex(t[4], a, ThreadYields());
  a = StatsStr(t[5], 0, "heap S ");
  a = StatsHex(t[5], a, HeapSBytes());
  a = StatsStr(t[5], a, " mapped ");
  StatsHex(t[5], a, HeapMappedBytes());
  a = StatsStr(t[6], 0, "keys ");
  a = StatsHex(t[6], a, gCon.keys);
#if defined(KRAKEN_GB7_KEYS) || defined(KRAKEN_GB7_WM_MBOX)
  a = StatsStr(t[6], a, " kdrop ");
  StatsHex(t[6], a, HidMboxKeyDrops());
#else
  StatsStr(t[6], a, " (scripted)");
#endif
  StatsStr(t[7], 0, "gc: not in this image (P4)");
}

bool StatsSame(const char* a, const char* b) {
  for (uint32_t k = 0; k <= kStatsCols; ++k)
    if (a[k] != b[k]) return false;
  return true;
}

// Before a frame's submission: the text again (at most once a second), each
// changed line printed and rendered into G (GB7_TEST=9: its previous text).
void StatsUpdate() {
  uint64_t now = rdtsc();
  if (gStats.last != 0 && gTicksPerSecond != 0 && now - gStats.last < gTicksPerSecond) return;
  gStats.last = now != 0 ? now : 1;
  char t[kStatsRows][kStatsCols + 1];
  StatsText(t);
  if (gStats.updates != 0 && gN.frames < gStats.frames_shown) gStats.frames_back = true;
  gStats.frames_shown = gN.frames;
  bool first = gStats.updates++ == 0;
  for (uint32_t r = 0; r < kStatsRows; ++r) {
    if (!first && StatsSame(t[r], gStats.text[r])) continue;
    for (uint32_t k = 0; k <= kStatsCols; ++k) {
      gStats.prev[r][k] = gStats.text[r][k];
      gStats.text[r][k] = t[r][k];
    }
    StatsSayRow(r);
    const char (*src)[kStatsCols + 1] = KRAKEN_GB7_TEST == 9 ? gStats.prev : gStats.text;  // mutant: one update stale
    for (uint32_t y = 0; y < 16; ++y)
      for (uint32_t x = 0; x < kStatsW; ++x) gStats.line[y * kStatsW + x] = StatsGlyphPixel(src, x, r * 16 + y);
    GfxWcCopySfence(StatsDst(r), reinterpret_cast<uint64_t>(gStats.line),
                    uint64_t{kGPitch} * 16 / 8);
    ++gStats.rendered;
  }
}

void StatsSummary() {
  SayHex("gb7: stats summary (hex): updates ", gStats.updates, "");
  SayHex(", lines rendered ", gStats.rendered, "");
  SayHex(", last frames shown ", gStats.frames_shown, "");
  Say(gStats.frames_back ? ", frames line went BACK\n" : ", frames line never back\n");
}
