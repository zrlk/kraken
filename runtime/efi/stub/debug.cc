/*
 * Kraken EFI stub: debugging aids (see debug.h).
 */
#include "debug.h"

#if defined(__x86_64__)
#include "x64.h"
#include "ord_x64.h"  // CasTry32, OrdLoad32/OrdStore32, SpinRelease32, IrqSaveCli, IrqRestore: the console hold
#endif

#if defined(__x86_64__)
/* One byte to COM1, as it is. */
static void SerialPutByte(uint8_t b) {
  while ((inb(0x3f8 + 5) & 0x20) == 0) {
  }
  outb(0x3f8, b);
}

/* The console's owner: 0 when free, else the owning CPU's APIC ID plus one.
   Held for a frame and for each DisplayChars call's bytes (the screen's
   glyphs and the port's), with interrupts masked, so that neither a frame
   nor a call's text is split or interleaved with another CPU's. A CPU that
   already owns it (a fault or PANIC while it sends) goes on without
   waiting. Panic takes it and never gives it back (below). */
static uint32_t gSerialOwner = 0;
struct SerialHold {
  bool taken;
  bool interrupts_were_on;
};
/* This CPU's whole APIC ID, as ThisApicId (stub_x64.cc) finds it: CPUID
   leaf 0BH's EDX (32 bits, so x2APIC IDs above 255 do not alias) when leaf
   0BH exists, otherwise CPUID.01H:EBX[31:24]. By CPUID alone, so that it
   works before the per-CPU records exist; which leaf to read is the same on
   every CPU and found once (a race only finds it twice). One CPUID per call
   after the first, as before. */
static uint32_t gSerialIdLeaf = 0;  // 0 not yet found, else 0x1 or 0xB
static uint32_t SerialOwnerId() {
  uint32_t a, b, c, d;
  uint32_t leaf = OrdLoad32(&gSerialIdLeaf);
  if (leaf == 0) {
    leaf = 0x1;
    __cpuid(0, a, b, c, d);
    if (a >= 0xB) {
      __cpuid_count(0xB, 0, a, b, c, d);
      if (b != 0) leaf = 0xB;
    }
    OrdStore32(&gSerialIdLeaf, leaf);
  }
  if (leaf == 0xB) {
    __cpuid_count(0xB, 0, a, b, c, d);
    return d;
  }
  __cpuid(1, a, b, c, d);
  return b >> 24;
}
// The instructions are ord_x64.asm's: CLI; LOCK CMPXCHG 0 -> token; MOV 0.
static SerialHold SerialAcquire() {
  bool on = (IrqSaveCli() & 0x200) != 0;
  uint32_t me = SerialOwnerId() + 1;
  if (OrdLoad32(&gSerialOwner) == me) return {false, on};
  while (CasTry32(&gSerialOwner, me) != 0) cpu_relax();
  return {true, on};
}
static void SerialRelease(SerialHold h) {
  if (h.taken) SpinRelease32(&gSerialOwner);
  IrqRestore(h.interrupts_were_on ? 0x200 : 0);
}
#endif

/* Echoes the framebuffer's text to COM1 (x64 only): ASCII as is, '?' for
   other code points (the port takes bytes; a code point's low byte would be
   garbage), and "\r\n" for a newline, as a serial terminal needs. So the
   kernel's text never puts a byte of 0x80 or more on the port (see
   "Serial frames", debug.h). */
static void SerialPutc(uint32_t c) {
#if defined(__x86_64__)
  if (c == '\n') {
    SerialPutByte('\r');
    SerialPutByte('\n');
  } else {
    SerialPutByte(c < 0x80 ? static_cast<uint8_t>(c) : '?');
  }
#else
  (void)c;
#endif
}

/* CHAR16 is uint16_t, which a C++ string literal does not convert to: the
   banners are u"..." (char16_t, the same representation). */
void EFIConOut(EFI_SYSTEM_TABLE* st, const char16_t* s) {
  if (st->ConOut)
    st->ConOut->OutputString(
        st->ConOut, reinterpret_cast<CHAR16*>(const_cast<char16_t*>(s)));
}

void EFIConOut(EFI_SYSTEM_TABLE* system_table, uint64_t v) {
  char16_t st[17];
  st[16] = 0;
  const CHAR16 hexdigits[] = {'0', '1', '2', '3', '4', '5', '6', '7',
                              '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'};
  char16_t* nonzero = &st[15];  // always show at least a zero
  for (int i = 0; i < 16; ++i) {
    auto s = (v >> (4 * i)) & 0xF;
    if (s != 0) nonzero = st + (15 - i);
    st[15 - i] = hexdigits[s];
  }
  EFIConOut(system_table, nonzero);
}

void EFIConOut(EFI_SYSTEM_TABLE* system_table, const void* v) {
  EFIConOut(system_table, (uint64_t)v);
}

#ifdef KRAKEN_DEBUG
/* Debug builds (DEBUG=1 build.sh) spin here until a debugger clears the flag.
   The firmware picks the load address; runtime/efi/gdb/kraken.py finds it
   from the PC in this loop, loads the symbols there and clears the flag. */
extern "C" {
volatile UINT32 kraken_debug_wait = 1;
}

__attribute__((noinline)) void debug_wait() {
  while (kraken_debug_wait) cpu_relax();
}
#endif

uint32_t* video_base;
uint64_t video_size;
uint32_t video_hres;
uint32_t video_vres;
uint32_t video_stride;
/* GOP's PixelRedGreenBlueReserved8BitPerColor: red in the low byte. */
static bool video_rgb;

uint32_t gCursorX = 0;
uint32_t gCursorY = 0;
/* DisplayChars draws each glyph pixel as a gScale x gScale block. */
static uint32_t gScale = 1;

/* The font tables of generate_font.cc, which build.sh makes from GNU Unifont
   and passes the paths of: the offsets file, then the bitmaps directly after
   it, read-only and 8-byte aligned. */
#if !defined(KRAKEN_FONT_OFFSETS) || !defined(KRAKEN_FONT_BITS)
#error "build with runtime/efi/build.sh: it defines the font tables' paths"
#endif
__asm__(
    ".section .rdata,\"dr\"\n"
    ".p2align 3\n"
    ".globl FontData\n"
    "FontData:\n"
    ".incbin \"" KRAKEN_FONT_OFFSETS
    "\"\n"
    ".incbin \"" KRAKEN_FONT_BITS
    "\"\n"
    ".text\n");
extern "C" const unsigned char FontData[];

struct GlyphBits {
  const unsigned char* bits; /* 16 bytes (8x16) or 32 (16x16), top row first */
  bool is_double;            /* 16x16 */
};

/* The glyph of code point c, or of '?' when the font has none for c. */
static GlyphBits GetBitsForCharacter(uint32_t c) {
  const uint64_t* header = reinterpret_cast<const uint64_t*>(&FontData);
  uint64_t pair_count = header[0];
  uint64_t max_char = header[1];
  /* Per run: its first code point, then the offset of its first glyph in bits
     (bit 31 set for a run of 16x16 glyphs). */
  const uint32_t* pairs = reinterpret_cast<const uint32_t*>(header + 2);
  const unsigned char* bits =
      reinterpret_cast<const unsigned char*>(pairs + 2 * pair_count);
  if (pair_count > 0 && c <= max_char && c >= pairs[0]) {
    /* The last run starting at or before c: pairs[l] <= c < pairs[h], with
       h == pair_count past the last run. */
    size_t l = 0, h = pair_count;
    while (h - l > 1) {
      size_t m = l + (h - l) / 2;
      if (pairs[2 * m] <= c) {
        l = m;
      } else {
        h = m;
      }
    }
    uint32_t first = pairs[2 * l];
    uint32_t offset = pairs[2 * l + 1] & 0x7FFFFFFF;
    bool is_double = (pairs[2 * l + 1] & 0x80000000) != 0;
    uint32_t size = is_double ? 32 : 16;
    /* The run's glyphs end where the next run's begin; the last run's at
       max_char. A code point past its run's end has no glyph. */
    uint64_t count = h < pair_count
                         ? ((pairs[2 * h + 1] & 0x7FFFFFFF) - offset) / size
                         : max_char - first + 1;
    if (c - first < count)
      return {bits + offset + (c - first) * size, is_double};
  }
  if (c == '?') return {nullptr, false}; /* no '?' in the font either */
  return GetBitsForCharacter('?');
}

#ifdef KRAKEN_FB_SELFTEST
static volatile bool fb_selftest_started = false;
#endif

/* PlotCharacter with each glyph pixel drawn as an s x s block. */
static uint32_t PlotScaled(uint32_t ox, uint32_t oy, uint32_t c, uint32_t fg,
                           uint32_t bg, uint32_t s) {
  if (oy + 16 * s > video_vres) return 0;
  auto [bp, wide] = GetBitsForCharacter(c);
  uint32_t width = (wide ? 16 : 8) * s;
  if (ox + width > video_hres) return 0;
#ifdef KRAKEN_FB_SELFTEST
  if (fb_selftest_started) return width;
#endif
  int bit = 0;
  for (uint32_t y = 0; y < 16; ++y) {
    for (uint32_t x = 0; x < width / s; ++x) {
      if (bit == 8) {
        ++bp;
        bit = 0;
      }
      uint32_t color = (*bp & (1 << (7 - bit++))) ? fg : bg;
      for (uint32_t dy = 0; dy < s; ++dy) {
        for (uint32_t dx = 0; dx < s; ++dx) {
          video_base[video_stride * (oy + y * s + dy) + ox + x * s + dx] = color;
        }
      }
    }
  }
  write_combining_fence();
  return width;
}

uint32_t PlotCharacter(uint32_t ox, uint32_t oy, uint32_t c, uint32_t fg,
                       uint32_t bg) {
  return PlotScaled(ox, oy, c, fg, bg, 1);
}

void DisplayClear(uint32_t scale) {
#if defined(__x86_64__)
  // Under the console hold, like the glyphs: a selftest's summary page can
  // clear with the APs up, and a cursor reset must not land inside another
  // CPU's line (or a PANIC's).
  SerialHold h = SerialAcquire();
#endif
#ifdef KRAKEN_FB_SELFTEST
  if (!fb_selftest_started)
#endif
  for (uint32_t y = 0; y < video_vres; ++y) {
    for (uint32_t x = 0; x < video_hres; ++x) video_base[video_stride * y + x] = 0;
  }
  gCursorX = 0;
  gCursorY = 0;
  gScale = scale == 0 ? 1 : scale;
#if defined(__x86_64__)
  SerialRelease(h);
#endif
}

uint32_t DisplayRows(uint32_t scale) { return video_vres / (16 * (scale == 0 ? 1 : scale)); }

EFI_STATUS InitVideo(EFI_SYSTEM_TABLE* system_table) {
  EFI_STATUS result;
  EFI_GUID gop_guid = EFI_GRAPHICS_OUTPUT_PROTOCOL_GUID;
  EFI_GRAPHICS_OUTPUT_PROTOCOL* gop;
  result = system_table->BootServices->LocateProtocol(&gop_guid, nullptr,
                                                      (void**)&gop);
  if (result != EFI_SUCCESS) {
    system_table->ConOut->OutputString(
        system_table->ConOut,
        (CHAR16*)L"Error finding graphics output protocol.\r\n");
    return result;
  }

  EFI_GRAPHICS_OUTPUT_MODE_INFORMATION* gop_info;
  UINTN gop_info_size, num_modes, native_mode;
  result = gop->QueryMode(gop, gop->Mode == nullptr ? 0 : gop->Mode->Mode,
                          &gop_info_size, &gop_info);
  if (result == EFI_NOT_STARTED) {
    result = gop->SetMode(gop, 0);
  }
  if (result != EFI_SUCCESS) {
    system_table->ConOut->OutputString(
        system_table->ConOut, (CHAR16*)L"Error finding graphics mode.\r\n");
    return result;
  }
  native_mode = gop->Mode->Mode;
  (void)native_mode;
  num_modes = gop->Mode->MaxMode;
  (void)num_modes; GFXRO_RECORD_GOP(gop, num_modes, native_mode);
  if (gop->Mode->Info->PixelFormat != PixelRedGreenBlueReserved8BitPerColor &&
      gop->Mode->Info->PixelFormat != PixelBlueGreenRedReserved8BitPerColor) {
    system_table->ConOut->OutputString(system_table->ConOut,
                                       (CHAR16*)L"Invalid pixel format.\r\n");
    return EFI_INVALID_PARAMETER;
  }
  video_rgb =
      gop->Mode->Info->PixelFormat == PixelRedGreenBlueReserved8BitPerColor;
  video_base = (UINT32*)gop->Mode->FrameBufferBase;
  video_size = gop->Mode->FrameBufferSize;
  video_hres = gop->Mode->Info->HorizontalResolution;
  video_vres = gop->Mode->Info->VerticalResolution;
  video_stride = gop->Mode->Info->PixelsPerScanLine;

  return EFI_SUCCESS;
}

#ifdef KRAKEN_FB_SELFTEST
/* The pattern's colour at (x, y), as 0xRRGGBB: red = x mod 256, green =
   y mod 256, blue = the high bits of x and y (x / 256 + 16 * (y / 256),
   which tells apart the 256-pixel tiles) xor 0x5A; white on the outermost
   rows and columns, so that a lost edge shows. runtime/efi/qemu_fbtest.py
   computes the same function. */
static uint32_t SelfTestColor(uint32_t x, uint32_t y) {
  if (x == 0 || y == 0 || x + 1 == video_hres || y + 1 == video_vres)
    return 0xFFFFFF;
  uint32_t blue = ((x >> 8) | ((y >> 8) << 4)) ^ 0x5A;
  return ((x & 0xFF) << 16) | ((y & 0xFF) << 8) | (blue & 0xFF);
}

void BeginSelfTest() { fb_selftest_started = true; }

void DrawSelfTestRows(uint32_t k, uint32_t n) {
  for (uint32_t y = k; y < video_vres; y += n) {
    uint32_t* row = video_base + static_cast<uint64_t>(video_stride) * y;
    /* Odd columns first, then even ones: every 64-byte line of the row is
       written partially, twice, which a write-combining buffer must merge
       or flush in pieces. */
    for (uint32_t pass = 1; pass <= 2; ++pass) {
      for (uint32_t x = pass & 1; x < video_hres; x += 2) {
        uint32_t c = SelfTestColor(x, y);
        /* GOP's BGR format holds 0xRRGGBB as is; RGB swaps red and blue. */
        if (video_rgb)
          c = ((c & 0xFF) << 16) | (c & 0xFF00) | ((c >> 16) & 0xFF);
        row[x] = c;
      }
    }
  }
  write_combining_fence();
}

void EndSelfTest() {
  DisplayString("fbtest done ");
  DisplayUint64(video_hres);
  DisplayString("x");
  DisplayUint64(video_vres);
  DisplayString(" stride ");
  DisplayUint64(video_stride);
  DisplayString(video_rgb ? " rgb" : " bgr");
  DisplayString(" base ");
  DisplayUint64(reinterpret_cast<uint64_t>(video_base));
  DisplayString(" size ");
  DisplayUint64(video_size);
#if defined(__x86_64__)
  /* The IA32_PAT this CPU runs with (SDM 14.12.2), read back rather than
     taken from kKrakenPat, so that qemu_fbtest.py checks the type the
     framebuffer's PAT entry 5 really selects. */
  DisplayString(" pat ");
  DisplayUint64(rdmsr(kPatMsr));
#endif
  DisplayString("\n");
}
#endif

void DisplayString(const char* st) {
  uint64_t n = 0;
  while (st[n]) ++n;
  DisplayChars(st, n);
}

/* Fills the text line at pixel row y (16 * gScale rows, the full width)
   with the background colour, so that what is drawn on it does not mix with
   what an older, longer line left there. Writes only: the framebuffer is
   write-combining on x64 and Normal Non-cacheable on AArch64, where a read
   is uncached and very slow, so the line is overwritten blindly rather than
   read to find what needs clearing. */
static void ClearTextLine(uint32_t y) {
#ifdef KRAKEN_FB_SELFTEST
  if (fb_selftest_started) return;
#endif
  uint32_t end = y + 16 * gScale;
  if (end > video_vres) end = video_vres;
  for (; y < end; ++y) {
    uint32_t* row = video_base + static_cast<uint64_t>(video_stride) * y;
    for (uint32_t x = 0; x < video_hres; ++x) row[x] = 0;
  }
  write_combining_fence();
}

/* Moves the cursor to the start of the next text line, or of the top one
   when the next does not fit, and clears that line (once per line: the
   characters drawn on it then only paint their own cells). A '\r' does not
   come here: it redraws the same line in place. */
static void NewLine() {
  gCursorX = 0;
  gCursorY += 16 * gScale;
  if (gCursorY + 16 * gScale - 1 > video_vres) {
    gCursorY = 0;
  }
  ClearTextLine(gCursorY);
}

static void ScreenCharsHeld(const char* st, uint64_t n);

void DisplayChars(const char* st, uint64_t n) {
#if defined(__x86_64__)
  SerialHold h = SerialAcquire();
  ScreenCharsHeld(st, n);
  for (uint64_t i = 0; i < n; ++i) SerialPutc(st[i]);
  SerialRelease(h);
#else
  ScreenCharsHeld(st, n);
#endif
}

void ScreenChars(const char* st, uint64_t n) {
#if defined(__x86_64__)
  SerialHold h = SerialAcquire();
  ScreenCharsHeld(st, n);
  SerialRelease(h);
#else
  ScreenCharsHeld(st, n);
#endif
}

/* The glyphs, at the cursor (gCursorX, gCursorY): on x64 under the console
   hold, which orders the cursor's updates between CPUs. */
static void ScreenCharsHeld(const char* st, uint64_t n) {
  const char* end = st + n;
  while (st < end) {
    char c = st[0];
    if (c == '\r') {  // back to the start of the line, to overwrite it
      gCursorX = 0;
    } else if (c == '\n') {
      NewLine();
    } else {
      auto w = PlotScaled(gCursorX, gCursorY, c, ~0, 0, gScale);
      if (w == 0) {
        NewLine();
        continue;  // the same character again, on the new line
      }
      gCursorX += w;
    }
    ++st;
  }
}

#if defined(__x86_64__)
/* The CRC-32 of zlib (reflected polynomial 0xEDB88320), one byte at a time:
   crc starts at 0xFFFFFFFF and the result is its complement. */
static uint32_t Crc32Byte(uint32_t crc, uint8_t b) {
  crc ^= b;
  for (int i = 0; i < 8; ++i) crc = (crc >> 1) ^ (0xEDB88320u & (0u - (crc & 1)));
  return crc;
}

static uint32_t gSerialFrameSeq = 0;  // the next frame's seq; under the port

void SerialFrame(SerialFrameKind kind, const void* p, uint64_t n) {
  SerialHold h = SerialAcquire();
  uint8_t head[1 + 4 + 8];
  head[0] = kind;
  for (int i = 0; i < 4; ++i) head[1 + i] = static_cast<uint8_t>(gSerialFrameSeq >> (8 * i));
  for (int i = 0; i < 8; ++i) head[5 + i] = static_cast<uint8_t>(n >> (8 * i));
  ++gSerialFrameSeq;
  uint32_t crc = 0xFFFFFFFFu;
  SerialPutByte(kSerialFrameStart);
  for (uint8_t b : head) {
    SerialPutByte(b);
    crc = Crc32Byte(crc, b);
  }
  const uint8_t* bytes = static_cast<const uint8_t*>(p);
  for (uint64_t i = 0; i < n; ++i) {
    SerialPutByte(bytes[i]);
    crc = Crc32Byte(crc, bytes[i]);
  }
  crc = ~crc;
  for (int i = 0; i < 4; ++i) SerialPutByte(static_cast<uint8_t>(crc >> (8 * i)));
  SerialPutByte(kSerialFrameEnd);
  SerialRelease(h);
}
#else
void SerialFrame(SerialFrameKind, const void*, uint64_t) {}
#endif

void DisplayUint64(uint64_t v) {
  char st[17];
  st[16] = 0;
  const char hexdigits[] = {'0', '1', '2', '3', '4', '5', '6', '7',
                            '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'};
  char* nonzero = &st[15];  // always show at least a zero
  for (int i = 0; i < 16; ++i) {
    auto s = (v >> (4 * i)) & 0xF;
    if (s != 0) nonzero = st + (15 - i);
    st[15 - i] = hexdigits[s];
  }
  DisplayString(nonzero);
}

void DisplayHex(uint64_t v, int digits) {
  char s[17];
  for (int i = 0; i < digits; ++i) {
    s[digits - 1 - i] = "0123456789abcdef"[(v >> (4 * i)) & 0xF];
  }
  s[digits] = 0;
  DisplayString(s);
}

void Panic(const char* msg) {
  // First, so that no interrupt handler runs (and draws, or re-arms the
  // timer) while the message is written or afterwards.
  disable_interrupts();
#if defined(__x86_64__)
  // Then the console, kept for good: the banner and the message are two
  // DisplayString calls, and another CPU that printed between them (each
  // call takes and gives back the hold) would split the PANIC from its
  // message on the screen and the port. Holding it, this CPU's two calls
  // take it again as its owner (taken false), so their SerialRelease gives
  // nothing back, and its IrqRestore keeps interrupts masked (they were off
  // when it was taken). Every other CPU's print, frame or PANIC then spins
  // in SerialAcquire, interrupts masked, for ever: nothing follows the PANIC
  // on the console, not even a unit's exit frame, and a second PANIC is
  // silent (as before, it never returned).
  (void)SerialAcquire();
#endif
  DisplayString("*** *** *** PANIC *** *** *** ");
  DisplayString(msg);
  for(;;) cpu_relax();
}

uint32_t kProcColors[8] = {0x810f19, 0x91111c, 0x801037, 0x570e75,
                           0x290cbc, 0x0c0be8, 0x0270fb, 0x2ad4f3};

extern uint32_t video_hres;  // sneaky

extern "C" void DebugSetIdleStatus() {
#if defined(__x86_64__)
  uint32_t index = ThisCpuIndex();  // clipped to the screen
  if (16 * (index + 2) > video_hres) return;
  PlotCharacter(video_hres - 16 - 16 * index, 0, 0x1F63C,
                     kProcColors[index % 8], 0);
#endif
}

extern "C" void DebugSetActiveStatus() {
#if defined(__x86_64__)
  uint32_t index = ThisCpuIndex();  // clipped to the screen
  if (16 * (index + 2) > video_hres) return;
  PlotCharacter(video_hres - 16 - 16 * index, 0, 0x1F63C,
                     0xFFFFFFFF, kProcColors[index % 8]);
#endif
}

#if defined(KRAKEN_BOARD_GFX_WIN) && KRAKEN_BOARD_GFX_WIN >= 2
/* The window test's console (gfx_win_x64.inc): the 8x16 glyph of code point
   c, 16 bytes top row first, or of '?' (nullptr when the font has neither,
   or the glyph is 16 wide). */
const unsigned char* DisplayGlyph8x16(uint32_t c) {
  GlyphBits g = GetBitsForCharacter(c);
  return g.is_double ? nullptr : g.bits;
}
#if defined(KRAKEN_GB7_HOLIDAY)
/* SYS2_HOLIDAY's captions (gfx_win_x64.inc): the glyph of code point c, or
   of '?', top row first: 16 bytes (8x16) or, with *wide, 32 (16x16, two
   bytes a row); nullptr when the font has neither. */
const unsigned char* DisplayGlyphAny(uint32_t c, bool* wide) {
  GlyphBits g = GetBitsForCharacter(c);
  *wide = g.is_double;
  return g.bits;
}
#endif
#endif
