/*
 * gfxdev board image (guc_board.efi): the GuC sequence of test/guest/guc.c
 * on the N200 board, with the board's own GuC firmware, as an x86-64 UEFI
 * application. It compares the GuC message trace with the one gfxdev
 * produces (test/guest/guc_trace.exp) and prints only a summary and the
 * lines that differ. Output: the firmware console (ConOut, on the
 * framebuffer the firmware set up) and COM1.
 *
 * Order: PCI 00:02.0 and BAR0; the GOP framebuffer, BAR0 and the GuC/HuC
 * status are printed before any GT write, and the image stops if the WOPCM
 * registers are already locked. Then \kraken\guc.bin is read from
 * the boot volume (at most 1 MiB; the user copies the board's own blob
 * there), and 0x04000000-0x051fffff and 0x05200000-0x05bfffff (the ADS
 * with the firmware's private data, and the HuC blob) are allocated with
 * AllocateAddress, so the fixed memory layout of test/guest/bcs.c and
 * guc.c applies unchanged (UEFI maps memory 1:1); if the firmware cannot
 * give a range the image stops, it does not move. The blob goes to
 * 0x05100000. If \kraken\huc.bin exists (uncompressed), it goes to
 * 0x05b00000 and guc.c uploads it before each GuC load, as Linux does.
 * guc_test() then runs mode=guc, with interrupts polled (no MSI) and every
 * flush a WBINVD; the GuC load wait uses the TSC, calibrated with the UEFI
 * Stall service.
 *
 * The display is never written: no plane, pipe, power-well or DMC
 * register. Plane 1A and the GOP framebuffer are only read, to make sure
 * the image's GGTT range (the same addresses as its memory) does not
 * overlap them. At the end the GuC and the copy engine are reset (GDRST
 * bits 3 and 2, as Linux's sanitize does for the GuC, Linux v6.1
 * gt/intel_reset.c:720-733), and the GGTT entries, interrupt enables,
 * HWS_PGA and the PCI command register get their old values back.
 *
 * If \kraken\autoexit exists (the QEMU smoke test), the image runs and
 * returns without waiting (and with \kraken\again also, it repeats the
 * checks before any GT write after its own load, which must stop at the
 * locked WOPCM); otherwise it waits for a key before the first GT
 * write (the screen then shows everything read so far) and at the end.
 *
 * Drawing: after the comparison, if the GuC booted, the image offers to
 * draw (key D; under autoexit only if \kraken\draw exists): nine solid
 * blocks on a black square in the middle of plane 1A, filled by the copy
 * engine through the GuC, with a legend on the console (draw()). The
 * plane's pages are read from its GGTT entries and mapped into the copy
 * engine's PPGTT; no plane, pipe or GGTT entry is written. On a CAT error
 * the blocks are filled into ordinary memory and the CPU copies them to the
 * GOP framebuffer (or, with no GOP, to the plane's pages). \kraken\drawfault
 * (smoke test) aims the blits at an unmapped PPGTT address to force that.
 *
 * Register facts: README.md of tools/gfxdev, src/guc.h, src/bcs.h.
 */
#include <efi.h>
#include <stddef.h>
#include <stdint.h>

#include "coh.h"
#include "guctrace.h"
#include "hw.h"

#define MEM_BASE    0x04000000ull
#define MEM_END     0x05200000ull
#define MEM_PAGES   ((MEM_END - MEM_BASE) >> 12)
#define ADS_BASE    0x05200000ull
#define ADS_LIM     0x05c00000ull
#define ADS_PAGES   ((ADS_LIM - ADS_BASE) >> 12)
/* GGTT entries saved and restored: both ranges, which are adjacent. */
#define PTE_PAGES   ((ADS_LIM - MEM_BASE) >> 12)
#define BLOB_AT     0x05100000u
#define BLOB_MAX    0x00100000u
#define HUC_AT      0x05b00000u

#define R_GUC_STATUS        0xc000u
#define R_WOPCM_SIZE        0xc050u
#define R_HUC_LOAD_INFO     0xc1dcu
#define R_WOPCM_OFFSET      0xc340u
#define R_HUC_STATUS2       0xd3b0u
#define R_GDRST             0x941cu
#define R_FW_GT             0xa188u
#define R_FW_ACK_GT         0x130044u
#define R_GT_DW0            0x190018u
#define R_RCS_BCS_EN        0x190030u
#define R_GUC_INTR_EN       0x190038u
#define R_BCS_MASK          0x1900a0u
#define R_GUC_INTR_MASK     0x1900e8u
#define R_BCS_HWS_PGA       0x22080u
#define R_PLANE_CTL_1_A     0x70180u
#define R_PLANE_STRIDE_1_A  0x70188u
#define R_PLANE_SIZE_1_A    0x70190u
#define R_PLANE_SURF_1_A    0x7019cu

static EFI_SYSTEM_TABLE *st;
static int autoexit;
static int draw_req, draw_fault;            /* \kraken\draw, \kraken\drawfault */
static EFI_GRAPHICS_OUTPUT_PROTOCOL *gop_seen;
static uint32_t pl_ctl, pl_surf, pl_stride, pl_rows, pl_width;
static EFI_BOOT_SERVICES *bs;
static volatile uint8_t *bar0;
static const uint8_t *blob_buf, *huc_buf;
static uint32_t blob_len, huc_len, checks, fails;
static uint64_t tsc0, tsc_per_ms;

/* ---- freestanding helpers ---- */

void *memset(void *d, int c, size_t n)
{
    uint8_t *p = d;

    while (n--)
        *p++ = (uint8_t)c;
    return d;
}

void *memcpy(void *d, const void *s, size_t n)
{
    uint8_t *p = d;
    const uint8_t *q = s;

    while (n--)
        *p++ = *q++;
    return d;
}

static inline void outb(uint16_t p, uint8_t v) { __asm__ volatile("outb %0,%1" :: "a"(v), "Nd"(p)); }
static inline uint8_t inb(uint16_t p) { uint8_t v; __asm__ volatile("inb %1,%0" : "=a"(v) : "Nd"(p)); return v; }
static inline void outl(uint16_t p, uint32_t v) { __asm__ volatile("outl %0,%1" :: "a"(v), "Nd"(p)); }
static inline uint32_t inl(uint16_t p) { uint32_t v; __asm__ volatile("inl %1,%0" : "=a"(v) : "Nd"(p)); return v; }
static inline void wbinvd(void) { __asm__ volatile("wbinvd" ::: "memory"); }
static inline uint64_t rdtsc(void)
{
    uint32_t lo, hi;

    __asm__ volatile("lfence; rdtsc" : "=a"(lo), "=d"(hi) :: "memory");
    return (uint64_t)hi << 32 | lo;
}

/* COM1 as the firmware left it; bounded wait, so a board without a UART does not hang. */
static void com1(char c)
{
    uint32_t n;

    for (n = 0; n < 100000u && !(inb(0x3fd) & 0x20); n++) { }
    outb(0x3f8, (uint8_t)c);
}

/*
 * Output is line-buffered and each line goes to COM1, then to ConOut, so
 * that where the firmware also mirrors ConOut to COM1 (QEMU's OVMF does)
 * lines repeat whole instead of interleaving.
 */
static char line[200];
static uint32_t line_n;
/* ConOut size (pick_mode) and the screen rows written since the last key (0 rows: no paging). */
static uint32_t con_cols = 80, con_rows, rows_used;

static void key_wait(void);

static void flush_line(void)
{
    CHAR16 w[sizeof(line) + 1];
    uint32_t i, n = line_n;

    for (i = 0; i < line_n; i++)
        com1(line[i]);
    for (i = 0; i < line_n; i++)
        w[i] = (CHAR16)(uint8_t)line[i];
    w[line_n] = 0;
    st->ConOut->OutputString(st->ConOut, w);
    line_n = 0;
    if (autoexit || con_rows < 3)
        return;
    /* Page: a full screen since the last key waits for one, so nothing scrolls off unseen. */
    while (n > 0 && (line[n - 1] == '\n' || line[n - 1] == '\r'))
        n--;
    rows_used += n > con_cols ? (n + con_cols - 1) / con_cols : 1;
    if (rows_used >= con_rows - 1) {
        st->ConOut->OutputString(st->ConOut, L"-- more (press a key) --");
        key_wait();
        st->ConOut->OutputString(st->ConOut, L"\r\n");
    }
}

/* The ConOut text mode with the most rows (then columns); set it and page by its size. */
static void pick_mode(void)
{
    UINTN c, r, bc = 0, br = 0;
    INT32 m, best = -1;

    for (m = 0; m < st->ConOut->Mode->MaxMode; m++) {
        if (EFI_ERROR(st->ConOut->QueryMode(st->ConOut, (UINTN)m, &c, &r)))
            continue;
        if (r > br || (r == br && c > bc)) {
            best = m;
            bc = c;
            br = r;
        }
    }
    if (best >= 0 && best != st->ConOut->Mode->Mode)
        st->ConOut->SetMode(st->ConOut, (UINTN)best);
    if (best >= 0) {
        con_cols = (uint32_t)bc;
        con_rows = (uint32_t)br;
    }
}

void hw_puts(const char *s)
{
    for (; *s; s++) {
        if (*s == '\n')
            line[line_n++] = '\r';
        line[line_n++] = *s;
        if (*s == '\n' || line_n >= sizeof(line) - 2)
            flush_line();
    }
}

static void put64(uint64_t v)
{
    char d[19];
    int i;

    d[0] = '0';
    d[1] = 'x';
    for (i = 0; i < 16; i++)
        d[2 + i] = "0123456789abcdef"[(v >> (60 - 4 * i)) & 15];
    d[18] = 0;
    hw_puts(d);
}

static void say(const char *a, uint32_t v)
{
    hw_puts(a);
    gt_putx(v);
    hw_puts("\n");
}

/* ---- the hw.h and coh.h interface for guc.c and bcs.c ---- */

uint32_t hw_rd(uint32_t off) { return *(volatile uint32_t *)(bar0 + off); }
void hw_wr(uint32_t off, uint32_t v) { *(volatile uint32_t *)(bar0 + off) = v; }
void hw_wr64(uint32_t off, uint64_t v) { *(volatile uint64_t *)(bar0 + off) = v; }
static uint64_t hw_rd64(uint32_t off) { return *(volatile uint64_t *)(bar0 + off); }

/* Only failures are printed (the screen is small); the count goes in the summary. */
void hw_check(const char *what, uint32_t got, uint32_t want)
{
    checks++;
    if (got == want)
        return;
    fails++;
    hw_puts("FAIL ");
    hw_puts(what);
    hw_puts(" = ");
    gt_putx(got);
    hw_puts(" want ");
    gt_putx(want);
    hw_puts("\n");
}

uint32_t hw_msis(void) { return 0; }
uint32_t hw_iir_seen(void) { return 0; }
void hw_clear_iir_seen(void) { }

/*
 * No MSI: the GT interrupt rows the guest's MSI handler serves are polled.
 * I: GT_INTR_DW0 latches with the master interrupt off (Linux's handler
 * reads it after turning the master off).
 */
static void poll_irq(void)
{
    uint32_t dw0 = hw_rd(R_GT_DW0);

    if (dw0 & (1u << 15))
        bcs_isr();
    if (dw0 & (1u << 25))
        guc_isr();
}

void hw_spin(uint32_t n)
{
    while (n--) {
        (void)hw_rd(R_GUC_STATUS);
        if (!(n & 63))
            poll_irq();
    }
}

/* What the GuC or the engine wrote: drop the CPU's cached copy before reading. */
void hw_inval(uint32_t a, uint32_t bytes)
{
    uintptr_t p = a & ~63u, e = (uintptr_t)a + bytes;

    for (; p < e; p += 64)
        __asm__ volatile("clflush (%0)" :: "r"(p) : "memory");
    __asm__ volatile("mfence" ::: "memory");
}

uint32_t hw_guc_blob(uint32_t *at)
{
    memcpy((void *)(uintptr_t)BLOB_AT, blob_buf, blob_len);
    wbinvd();
    *at = BLOB_AT;
    return blob_len;
}

/* guc.c's hw_huc_blob, set only if \kraken\huc.bin was read. */
static uint32_t huc_blob(uint32_t *at)
{
    memcpy((void *)(uintptr_t)HUC_AT, huc_buf, huc_len);
    wbinvd();
    *at = HUC_AT;
    return huc_len;
}

/* guc.c's hw_ms: milliseconds by the TSC, calibrated against Stall (calibrate). */
static uint32_t efi_ms(void)
{
    return (uint32_t)((rdtsc() - tsc0) / tsc_per_ms);
}

static void calibrate(void)
{
    uint64_t t;

    tsc0 = rdtsc();
    bs->Stall(20000);
    t = rdtsc() - tsc0;
    tsc_per_ms = t / 20 != 0 ? t / 20 : 1;
    say("GUCBOARD TSC ticks per ms (20 ms Stall) ", (uint32_t)tsc_per_ms);
}

/*
 * Every flush is a WBINVD: guc.c flushes what the GuC reads, but the rings,
 * context images and page tables bcs.c and guc.c write are not flushed one
 * by one (I: GPU reads of system memory need not snoop the CPU caches), and
 * each flush comes before the doorbell or submission that makes the device
 * read them.
 */
void coh_flush(const struct coh_mode *m, volatile uint32_t *p, uint32_t bytes)
{
    (void)m;
    (void)p;
    (void)bytes;
    wbinvd();
}

void coh_parse(const char *cmd, struct coh_mode *m) { (void)cmd; memset(m, 0, sizeof(*m)); }
volatile uint32_t *coh_map(const struct coh_mode *m, uint32_t surf_pa)
{
    (void)m;
    return (volatile uint32_t *)(uintptr_t)surf_pa;
}
void coh_store(const struct coh_mode *m, volatile uint32_t *p, uint32_t v) { (void)m; *p = v; }

/* ---- PCI 00:02.0 (configuration mechanism 1) ---- */

static uint32_t cfg_rd(uint32_t off)
{
    outl(0xcf8, 0x80000000u | 2u << 11 | (off & 0xfc));
    return inl(0xcfc);
}

static void cfg_wr(uint32_t off, uint32_t v)
{
    outl(0xcf8, 0x80000000u | 2u << 11 | (off & 0xfc));
    outl(0xcfc, v);
}

/* ---- files on the boot volume ---- */

static EFI_STATUS open_file(EFI_HANDLE image, CHAR16 *path, EFI_FILE_HANDLE *f)
{
    EFI_GUID li_guid = EFI_LOADED_IMAGE_PROTOCOL_GUID;
    EFI_GUID fs_guid = EFI_SIMPLE_FILE_SYSTEM_PROTOCOL_GUID;
    EFI_LOADED_IMAGE_PROTOCOL *li;
    EFI_SIMPLE_FILE_SYSTEM_PROTOCOL *fs;
    EFI_FILE_HANDLE root;
    EFI_STATUS s;

    s = bs->HandleProtocol(image, &li_guid, (void **)&li);
    if (EFI_ERROR(s))
        return s;
    s = bs->HandleProtocol(li->DeviceHandle, &fs_guid, (void **)&fs);
    if (EFI_ERROR(s))
        return s;
    s = fs->OpenVolume(fs, &root);
    if (EFI_ERROR(s))
        return s;
    s = root->Open(root, f, path, EFI_FILE_MODE_READ, 0);
    root->Close(root);
    return s;
}

/* Read path (128 bytes to 1 MiB) into pool memory; a bad size is reported with what. */
static EFI_STATUS load_file(EFI_HANDLE image, CHAR16 *path, const char *what,
                            const uint8_t **out, uint32_t *len)
{
    EFI_FILE_HANDLE f;
    EFI_STATUS s;
    UINT64 size = 0;
    UINTN n;
    void *buf;

    s = open_file(image, path, &f);
    if (EFI_ERROR(s))
        return s;
    f->SetPosition(f, ~0ull);
    f->GetPosition(f, &size);
    f->SetPosition(f, 0);
    if (size < 128 || size > BLOB_MAX) {
        f->Close(f);
        say(what, (uint32_t)size);
        return EFI_BAD_BUFFER_SIZE;
    }
    s = bs->AllocatePool(EfiLoaderData, size, &buf);
    if (!EFI_ERROR(s)) {
        n = size;
        s = f->Read(f, &n, buf);
        if (!EFI_ERROR(s) && n != size)
            s = EFI_END_OF_FILE;
    }
    f->Close(f);
    *out = buf;
    *len = (uint32_t)size;
    return s;
}

static EFI_STATUS load_blob(EFI_HANDLE image)
{
    return load_file(image, L"\\kraken\\guc.bin",
                     "STOP \\kraken\\guc.bin size is not 128 bytes to 1 MiB: ", &blob_buf, &blob_len);
}

static void key_wait(void)
{
    EFI_INPUT_KEY key;
    UINTN idx;

    st->ConIn->Reset(st->ConIn, FALSE);
    bs->WaitForEvent(1, &st->ConIn->WaitForKey, &idx);
    st->ConIn->ReadKeyStroke(st->ConIn, &key);
    rows_used = 0;
}

static uint16_t key_get(void)
{
    EFI_INPUT_KEY key;
    UINTN idx;

    st->ConIn->Reset(st->ConIn, FALSE);
    bs->WaitForEvent(1, &st->ConIn->WaitForKey, &idx);
    key.UnicodeChar = 0;
    st->ConIn->ReadKeyStroke(st->ConIn, &key);
    rows_used = 0;
    return key.UnicodeChar;
}

/* ---- drawing (after the comparison) ---- */

/*
 * Nine blocks of 160x160 px in three rows, 32 px black gaps, on a black
 * square of 608x608 px in the middle of the screen: colours whose channel
 * swaps all differ, to check the byte order through a capture.
 */
#define DRAW_BLOCK  160u
#define DRAW_GAP    32u
#define DRAW_SIZE   (3u * DRAW_BLOCK + 4u * DRAW_GAP)

static const struct {
    uint32_t color;
    const char *name, *swapped;     /* on screen as XRGB8888 / with R and B swapped */
} draw_col[9] = {
    { 0x00ff0000u, "red", "blue" },
    { 0x0000ff00u, "green", "green" },
    { 0x000000ffu, "blue", "red" },
    { 0x00ffffffu, "white", "white" },
    { 0x00ffff00u, "yellow", "cyan" },
    { 0x0000ffffu, "cyan", "yellow" },
    { 0x00ff00ffu, "magenta", "magenta" },
    { 0x00ff8000u, "orange", "azure 0x0080ff" },
    { 0x00808080u, "grey 50%", "grey 50%" },
};

static void draw_layout(struct hw_rect *r, uint32_t ox, uint32_t oy)
{
    uint32_t i;

    r[0].x = ox;
    r[0].y = oy;
    r[0].w = r[0].h = DRAW_SIZE;
    r[0].color = 0;
    for (i = 0; i < 9; i++) {
        r[1 + i].x = ox + DRAW_GAP + (i % 3) * (DRAW_BLOCK + DRAW_GAP);
        r[1 + i].y = oy + DRAW_GAP + (i / 3) * (DRAW_BLOCK + DRAW_GAP);
        r[1 + i].w = r[1 + i].h = DRAW_BLOCK;
        r[1 + i].color = draw_col[i].color;
    }
}

/* Copy row by row through the plane's GGTT entries (pages need not be contiguous). */
static void plane_copy(uint32_t ox, uint32_t oy, const uint8_t *src, uint32_t pitch)
{
    uint32_t y, done;

    for (y = 0; y < DRAW_SIZE; y++) {
        uint32_t g = pl_surf + (oy + y) * pl_stride + ox * 4;

        for (done = 0; done < pitch;) {
            uint32_t chunk = 4096u - ((g + done) & 0xfffu);
            uint64_t pa = bcs_ggtt_pa(g + done);

            if (chunk > pitch - done)
                chunk = pitch - done;
            if (pa != ~0ull)
                memcpy((void *)(uintptr_t)pa, src + y * pitch + done, chunk);
            done += chunk;
        }
    }
    wbinvd();
}

/*
 * CPU copy of the filled square to the screen: the GOP framebuffer when it
 * is 32 bpp and holds the square at the same place, else the plane's pages.
 * Prints nothing (the console must not scroll over the square).
 */
static int draw_copy(uint32_t ox, uint32_t oy)
{
    EFI_GRAPHICS_OUTPUT_PROTOCOL *gop = gop_seen;
    const uint32_t pitch = DRAW_SIZE * 4;
    const uint8_t *src = (const uint8_t *)(uintptr_t)HW_FILL_PA;
    uint32_t i, y;

    hw_inval(HW_FILL_PA, pitch * DRAW_SIZE);
    if (gop != NULL && gop->Mode->FrameBufferBase != 0 &&
        (gop->Mode->Info->PixelFormat == PixelBlueGreenRedReserved8BitPerColor ||
         gop->Mode->Info->PixelFormat == PixelRedGreenBlueReserved8BitPerColor) &&
        gop->Mode->Info->HorizontalResolution >= ox + DRAW_SIZE &&
        gop->Mode->Info->VerticalResolution >= oy + DRAW_SIZE) {
        uint32_t ppsl = gop->Mode->Info->PixelsPerScanLine;
        int swap = gop->Mode->Info->PixelFormat == PixelRedGreenBlueReserved8BitPerColor;
        volatile uint32_t *fb = (volatile uint32_t *)(uintptr_t)gop->Mode->FrameBufferBase;

        for (y = 0; y < DRAW_SIZE; y++) {
            const uint32_t *sp = (const uint32_t *)(src + y * pitch);

            for (i = 0; i < DRAW_SIZE; i++) {
                uint32_t v = sp[i];

                if (swap)
                    v = (v & 0xff00ff00u) | (v >> 16 & 0xffu) | (v & 0xffu) << 16;
                fb[(oy + y) * ppsl + ox + i] = v;
            }
        }
        wbinvd();
        return swap ? 2 : 1;
    }
    plane_copy(ox, oy, src, pitch);
    return 0;
}

/*
 * PLANE_CTL (Linux 7.4 display/skl_universal_plane_regs.h:49, 54, 71,
 * 83-84): format bits 27:23 (8 = XRGB8888 in the graphics 11+ field), bit
 * 20 RGBX order, tiling bits 12:10 (0 linear); XRGB8888 without RGBX order
 * is DRM_FORMAT_XRGB8888, with it XBGR8888 (display/
 * skl_universal_plane.c:202-211).
 *
 * Plane 1A is the firmware's console, and the firmware scrolls it by
 * copying the framebuffer with the CPU: the screen is cleared, every line
 * is printed (the text stays above the square, which sits at the bottom),
 * and nothing is printed between the blits and the key unless they fail;
 * the fallback prints first and copies last.
 */
static void draw(void)
{
    struct hw_rect r[10], f[10];
    struct hw_map_info mi;
    uint32_t fmt = pl_ctl >> 23 & 0x1fu, rgbx = pl_ctl >> 20 & 1u, tiling = pl_ctl >> 10 & 7u;
    uint32_t ox, oy, i, row_px;
    int res = -1, ppgtt, copied = -1;

    if (!autoexit) {
        uint16_t k;

        hw_puts("Press D to draw on the screen with the copy engine, any other key to skip.\n");
        k = key_get();
        if (k != 'd' && k != 'D') {
            hw_puts("GUCDRAW skipped\n");
            return;
        }
    } else if (!draw_req) {
        return;
    }
    st->ConOut->ClearScreen(st->ConOut);
    rows_used = 0;
    hw_puts("GUCDRAW plane 1A control ");
    gt_putx(pl_ctl);
    hw_puts(" format ");
    gt_putd(fmt);
    hw_puts(" (bits 27:23) RGBX order ");
    gt_putd(rgbx);
    hw_puts(" tiling ");
    gt_putd(tiling);
    hw_puts(" size ");
    gt_putd(pl_width);
    hw_puts("x");
    gt_putd(pl_rows);
    hw_puts(" stride ");
    gt_putd(pl_stride);
    hw_puts("\n");
    if (fmt == 8 && !rgbx)
        hw_puts("GUCDRAW format 8, RGBX order 0: XRGB8888, dword 0x00RRGGBB, bytes in memory "
                "B G R X\n");
    else if (fmt == 8)
        hw_puts("GUCDRAW format 8, RGBX order 1: XBGR8888, dword 0x00BBGGRR, bytes in memory "
                "R G B X: red and blue swap on screen\n");
    else
        hw_puts("GUCDRAW format is not XRGB8888 or XBGR8888: the colours below assume XRGB8888\n");
    if (!(pl_ctl & (1u << 31)) || pl_width < DRAW_SIZE + 96 || pl_rows < DRAW_SIZE + 96) {
        hw_puts("GUCDRAW plane 1A is disabled or smaller than 704x704: nothing drawn\n");
        return;
    }
    /* At the bottom, 48 px from the edge: the text above it never reaches it. */
    ox = ((pl_width - DRAW_SIZE) / 2) & ~15u;
    oy = pl_rows - DRAW_SIZE - 48;
    draw_layout(r, ox, oy);
    row_px = con_rows ? pl_rows / con_rows : 0;
    hw_puts("GUCDRAW square rows ");
    gt_putd(oy);
    hw_puts("-");
    gt_putd(oy + DRAW_SIZE - 1);
    hw_puts(", columns ");
    gt_putd(ox);
    hw_puts("-");
    gt_putd(ox + DRAW_SIZE - 1);
    hw_puts("; console ");
    gt_putd(con_rows);
    hw_puts(" rows of about ");
    gt_putd(row_px);
    hw_puts(" px, these 17 lines end near row ");
    gt_putd(17 * row_px);
    hw_puts("\n");
    hw_puts("GUCDRAW legend: rect 0 is the black square, 1-9 the blocks, left to right, "
            "top to bottom\n");
    for (i = 0; i < 10; i++) {
        hw_puts("GUCDRAW rect ");
        gt_putd(i);
        hw_puts(" x ");
        gt_putd(r[i].x);
        hw_puts(" y ");
        gt_putd(r[i].y);
        hw_puts(" w ");
        gt_putd(r[i].w);
        hw_puts(" h ");
        gt_putd(r[i].h);
        hw_puts(" dword ");
        gt_putx(r[i].color);
        hw_puts(" ");
        hw_puts(i == 0 ? "black" : rgbx ? draw_col[i - 1].swapped : draw_col[i - 1].name);
        hw_puts("\n");
    }
    ppgtt = fmt == 8 && tiling == 0;
    if (ppgtt) {
        bcs_map_ggtt(pl_surf, pl_stride * pl_rows, &mi);
        hw_puts("GUCDRAW plane 1A GGTT ");
        gt_putx(pl_surf);
        hw_puts(" first PTE ");
        put64(mi.first_pte);
        hw_puts(" pages ");
        gt_putd(mi.pages);
        hw_puts(mi.pages == 0 ? ": an entry is not present (or over 32 MiB), no PPGTT mapping" :
                mi.contiguous ? " physically contiguous" : " not physically contiguous");
        hw_puts("\n");
        ppgtt = mi.pages != 0;
    } else {
        hw_puts("GUCDRAW plane 1A is not linear 32 bpp: not drawn through the PPGTT\n");
    }
    if (ppgtt) {
        hw_puts("GUCDRAW PPGTT ");
        gt_putx(HW_DRAW_VA);
        hw_puts(draw_fault ? " mapped, but the blits aim past it (\\kraken\\drawfault)\n" :
                " -> the surface's pages, 4 KiB PTEs present | RW | PAT 3 (uncached); "
                "10 XY_COLOR_BLT through the GuC\n");
    } else {
        hw_puts("GUCDRAW the copy engine fills ordinary memory, the CPU copies it to the screen\n");
    }
    if (!autoexit)
        hw_puts("Photograph the screen, then press a key.\n");
    if (ppgtt) {
        wbinvd();
        res = guc_blit(5, draw_fault ? HW_DRAW_VA + HW_DRAW_MAX : HW_DRAW_VA, pl_stride, r, 10);
        wbinvd();
        if (res != 0) {
            guc_blit_print();
            hw_puts(res == 1 ? "GUCDRAW the copy engine cannot reach the surface through PPGTT\n" :
                    "GUCDRAW the blits into the surface did not complete\n");
        }
    }
    if (res != 0) {
        hw_puts("GUCDRAW FALLBACK: the copy engine fills ordinary memory at ");
        gt_putx(HW_FILL_PA);
        hw_puts(", then the CPU copies it to the screen\n");
        for (i = 0; i < 10; i++) {
            f[i] = r[i];
            f[i].x -= ox;
            f[i].y -= oy;
        }
        wbinvd();
        if (guc_blit(6, HW_FILL_VA, DRAW_SIZE * 4, f, 10) != 0) {
            guc_blit_print();
            hw_puts("GUCDRAW FALLBACK: the blit into ordinary memory failed too; nothing drawn\n");
        } else {
            copied = draw_copy(ox, oy);         /* last: nothing printed after it */
        }
    }
    if (!autoexit)
        key_wait();
    /* After the key (or at once under autoexit): what happened. */
    if (res == 0) {
        guc_blit_print();
        hw_puts("GUCDRAW drawn: 10 XY_COLOR_BLT into plane 1A's surface through the GuC\n");
    } else if (copied >= 0) {
        guc_blit_print();
        hw_puts(copied == 0 ? "GUCDRAW FALLBACK: no usable GOP framebuffer; copied into plane 1A's "
                              "pages (physical addresses from its GGTT entries)\n" :
                copied == 1 ? "GUCDRAW FALLBACK: copied into the GOP framebuffer\n" :
                              "GUCDRAW FALLBACK: copied into the GOP framebuffer, R and B swapped "
                              "for its RGBX format\n");
    }
}

/* ---- the run ---- */

struct saved {
    uint32_t cmd, rcs_bcs_en, bcs_mask, guc_en, guc_mask, hws_pga;
    uint64_t *pte;
};

static int overlaps(uint64_t a, uint64_t e)
{
    return a < ADS_LIM && e > MEM_BASE;
}

/* Reads only: device, BAR0, GOP framebuffer, plane 1A, GuC/HuC status. */
static int look(struct saved *sv)
{
    EFI_GUID gop_guid = EFI_GRAPHICS_OUTPUT_PROTOCOL_GUID;
    EFI_GRAPHICS_OUTPUT_PROTOCOL *gop = NULL;
    uint32_t id = cfg_rd(0x00), lo = cfg_rd(0x10), hi = 0, ctl, stride, rows, surf, wsize, woff;
    uint64_t base, bar2, fb;

    gop_seen = NULL;
    sv->cmd = cfg_rd(0x04) & 0xffff;
    say("GUCBOARD 00:02.0 id ", id);
    if ((id & 0xffff) != 0x8086 || cfg_rd(0x08) >> 24 != 0x03) {
        hw_puts("STOP 00:02.0 is not an Intel display controller\n");
        return 0;
    }
    if ((lo >> 1 & 3) == 2)
        hi = cfg_rd(0x14);
    base = (uint64_t)hi << 32 | (lo & ~0xfu);
    hw_puts("GUCBOARD BAR0 ");
    put64(base);
    say(" PCI command ", sv->cmd);
    if (base == 0) {
        hw_puts("STOP BAR0 is not assigned\n");
        return 0;
    }
    if (!(sv->cmd & 2)) {
        /* No firmware driver enabled it (QEMU: no option ROM); put back at the end. */
        hw_puts("GUCBOARD enabling memory decode\n");
        cfg_wr(0x04, (cfg_rd(0x04) & 0xffff0000u) | sv->cmd | 2);
    }
    bar0 = (volatile uint8_t *)(uintptr_t)base;
    lo = cfg_rd(0x18);
    bar2 = (uint64_t)((lo >> 1 & 3) == 2 ? cfg_rd(0x1c) : 0) << 32 | (lo & ~0xfu);
    if (!EFI_ERROR(bs->LocateProtocol(&gop_guid, NULL, (void **)&gop)) && gop != NULL) {
        gop_seen = gop;
        fb = gop->Mode->FrameBufferBase;
        hw_puts("GUCBOARD GOP framebuffer ");
        put64(fb);
        hw_puts(" size ");
        gt_putx((uint32_t)gop->Mode->FrameBufferSize);
        hw_puts(" mode ");
        gt_putd(gop->Mode->Info->HorizontalResolution);
        hw_puts("x");
        gt_putd(gop->Mode->Info->VerticalResolution);
        hw_puts("\n");
        /* Through the aperture (BAR2) the framebuffer's GGTT offset is fb - BAR2. */
        if (fb >= bar2 && overlaps(fb - bar2, fb - bar2 + gop->Mode->FrameBufferSize)) {
            hw_puts("STOP the GOP framebuffer's GGTT range overlaps 0x04000000-0x05bfffff\n");
            return 0;
        }
    } else {
        hw_puts("GUCBOARD GOP: none\n");
    }
    /*
     * Plane 1A (read only). I: stride units of 64 bytes when linear and 512
     * bytes when tiled (PLANE_CTL bits 12:10), the larger unit when unsure.
     */
    ctl = hw_rd(R_PLANE_CTL_1_A);
    surf = hw_rd(R_PLANE_SURF_1_A) & ~0xfffu;
    stride = (hw_rd(R_PLANE_STRIDE_1_A) & 0xfffu) * ((ctl >> 10 & 7) ? 512u : 64u);
    rows = (hw_rd(R_PLANE_SIZE_1_A) >> 16 & 0x1fffu) + 1;
    pl_ctl = ctl;
    pl_surf = surf;
    pl_stride = stride;
    pl_rows = rows;
    pl_width = (hw_rd(R_PLANE_SIZE_1_A) & 0x1fffu) + 1;
    say("GUCBOARD plane 1A control ", ctl);
    hw_puts("GUCBOARD plane 1A GGTT ");
    gt_putx(surf);
    say(" bytes ", stride * rows);
    if ((ctl & (1u << 31)) && overlaps(surf, (uint64_t)surf + (uint64_t)stride * rows)) {
        hw_puts("STOP plane 1A's GGTT range overlaps 0x04000000-0x05bfffff\n");
        return 0;
    }
    hw_puts("GUCBOARD before any GT write (no forcewake held):\n");
    say("  GUC_STATUS ", hw_rd(R_GUC_STATUS));
    say("  HUC_KERNEL_LOAD_INFO ", hw_rd(R_HUC_LOAD_INFO));
    say("  HUC_STATUS2 ", hw_rd(R_HUC_STATUS2));
    wsize = hw_rd(R_WOPCM_SIZE);
    woff = hw_rd(R_WOPCM_OFFSET);
    say("  GUC_WOPCM_SIZE ", wsize);
    say("  DMA_GUC_WOPCM_OFFSET ", woff);
    /*
     * The WOPCM registers are write-once until reset (Linux v6.1
     * uc/intel_guc_reg.h:55-60, :69-72). Set means a GuC was loaded since
     * the last reset: Linux adopts the locked values (Linux v6.1
     * intel_wopcm.c:196-210, :253-256) and, without GuC wanted, fails with
     * -EIO (uc/intel_uc.c:409-429). Loading with another layout, or leaving ours
     * for the next Linux boot, is not wanted; I: a warm reboot need not
     * clear the lock, so only a full power-off is trusted. I: these reads
     * need no forcewake here: RC6 is off until a driver enables it.
     */
    if ((wsize & 1) || (woff & 1)) {
        hw_puts("STOP WOPCM already locked (a GuC was loaded since the last cold boot);\n"
                "     power off fully and boot the stick again\n");
        return 0;
    }
    return 1;
}

static void forcewake(int on)
{
    uint32_t n;

    hw_wr(R_FW_GT, on ? 0x00010001u : 0x00010000u);
    for (n = 0; n < 4000000u && (hw_rd(R_FW_ACK_GT) & 1) != (uint32_t)on; n++) { }
}

static void save(struct saved *sv)
{
    uint64_t i;
    uint32_t valid = 0;

    sv->rcs_bcs_en = hw_rd(R_RCS_BCS_EN);
    sv->bcs_mask = hw_rd(R_BCS_MASK);
    sv->guc_en = hw_rd(R_GUC_INTR_EN);
    sv->guc_mask = hw_rd(R_GUC_INTR_MASK);
    sv->hws_pga = hw_rd(R_BCS_HWS_PGA);
    for (i = 0; i < PTE_PAGES; i++) {
        sv->pte[i] = hw_rd64(HW_GGTT_OFF + (uint32_t)((MEM_BASE >> 12) + i) * 8);
        valid += sv->pte[i] & 1;
    }
    say("GUCBOARD GGTT entries already valid in the image's range (restored at the end): ", valid);
}

static void wait_clear(uint32_t off, uint32_t bits)
{
    uint32_t n;

    for (n = 0; n < 4000000u && (hw_rd(off) & bits); n++) { }
}

static void restore(const struct saved *sv)
{
    uint64_t i;

    hw_wr(R_GDRST, 1u << 3);                /* GuC back in reset */
    wait_clear(R_GDRST, 1u << 3);
    hw_wr(R_GDRST, 1u << 2);                /* copy engine idle, off the image's memory */
    wait_clear(R_GDRST, 1u << 2);
    hw_wr(R_GUC_INTR_EN, sv->guc_en);
    hw_wr(R_GUC_INTR_MASK, sv->guc_mask);
    hw_wr(R_RCS_BCS_EN, sv->rcs_bcs_en);
    hw_wr(R_BCS_MASK, sv->bcs_mask);
    hw_wr(R_BCS_HWS_PGA, sv->hws_pga);
    for (i = 0; i < PTE_PAGES; i++)
        hw_wr64(HW_GGTT_OFF + (uint32_t)((MEM_BASE >> 12) + i) * 8, sv->pte[i]);
    hw_wr(HW_R_GFX_FLSH_CNTL, 1);
    say("GUCBOARD GuC back in reset: GUC_STATUS ", hw_rd(R_GUC_STATUS));
    say("GUCBOARD GDRST ", hw_rd(R_GDRST));
    forcewake(0);
    cfg_wr(0x04, (cfg_rd(0x04) & 0xffff0000u) | sv->cmd);
}

static void run(EFI_HANDLE image)
{
    struct saved sv;
    struct coh_mode cm;
    EFI_PHYSICAL_ADDRESS mem = MEM_BASE, ads = ADS_BASE;
    EFI_STATUS s;
    uint32_t d;

    if (!look(&sv))
        return;
    s = load_blob(image);
    if (EFI_ERROR(s)) {
        hw_puts("STOP cannot read \\kraken\\guc.bin from the boot volume: status ");
        put64(s);
        hw_puts("\n");
        return;
    }
    say("GUCBOARD \\kraken\\guc.bin bytes ", blob_len);
    s = load_file(image, L"\\kraken\\huc.bin",
                  "GUCBOARD HuC: \\kraken\\huc.bin size is not 128 bytes to 1 MiB, skipped: ",
                  &huc_buf, &huc_len);
    if (s == EFI_NOT_FOUND)
        hw_puts("GUCBOARD HuC: no huc.bin, skipped\n");
    else if (EFI_ERROR(s) && s != EFI_BAD_BUFFER_SIZE)
        say("GUCBOARD HuC: cannot read \\kraken\\huc.bin, skipped: status ", (uint32_t)s);
    if (EFI_ERROR(s))
        huc_len = 0;
    if (!autoexit) {
        hw_puts("Nothing written yet. Photograph this, then press a key to start\n"
                "(or power off to abort).\n");
        key_wait();
    }
    s = bs->AllocatePages(AllocateAddress, EfiLoaderData, MEM_PAGES, &mem);
    if (EFI_ERROR(s)) {
        hw_puts("STOP AllocateAddress 0x04000000-0x051fffff failed: status ");
        put64(s);
        hw_puts("; nothing was written to the GPU\n");
        return;
    }
    s = bs->AllocatePages(AllocateAddress, EfiLoaderData, ADS_PAGES, &ads);
    if (EFI_ERROR(s)) {
        hw_puts("STOP AllocateAddress 0x05200000-0x05bfffff failed: status ");
        put64(s);
        hw_puts("; nothing was written to the GPU\n");
        bs->FreePages(MEM_BASE, MEM_PAGES);
        return;
    }
    s = bs->AllocatePool(EfiLoaderData, PTE_PAGES * 8, (void **)&sv.pte);
    if (EFI_ERROR(s)) {
        hw_puts("STOP AllocatePool failed; nothing was written to the GPU\n");
        bs->FreePages(ADS_BASE, ADS_PAGES);
        bs->FreePages(MEM_BASE, MEM_PAGES);
        return;
    }
    calibrate();
    hw_ms = efi_ms;
    /* GUC_CTL_DEVID: device id << 16 | PCI revision (Linux uc/intel_guc.c:348-353). */
    hw_pci_id_rev = (cfg_rd(0x00) >> 16) << 16 | (cfg_rd(0x08) & 0xffu);
    say("GUCBOARD PCI device id << 16 | revision ", hw_pci_id_rev);
    if (huc_len != 0)
        hw_huc_blob = huc_blob;
    hw_puts("GUCBOARD GT writes start\n");
    forcewake(1);
    save(&sv);
    if (!(sv.cmd & 4))
        cfg_wr(0x04, (cfg_rd(0x04) & 0xffff0000u) | sv.cmd | 4);  /* bus master for the GuC DMA */
    coh_parse("", &cm);
    cm.flush = COH_CLFLUSH;
    d = guc_test("mode=guc", &cm);
    if (d != ~0u)
        draw();
    restore(&sv);
    bs->FreePool(sv.pte);
    bs->FreePages(ADS_BASE, ADS_PAGES);
    bs->FreePages(MEM_BASE, MEM_PAGES);
    hw_puts("GUCBOARD checks ");
    gt_putd(checks);
    hw_puts(" failed ");
    gt_putd(fails);
    if (d == ~0u) {
        hw_puts("; trace not compared (the GuC did not boot)\n");
    } else {
        hw_puts("; trace lines that differ ");
        gt_putd(d);
        hw_puts("\n");
    }
    hw_puts("GUCBOARD DONE\n");
}

EFI_STATUS EFIAPI efi_main(EFI_HANDLE image, EFI_SYSTEM_TABLE *systab)
{
    EFI_FILE_HANDLE f;

    st = systab;
    bs = st->BootServices;
    bs->SetWatchdogTimer(0, 0, 0, NULL);
    autoexit = !EFI_ERROR(open_file(image, L"\\kraken\\autoexit", &f));
    if (autoexit)
        f->Close(f);
    draw_req = !EFI_ERROR(open_file(image, L"\\kraken\\draw", &f));
    if (draw_req)
        f->Close(f);
    draw_fault = !EFI_ERROR(open_file(image, L"\\kraken\\drawfault", &f));
    if (draw_fault)
        f->Close(f);
    pick_mode();
    hw_puts("\nGUCBOARD gfxdev GuC board run\n");
    hw_puts("GUCBOARD console ");
    gt_putd(con_cols);
    hw_puts("x");
    gt_putd(con_rows);
    hw_puts(autoexit ? "\n" : ", a key after each screenful\n");
    run(image);
    if (autoexit && !EFI_ERROR(open_file(image, L"\\kraken\\again", &f))) {
        /* Smoke test only: the checks before any GT write, after our own load. */
        struct saved sv;

        f->Close(f);
        hw_puts("GUCBOARD again\n");
        look(&sv);
    }
    if (!autoexit) {
        hw_puts("Press a key to return to the firmware.\n");
        key_wait();
    }
    return EFI_SUCCESS;
}
