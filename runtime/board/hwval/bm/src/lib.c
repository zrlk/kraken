/* Bare-metal kit: memory, text, console, keys, files, CRC32, screen digest. */
#include "bm.h"
#include "font5x7.h"

EFI_SYSTEM_TABLE *ST;
EFI_BOOT_SERVICES *BS;
EFI_HANDLE IMG;

void *memset(void *d, int c, unsigned long long n)
{
    u8 *p = d;
    while (n--)
        *p++ = (u8)c;
    return d;
}
void *memcpy(void *d, const void *s, unsigned long long n)
{
    u8 *p = d;
    const u8 *q = s;
    while (n--)
        *p++ = *q++;
    return d;
}
int memcmp(const void *a, const void *b, unsigned long long n)
{
    const u8 *p = a, *q = b;
    for (; n; n--, p++, q++)
        if (*p != *q)
            return *p < *q ? -1 : 1;
    return 0;
}
u64 bm_strlen(const char *s)
{
    u64 n = 0;
    while (s[n])
        n++;
    return n;
}

/* ---- text ---- */
void tb_init(struct tbuf *t, char *mem, u64 cap) { t->p = mem; t->n = 0; t->cap = cap; if (cap) mem[0] = 0; }
void tb_c(struct tbuf *t, char c)
{
    if (t->n + 1 < t->cap) {
        t->p[t->n++] = c;
        t->p[t->n] = 0;
    }
}
void tb_s(struct tbuf *t, const char *s) { while (*s) tb_c(t, *s++); }
void tb_u(struct tbuf *t, u64 v)
{
    char b[24];
    int n = 0;
    do b[n++] = (char)('0' + v % 10); while (v /= 10);
    while (n) tb_c(t, b[--n]);
}
void tb_i(struct tbuf *t, i64 v)
{
    if (v < 0) { tb_c(t, '-'); tb_u(t, (u64)(-(v + 1)) + 1); }
    else tb_u(t, (u64)v);
}
void tb_h(struct tbuf *t, u64 v, int digits)
{
    for (int i = (digits - 1) * 4; i >= 0; i -= 4)
        tb_c(t, "0123456789abcdef"[(v >> i) & 15]);
}
void tb_x(struct tbuf *t, u64 v, int digits) { tb_s(t, "0x"); tb_h(t, v, digits); }
void tb_kv(struct tbuf *t, const char *k, u64 v) { tb_s(t, k); tb_s(t, ": "); tb_u(t, v); tb_c(t, '\n'); }
void tb_kx(struct tbuf *t, const char *k, u64 v) { tb_s(t, k); tb_s(t, ": "); tb_x(t, v, 16); tb_c(t, '\n'); }
void tb_ks(struct tbuf *t, const char *k, const char *v) { tb_s(t, k); tb_s(t, ": "); tb_s(t, v); tb_c(t, '\n'); }

/* ---- console ---- */
void con_s(const char *s)
{
    CHAR16 w[260];
    int n = 0;
    while (*s) {
        if (*s == '\n') w[n++] = '\r';
        w[n++] = (CHAR16)(u8)*s++;
        if (n >= 256) { w[n] = 0; ST->ConOut->OutputString(ST->ConOut, w); n = 0; }
    }
    w[n] = 0;
    if (n) ST->ConOut->OutputString(ST->ConOut, w);
}
void con_flush_tb(const struct tbuf *t, u64 from)
{
    char line[200];
    u64 k = 0;
    for (u64 i = from; i < t->n; i++) {
        line[k++] = t->p[i];
        if (t->p[i] == '\n' || k == sizeof line - 1) { line[k] = 0; con_s(line); k = 0; }
    }
    if (k) { line[k] = 0; con_s(line); }
}
void drain_keys(void)
{
    EFI_INPUT_KEY k;
    while (!EFI_ERROR(ST->ConIn->ReadKeyStroke(ST->ConIn, &k))) { }
}
int wait_key(u64 timeout_s)
{
    EFI_EVENT ev[2];
    UINTN n = 1, idx = 0;
    EFI_INPUT_KEY k;
    ev[0] = ST->ConIn->WaitForKey;
    if (timeout_s && !EFI_ERROR(BS->CreateEvent(EVT_TIMER, 0, NULL, NULL, &ev[1]))) {
        BS->SetTimer(ev[1], TimerRelative, timeout_s * 10000000ULL);
        n = 2;
    }
    for (;;) {
        if (EFI_ERROR(BS->WaitForEvent(n, ev, &idx))) { idx = 1; break; }
        if (idx == 1) break;
        if (!EFI_ERROR(ST->ConIn->ReadKeyStroke(ST->ConIn, &k))) break;
    }
    if (n == 2) BS->CloseEvent(ev[1]);
    if (idx == 1) return -1;
    if (k.ScanCode == SCAN_ESC) return 0x1b;
    return k.UnicodeChar;
}

/* ---- files on the boot stick ---- */
void ascii_to_c16(CHAR16 *dst, const char *src, u64 cap)
{
    u64 i = 0;
    for (; src[i] && i + 1 < cap; i++) dst[i] = (CHAR16)(u8)src[i];
    dst[i] = 0;
}
EFI_STATUS bm_open_root(EFI_FILE_HANDLE *root)
{
    EFI_GUID lig = EFI_LOADED_IMAGE_PROTOCOL_GUID, fsg = EFI_SIMPLE_FILE_SYSTEM_PROTOCOL_GUID;
    EFI_LOADED_IMAGE_PROTOCOL *li;
    EFI_SIMPLE_FILE_SYSTEM_PROTOCOL *fs;
    EFI_STATUS s = BS->HandleProtocol(IMG, &lig, (void **)&li);
    if (EFI_ERROR(s)) return s;
    /* Only the volume this image was loaded from. */
    s = BS->HandleProtocol(li->DeviceHandle, &fsg, (void **)&fs);
    if (EFI_ERROR(s)) return s;
    return fs->OpenVolume(fs, root);
}
EFI_STATUS bm_mkdir(EFI_FILE_HANDLE parent, const CHAR16 *name, EFI_FILE_HANDLE *dir)
{
    return parent->Open(parent, dir, (CHAR16 *)name,
                        EFI_FILE_MODE_READ | EFI_FILE_MODE_WRITE | EFI_FILE_MODE_CREATE, EFI_FILE_DIRECTORY);
}
EFI_STATUS bm_write_file(EFI_FILE_HANDLE dir, const CHAR16 *name, const void *buf, u64 n)
{
    EFI_FILE_HANDLE f;
    const UINT64 mode = EFI_FILE_MODE_READ | EFI_FILE_MODE_WRITE | EFI_FILE_MODE_CREATE;
    EFI_STATUS s = dir->Open(dir, &f, (CHAR16 *)name, mode, 0);
    if (EFI_ERROR(s)) return s;
    /* Replace an older file of the same name: delete (closes the handle), create again. */
    f->Delete(f);
    s = dir->Open(dir, &f, (CHAR16 *)name, mode, 0);
    if (EFI_ERROR(s)) return s;
    const u8 *p = buf;
    while (n) {
        UINTN k = n > (1u << 20) ? (1u << 20) : (UINTN)n;
        UINTN w = k;
        s = f->Write(f, &w, (void *)p);
        if (EFI_ERROR(s)) break;
        if (w != k) { s = EFI_DEVICE_ERROR; break; }
        p += k;
        n -= k;
    }
    EFI_STATUS s2 = f->Flush(f);
    f->Close(f);
    return EFI_ERROR(s) ? s : s2;
}
EFI_STATUS bm_read_file(EFI_FILE_HANDLE dir, const CHAR16 *name, void *buf, u64 cap, u64 *n)
{
    EFI_FILE_HANDLE f;
    EFI_STATUS s = dir->Open(dir, &f, (CHAR16 *)name, EFI_FILE_MODE_READ, 0);
    *n = 0;
    if (EFI_ERROR(s)) return s;
    u8 *p = buf;
    for (;;) {
        UINTN k = cap - *n;
        if (k == 0) break;
        s = f->Read(f, &k, p + *n);
        if (EFI_ERROR(s) || k == 0) break;
        *n += k;
    }
    f->Close(f);
    return s;
}
static void two(char *p, u32 v) { p[0] = (char)('0' + v / 10 % 10); p[1] = (char)('0' + v % 10); }
EFI_STATUS bm_results_dir(EFI_FILE_HANDLE *dir, char *stamp, u64 cap)
{
    EFI_FILE_HANDLE root, kr;
    EFI_TIME t;
    char name[32] = "bm-00000000-000000";
    CHAR16 w[40];
    EFI_STATUS s = bm_open_root(&root);
    if (EFI_ERROR(s)) return s;
    s = bm_mkdir(root, L"kraken", &kr);
    root->Close(root);
    if (EFI_ERROR(s)) return s;
    if (!EFI_ERROR(ST->RuntimeServices->GetTime(&t, NULL))) {
        two(name + 3, t.Year / 100); two(name + 5, t.Year % 100); two(name + 7, t.Month); two(name + 9, t.Day);
        two(name + 12, t.Hour); two(name + 14, t.Minute); two(name + 16, t.Second);
    }
    /* A second run within the same second (or without a clock) gets -2, -3, ... */
    for (int k = 1; k < 100; k++) {
        EFI_FILE_HANDLE probe;
        char nm[32];
        memcpy(nm, name, 19);
        if (k > 1) { nm[18] = '-'; nm[19] = (char)('0' + k / 10); nm[20] = (char)('0' + k % 10); nm[21] = 0; }
        ascii_to_c16(w, nm, 40);
        if (!EFI_ERROR(kr->Open(kr, &probe, w, EFI_FILE_MODE_READ, 0))) { probe->Close(probe); continue; }
        s = bm_mkdir(kr, w, dir);
        if (!EFI_ERROR(s)) {
            u64 i = 0;
            for (; nm[i] && i + 1 < cap; i++) stamp[i] = nm[i];
            stamp[i] = 0;
        }
        kr->Close(kr);
        return s;
    }
    kr->Close(kr);
    return EFI_ACCESS_DENIED;
}
u32 crc32(const void *buf, u64 n)
{
    const u8 *p = buf;
    u32 c = 0xFFFFFFFFu;
    while (n--) {
        c ^= *p++;
        for (int k = 0; k < 8; k++) c = (c >> 1) ^ (0xEDB88320u & (0u - (c & 1)));
    }
    return ~c;
}

/* ---- memory ---- */
u64 bm_alloc_pages(u64 n)
{
    EFI_PHYSICAL_ADDRESS a = 0;
    if (EFI_ERROR(BS->AllocatePages(AllocateAnyPages, EfiLoaderData, n, &a))) return 0;
    memset((void *)a, 0, n * 4096);
    return a;
}

/* ---- large-font screen digest ---- */
#define DG_ROWS 30
#define DG_COLS 40
static char dg[DG_ROWS][DG_COLS + 1];
static int dg_n;
void dg_reset(void) { dg_n = 0; }
void dg_line(const char *s)
{
    if (dg_n >= DG_ROWS) return;
    int i = 0;
    for (; s[i] && i < DG_COLS; i++) {
        char c = s[i];
        if (c >= 'a' && c <= 'z') c = (char)(c - 32);
        dg[dg_n][i] = c;
    }
    dg[dg_n][i] = 0;
    dg_n++;
}
u64 dg_text(char *out, u64 cap)
{
    struct tbuf t;
    tb_init(&t, out, cap);
    for (int r = 0; r < dg_n; r++) { tb_s(&t, dg[r]); tb_c(&t, '\n'); }
    return t.n;
}
int dg_show(void)
{
    EFI_GUID gg = EFI_GRAPHICS_OUTPUT_PROTOCOL_GUID;
    EFI_GRAPHICS_OUTPUT_PROTOCOL *gop;
    if (EFI_ERROR(BS->LocateProtocol(&gg, NULL, (void **)&gop)) || !gop->Mode || !gop->Mode->Info) return 0;
    u32 W = gop->Mode->Info->HorizontalResolution, H = gop->Mode->Info->VerticalResolution;
    int rows = dg_n ? dg_n : 1;
    /* A cell is 6 x 10 font pixels (5 x 7 glyph, gaps); scale to fill the screen. */
    u32 s = W / (6 * DG_COLS + 4);
    if (H / (10 * rows + 2) < s) s = H / (10 * rows + 2);
    if (s < 1) s = 1;
    u64 bytes = (u64)W * H * 4;
    u64 pages = (bytes + 4095) / 4096;
    u32 *fb = (u32 *)bm_alloc_pages(pages);
    if (!fb) return 0;
    for (u64 i = 0; i < (u64)W * H; i++) fb[i] = 0x00000000; /* black */
    for (int r = 0; r < dg_n; r++) {
        for (int c = 0; dg[r][c]; c++) {
            const u8 *g = font5x7_glyph(dg[r][c]);
            for (int y = 0; y < 7; y++)
                for (int x = 0; x < 5; x++) {
                    if (!(g[y] >> (4 - x) & 1)) continue;
                    u32 px0 = (u32)(2 + c * 6 + x) * s, py0 = (u32)(1 + r * 10 + y) * s;
                    for (u32 dy = 0; dy < s; dy++)
                        for (u32 dx = 0; dx < s; dx++) {
                            u64 X = px0 + dx, Y = py0 + dy;
                            if (X < W && Y < H) fb[Y * W + X] = 0x00FFFFFF; /* white */
                        }
                }
        }
    }
    EFI_STATUS st = gop->Blt(gop, (EFI_GRAPHICS_OUTPUT_BLT_PIXEL *)fb, EfiBltBufferToVideo, 0, 0, 0, 0, W, H, 0);
    BS->FreePages((EFI_PHYSICAL_ADDRESS)(u64)fb, pages);
    return !EFI_ERROR(st);
}
