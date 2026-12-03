/*
 * gfxdev test guest: copy engine (BCS) with execlist submission, modes
 * mode=bcs* (t7). Memory (guest physical; the GGTT maps it 1:1):
 *   0x04000000 global HWSP          0x04010000/0x04014000 contexts (LRCA)
 *   0x04020000/0x04021000 rings     0x04030000/0x04031000 batches
 *   0x04100000 PPGTT tables         0x04200000..0x043fffff PPGTT 4 KiB window
 * PPGTT: VA 0x10000000+ -> 0x04200000+ (4 KiB pages), VA 0x20000000+ ->
 * the t1 surface at 0x02000000 (2 MiB pages).
 * Register facts: README.md of tools/gfxdev and src/bcs.h.
 */
#include <stdint.h>

#include "coh.h"
#include "hw.h"

#define BCS(r)          (0x22000u + (r))
#define R_HWS_PGA       BCS(0x080)
#define R_HWSTAM        BCS(0x098)
#define R_MI_MODE       BCS(0x09c)
#define R_IMR           BCS(0x0a8)
#define R_RING_TAIL     BCS(0x030)
#define R_RING_HEAD     BCS(0x034)
#define R_ELSP          BCS(0x230)
#define R_EL_STATUS     BCS(0x234)
#define R_EL_STATUS_HI  BCS(0x238)
#define R_GFX_MODE      BCS(0x29c)
#define R_CSB_PTR       BCS(0x3a0)
#define R_SQ            BCS(0x510)
#define R_EL_CONTROL    BCS(0x550)
#define R_GT_DW0        0x190018u
#define R_RCS_BCS_EN    0x190030u
#define R_IDENTITY0     0x190060u
#define R_SELECTOR0     0x190070u
#define R_BCS_MASK      0x1900a0u
#define R_GDRST         0x941cu
#define R_FW_GT         0xa188u
#define R_FW_ACK_GT     0x130044u

#define HWSP    0x04000000u
#define LRCA    0x04010000u
#define LRCA2   0x04014000u
#define RING    0x04020000u
#define RING2   0x04021000u
#define BB1     0x04030000u
#define BB2     0x04031000u
#define PML4    0x04100000u
#define WIN_PA  0x04200000u
#define WIN_VA  0x10000000u
#define SCR_VA  0x20000000u     /* the t1 surface through the PPGTT */

#define DST_VA  WIN_VA                  /* fill target, 256 px x 64 */
#define CPY_VA  (WIN_VA + 0x80000u)     /* copy target */
#define SRC_VA  (WIN_VA + 0x100000u)    /* copy source, 256 x 128 px */
#define VA2PA(v) (WIN_PA + ((v) - WIN_VA))
#define PITCH   1024u

#define EV_USER  (1u << 0)
#define EV_FLUSH (1u << 4)
#define EV_CTXSW (1u << 8)
#define EV_SEMA  (1u << 11)
#define EV_CAT   (1u << 15)
#define IRQS     (EV_USER | (1u << 3) | EV_FLUSH | EV_CTXSW | EV_SEMA | EV_CAT)

static volatile uint32_t vec_seen;
static int tick_mode;

static uint32_t m32(uint32_t a) { return *(volatile uint32_t *)(uintptr_t)a; }
static void s32(uint32_t a, uint32_t v) { *(volatile uint32_t *)(uintptr_t)a = v; }
static void s64(uint32_t a, uint64_t v) { s32(a, (uint32_t)v); s32(a + 4, (uint32_t)(v >> 32)); }
static void zero(uint32_t a, uint32_t n) { while (n) { s32(a, 0); a += 4; n -= 4; } }

/* GT part of the MSI handler (called with the master interrupt off). */
void bcs_isr(void)
{
    uint32_t id;

    hw_wr(R_SELECTOR0, 1u << 15);
    id = hw_rd(R_IDENTITY0);
    if (id & (1u << 31)) {
        vec_seen |= id & 0xffff;
        hw_wr(R_IDENTITY0, 1u << 31);
    }
    hw_wr(R_GT_DW0, 1u << 15);
}

/*
 * Linux-like engine init: forcewake, reset, mode, status page, interrupts.
 * The forcewake ack and the reset are polled, as hardware needs (Linux v6.1
 * intel_uncore.c:254, gt/intel_reset.c:278); the model completes both at
 * once.
 */
static void engine_init(void)
{
    uint32_t a, n;

    hw_wr(R_FW_GT, 0x00010001u);
    for (n = 0; n < 4000000u && !(hw_rd(R_FW_ACK_GT) & 1); n++) { }
    hw_check("BCS forcewake ack", hw_rd(R_FW_ACK_GT) & 1, 1);
    hw_wr(R_GDRST, 1u << 2);
    for (n = 0; n < 4000000u && (hw_rd(R_GDRST) & (1u << 2)); n++) { }
    hw_check("BCS GDRST done", hw_rd(R_GDRST), 0);
    hw_wr(R_HWSTAM, 0xffffffffu);
    hw_wr(R_GFX_MODE, 0x00080008u);                 /* masked: disable legacy mode */
    hw_wr(R_MI_MODE, 0x01000000u);                  /* masked: clear stop rings */
    zero(HWSP, 4096);
    hw_wr(R_HWS_PGA, HWSP);
    hw_wr(R_CSB_PTR, 0xffff0b0bu);
    hw_wr(R_RCS_BCS_EN, IRQS << 16 | IRQS);
    hw_wr(R_BCS_MASK, ~(IRQS << 16));
    hw_wr(R_IMR, ~IRQS);
    hw_check("BCS GFX_MODE", hw_rd(R_GFX_MODE), 8);
    hw_check("BCS EXECLIST_STATUS idle", hw_rd(R_EL_STATUS), 1);
    hw_check("BCS MI_MODE rings idle", hw_rd(R_MI_MODE), 0x200);
    /* GGTT: map the engine's memory 1:1. */
    for (a = HWSP; a < WIN_PA + 0x200000u; a += 4096)
        hw_wr64(HW_GGTT_OFF + (a >> 12) * 8, (uint64_t)a | 1);
    hw_wr(HW_R_GFX_FLSH_CNTL, 1);
}

/* 4-level PPGTT: PML4 -> PDPT -> PD; 4 KiB window and 2 MiB surface pages. */
static void ppgtt_init(void)
{
    uint32_t pdpt = PML4 + 0x1000, pd = PML4 + 0x2000, pt = PML4 + 0x3000, i;

    zero(PML4, 0x4000);
    s64(PML4, (uint64_t)pdpt | 3);
    s64(pdpt, (uint64_t)pd | 3);
    s64(pd + 8 * (WIN_VA >> 21), (uint64_t)pt | 3);
    for (i = 0; i < 512; i++)
        s64(pt + 8 * i, (uint64_t)(WIN_PA + i * 4096) | 3);
    for (i = 0; i < 4; i++)                         /* bit 7: 2 MiB page */
        s64(pd + 8 * ((SCR_VA >> 21) + i), (uint64_t)(HW_SURF_PA + i * 0x200000u) | 0x83);
}

/*
 * Logical ring context: CSFE execlist layout (README References T8), as
 * Linux builds a first context (no default state) for a graphics 12 copy
 * engine: the state page zeroed, gen12_xcs_offsets (gt/intel_lrc.c:
 * 227-257) as two MI_LOAD_REGISTER_IMM blocks (13 and 9 registers, posted,
 * CS MMIO; set_offsets :49-106), closed with MI_BATCH_BUFFER_END | 1; the
 * context control inhibits the engine state restore (init_common_regs
 * :841-866, __lrc_init_regs :924-951). The MI_MODE name at dword 0x60
 * (lrc_ring_mi_mode) lies past the end and is not executed.
 */
static void lrc_init(uint32_t lrca, uint32_t ring, uint32_t tail)
{
    static const uint16_t names[][2] = {
        { 2, 0x244 }, { 4, 0x034 }, { 6, 0x030 }, { 8, 0x038 }, { 0xa, 0x03c },
        { 0xc, 0x168 }, { 0xe, 0x140 }, { 0x10, 0x110 }, { 0x12, 0x1c0 },
        { 0x14, 0x1c4 }, { 0x16, 0x1c8 }, { 0x18, 0x180 }, { 0x1a, 0x2b4 },
        { 0x22, 0x3a8 }, { 0x24, 0x28c }, { 0x26, 0x288 },
        { 0x28, 0x284 }, { 0x2a, 0x280 }, { 0x2c, 0x27c }, { 0x2e, 0x278 },
        { 0x30, 0x274 }, { 0x32, 0x270 }, { 0x60, 0x09c },
    };
    uint32_t s = lrca + 4096, i;

    zero(lrca, 2 * 4096);                           /* PPHWSP and the state page */
    s32(s + 4 * 0x01, 0x11081019u);                 /* LRI(13) | CS MMIO | FORCE_POSTED */
    s32(s + 4 * 0x21, 0x11081011u);                 /* LRI(9) | CS MMIO | FORCE_POSTED */
    for (i = 0; i < sizeof(names) / sizeof(names[0]); i++)
        s32(s + 4 * names[i][0], 0x22000u + names[i][1]);
    s32(s + 4 * 0x34, (0x0au << 23) | 1u);          /* MI_BATCH_BUFFER_END | 1 */
    s32(s + 4 * 0x03, 0x00090009u);                 /* inhibit sync switch, engine restore */
    s32(s + 4 * 0x05, 0);                           /* head */
    s32(s + 4 * 0x07, tail);
    s32(s + 4 * 0x09, ring);
    s32(s + 4 * 0x0b, 1);                           /* 1 page, enabled */
    s32(s + 4 * 0x33, PML4);                        /* PDP0 LDW: PML4 */
}

/* Ring writer. */
static uint32_t rp, rbase;
static void ring_begin(uint32_t r) { rbase = rp = r; zero(r, 4096); }
static void emit(uint32_t v) { s32(rp, v); rp += 4; }
static uint32_t ring_end(void) { if ((rp - rbase) & 4) emit(0); return rp - rbase; }

static uint64_t desc(uint32_t lrca, uint32_t swid, int ppgtt)
{
    /* valid, legacy 64-bit addressing, PPGTT, SW context ID, class 3 */
    return (uint64_t)lrca | 1 | (3u << 3) | (ppgtt ? 1u << 8 : 0) |
           ((uint64_t)swid << 37) | (3ull << 61);
}

static void color_blt(uint32_t base, uint32_t pitch, uint32_t x1, uint32_t y1,
                      uint32_t x2, uint32_t y2, uint32_t color, uint32_t rop)
{
    emit((2u << 29) | (0x50u << 22) | (3u << 20) | 5);  /* XY_COLOR_BLT, 32 bpp */
    emit((3u << 24) | (rop << 16) | pitch);
    emit(y1 << 16 | x1);
    emit(y2 << 16 | x2);
    emit(base);
    emit(0);
    emit(color);
}

static void fast_copy(uint32_t dst, uint32_t dpitch, uint32_t x1, uint32_t y1,
                      uint32_t x2, uint32_t y2, uint32_t src, uint32_t spitch)
{
    emit((2u << 29) | (0x42u << 22) | 8);           /* XY_FAST_COPY_BLT */
    emit((3u << 24) | dpitch);                      /* 32 bpp, linear */
    emit(y1 << 16 | x1);
    emit(y2 << 16 | x2);
    emit(dst);
    emit(0);
    emit(0);                                        /* source (0,0) */
    emit(spitch);
    emit(src);
    emit(0);
}

/* Submit one or two contexts and wait until the engine is idle again. */
static void submit(uint64_t d0, uint64_t d1, int via_elsp)
{
    uint32_t i, n;

    vec_seen = 0;
    for (i = 0; i < 16; i++) {
        uint64_t d = i == 0 ? d0 : i == 1 ? d1 : 0;
        if (via_elsp) {
            if (i < 8) { hw_wr(R_ELSP, (uint32_t)d); hw_wr(R_ELSP, (uint32_t)(d >> 32)); }
        } else if (i < 8) {
            hw_wr(R_SQ + 8 * i, (uint32_t)d);
            hw_wr(R_SQ + 8 * i + 4, (uint32_t)(d >> 32));
        }
    }
    hw_wr(R_EL_CONTROL, 1);
    if (tick_mode)
        hw_check("BCS tick: Load pending before the tick", hw_rd(R_EL_STATUS) & 0x40000009u,
                 0x40000008u);
    for (n = 0; n < 400000 && !(hw_rd(R_EL_STATUS) & 1); n++) { }
    hw_check("BCS engine idle again", hw_rd(R_EL_STATUS) & 1, 1);
    for (n = 0; n < 200000 && !(vec_seen & EV_CTXSW); n++) (void)hw_rd(R_EL_STATUS);
}

static uint32_t src_px(uint32_t i, uint32_t j)
{
    /* Mirrored in test/expected.py (bcs). */
    return ((i * 7) & 0xff) << 16 | ((j * 3) & 0xff) << 8 | ((i + j) & 0xff);
}

static int rect_is(uint32_t pa, uint32_t pitch, uint32_t x1, uint32_t y1, uint32_t x2,
                   uint32_t y2, uint32_t w, uint32_t h, uint32_t in, uint32_t out)
{
    uint32_t x, y;

    for (y = 0; y < h; y++)
        for (x = 0; x < w; x++) {
            int inside = x >= x1 && x < x2 && y >= y1 && y < y2;
            if (m32(pa + y * pitch + x * 4) != (inside ? in : out)) return 0;
        }
    return 1;
}

static void test_fill(void)
{
    uint64_t q;

    zero(VA2PA(DST_VA), PITCH * 64);
    ring_begin(RING);
    color_blt(DST_VA, PITCH, 16, 8, 80, 40, 0x00336699u, 0xf0);
    emit((0x26u << 23) | (1u << 21) | (1u << 14) | (1u << 8) | 2);  /* flush, store idx, notify */
    emit(0x100 | 4);
    emit(0);
    emit(0xc0ffeeu);
    emit(0x02u << 23);                              /* MI_USER_INTERRUPT */
    lrc_init(LRCA, RING, ring_end());
    submit(desc(LRCA, 5, 1), 0, 0);
    hw_check("BCS fill: rectangle only", rect_is(VA2PA(DST_VA), PITCH, 16, 8, 80, 40, 96, 48,
                                                 0x00336699u, 0), 1);
    hw_check("BCS flush post-sync store", m32(HWSP + 0x100), 0xc0ffeeu);
    hw_check("BCS interrupts user/flush/ctxsw", vec_seen & (EV_USER | EV_FLUSH | EV_CTXSW),
             EV_USER | EV_FLUSH | EV_CTXSW);
    hw_check("BCS CSB write pointer", m32(HWSP + 0x2f * 4), 1);
    q = m32(HWSP + 0x40) | (uint64_t)m32(HWSP + 0x44) << 32;
    hw_check("BCS CSB idle->active lo", (uint32_t)q, (5u << 15) | (3u << 3) | 1);
    hw_check("BCS CSB idle->active hi", (uint32_t)(q >> 32), 0x7ffu << 15);
    hw_check("BCS CSB active->idle lo", m32(HWSP + 0x48), (0x7ffu << 15) | (3u << 3));
    hw_check("BCS CSB active->idle hi", m32(HWSP + 0x4c), 5u << 15);
    hw_check("BCS head written back", m32(LRCA + 4096 + 5 * 4), m32(LRCA + 4096 + 7 * 4));
    hw_check("BCS RING_HEAD = tail", hw_rd(R_RING_HEAD), hw_rd(R_RING_TAIL));
    hw_check("BCS EXECLIST_STATUS hi (last ctx)", hw_rd(R_EL_STATUS_HI),
             (uint32_t)(desc(LRCA, 5, 1) >> 32));
}

static void write_src(const struct coh_mode *cm)
{
    uint32_t i, j;
    volatile uint32_t *p = (volatile uint32_t *)VA2PA(SRC_VA);

    for (j = 0; j < 128; j++)
        for (i = 0; i < 256; i++)
            coh_store(cm, p + j * 256 + i, src_px(i, j));
    coh_flush(cm, p, 256 * 128 * 4);
}

static void test_copy_batch(void)
{
    uint32_t x, y, ok = 1;

    zero(VA2PA(CPY_VA), PITCH * 32);
    ring_begin(RING);
    emit((0x31u << 23) | 1);                        /* first-level batch (GGTT) */
    emit(BB1);
    emit(0);
    lrc_init(LRCA, RING, ring_end());
    ring_begin(BB1);
    emit((0x31u << 23) | (1u << 22) | (1u << 8) | 1);   /* second level, PPGTT */
    emit(BB2);
    emit(0);
    emit((0x20u << 23) | (1u << 22) | 2);           /* MI_STORE_DATA_IMM, GGTT */
    emit(HWSP + 0x200);
    emit(0);
    emit(0x5a5au);
    emit(0x0au << 23);
    /* BB2 lives in the PPGTT window; write it there. */
    ring_begin(VA2PA(WIN_VA + 0x1f0000u));
    fast_copy(CPY_VA, PITCH, 16, 0, 80, 32, SRC_VA, PITCH);
    emit((2u << 29) | (0x44u << 22) | (2u << 19) | 9);  /* XY_FAST_COLOR_BLT 32 bpp */
    emit(PITCH - 1);
    emit(31u << 16 | 0);
    emit(32u << 16 | 16);
    emit(CPY_VA);
    emit(0);
    emit(0);
    emit(0x00abcdefu);
    emit(0); emit(0); emit(0);
    emit(0x0au << 23);
    /* Patch the second-level address to its PPGTT address. */
    s32(BB1 + 4, WIN_VA + 0x1f0000u);
    submit(desc(LRCA, 6, 1), 0, 0);
    for (y = 0; y < 32; y++)
        for (x = 0; x < 96; x++) {
            uint32_t want = x >= 16 && x < 80 ? src_px(x - 16, y) : 0;
            if (y == 31 && x < 16) want = 0x00abcdefu;
            if (m32(VA2PA(CPY_VA) + y * PITCH + x * 4) != want) ok = 0;
        }
    hw_check("BCS batch: fast copy + fast color", ok, 1);
    hw_check("BCS batch: store after the second level", m32(HWSP + 0x200), 0x5a5au);
}

static void test_two_elements(void)
{
    zero(VA2PA(DST_VA), PITCH);
    ring_begin(RING);
    color_blt(DST_VA, PITCH, 0, 0, 4, 1, 0x11, 0xf0);
    lrc_init(LRCA, RING, ring_end());
    ring_begin(RING2);
    color_blt(DST_VA, PITCH, 4, 0, 8, 1, 0x22, 0xf0);
    lrc_init(LRCA2, RING2, ring_end());
    submit(desc(LRCA, 1, 1), desc(LRCA2, 2, 1), 1);
    hw_check("BCS two contexts ran", m32(VA2PA(DST_VA)) | m32(VA2PA(DST_VA) + 16) << 8, 0x2211);
    /* Entries 0-1 fill, 2-3 copy, 4-6 here: idle->active, switch, active->idle. */
    hw_check("BCS CSB write pointer after 7 entries", m32(HWSP + 0x2f * 4), 6);
    hw_check("BCS element switch lo (to ctx 2)", m32(HWSP + 0x40 + 8 * 5),
             (2u << 15) | (3u << 3));
    hw_check("BCS element switch hi (away ctx 1)", m32(HWSP + 0x44 + 8 * 5), 1u << 15);
}

/*
 * Linux 6.1's request tail with MI_ARB_ON_OFF and the preemption busywait
 * (gt/gen8_engine_cs.c:632-647, :685-702), after a semaphore that holds the
 * context on the engine until the guest writes 1 to SEM.
 */
#define SEM      (HWSP + 0x200u)
#define SEM_OUT  (HWSP + 0x204u)
#define PREEMPT  (HWSP + 0x208u)
static void test_semaphore(void)
{
    uint32_t n;

    s32(SEM, 0); s32(SEM_OUT, 0); s32(PREEMPT, 0);
    ring_begin(RING);
    emit((0x08u << 23) | 1);                        /* MI_ARB_ON_OFF enable */
    emit((0x1cu << 23) | (1u << 22) | (1u << 15) | (4u << 12) | 2);  /* until SEM == 1 */
    emit(1); emit(SEM); emit(0);
    emit((0x08u << 23) | 0);                        /* MI_ARB_ON_OFF disable */
    emit((0x20u << 23) | (1u << 22) | 2);           /* SDI SEM_OUT */
    emit(SEM_OUT); emit(0); emit(0x5eu);
    emit(0x02u << 23);                              /* MI_USER_INTERRUPT */
    emit((0x08u << 23) | 1);
    emit(0x05u << 23);                              /* MI_ARB_CHECK */
    emit((0x1cu << 23) | (1u << 22) | (1u << 15) | (4u << 12) | 3);  /* PREEMPT == 0 */
    emit(0); emit(PREEMPT); emit(0); emit(0);
    emit(0x05u << 23);
    emit(0);
    lrc_init(LRCA, RING, ring_end());
    vec_seen = 0;
    hw_wr(R_SQ, (uint32_t)desc(LRCA, 9, 1));
    hw_wr(R_SQ + 4, (uint32_t)(desc(LRCA, 9, 1) >> 32));
    for (n = 1; n < 8; n++) { hw_wr(R_SQ + 8 * n, 0); hw_wr(R_SQ + 8 * n + 4, 0); }
    hw_wr(R_EL_CONTROL, 1);
    hw_spin(20000);                                 /* several engine ticks */
    hw_check("BCS semaphore: context still active", hw_rd(R_EL_STATUS) & 0x81u, 0x80u);
    hw_check("BCS semaphore: nothing after the wait ran", m32(SEM_OUT), 0);
    hw_check("BCS semaphore wait interrupt", vec_seen & EV_SEMA, EV_SEMA);
    s32(SEM, 1);
    for (n = 0; n < 400000 && !(hw_rd(R_EL_STATUS) & 1); n++) { }
    hw_check("BCS semaphore released: idle", hw_rd(R_EL_STATUS) & 1, 1);
    hw_check("BCS semaphore released: SDI ran", m32(SEM_OUT), 0x5eu);
    for (n = 0; n < 200000 && !(vec_seen & EV_USER); n++) (void)hw_rd(R_EL_STATUS);
    hw_check("BCS semaphore released: user interrupt", vec_seen & EV_USER, EV_USER);
}

/* Blit onto the live surface through the PPGTT, then flip (expected.py bcs). */
static void test_scanout(void)
{
    uint32_t n;

    ring_begin(RING);
    color_blt(SCR_VA, 7680, 100, 100, 500, 300, 0x00ff0000u, 0xf0);
    fast_copy(SCR_VA, 7680, 600, 400, 856, 528, SRC_VA, PITCH);
    emit((0x26u << 23) | (1u << 8) | 2);            /* flush + notify */
    emit(0);
    emit(0);
    emit(0);
    lrc_init(LRCA, RING, ring_end());
    submit(desc(LRCA, 3, 1), 0, 0);
    hw_clear_iir_seen();
    hw_wr(HW_R_PLANE_SURF_1_A, HW_SURF_GGTT);
    for (n = 0; n < 400000 && !(hw_iir_seen() & 8u); n++) hw_spin(1);
    hw_check("BCS blit then flip done", hw_iir_seen() & 8u, 8u);
}

static int has(const char *s, const char *w)
{
    for (; *s; s++) {
        const char *a = s, *b = w;
        while (*b && *a == *b) { a++; b++; }
        if (!*b) return 1;
    }
    return 0;
}

/* Refused programming: strict mode stops the run (exit 3); lax mode goes on. */
static void refusal(const char *cmd)
{
    zero(VA2PA(DST_VA), PITCH);
    ring_begin(RING);
    if (has(cmd, "mode=bcs-ringwr")) {
        hw_wr(R_RING_TAIL, 8);
        /* The read also flushes the posted write before the guest exits. */
        hw_check("BCS RING_TAIL not written (lax)", hw_rd(R_RING_TAIL), 0);
        return;
    }
    if (has(cmd, "mode=bcs-badop")) {
        emit((0x22u << 23) | 1);                    /* MI_LOAD_REGISTER_IMM */
        emit(0x22000u);
        emit(0);
    }
    if (has(cmd, "mode=bcs-ggtt")) {
        /* No PPGTT: the address is a GGTT address (mapped 1:1). */
        color_blt(VA2PA(DST_VA), PITCH, 0, 0, 1, 1, 0x77, 0xf0);
        lrc_init(LRCA, RING, ring_end());
        submit(desc(LRCA, 1, 0), 0, 0);
        hw_check("BCS GGTT-only context ran (lax)", m32(VA2PA(DST_VA)), 0x77);
        return;
    }
    color_blt(DST_VA, PITCH, 0, 0, 1, 1, 0x77, has(cmd, "mode=bcs-rop") ? 0xcc : 0xf0);
    lrc_init(LRCA, RING, ring_end());
    submit(desc(LRCA, 1, 1), 0, 0);
    hw_check("BCS refused command skipped (lax)", m32(VA2PA(DST_VA)),
             has(cmd, "mode=bcs-rop") ? 0 : 0x77);
}

void bcs_guc_setup(void)
{
    engine_init();
    ppgtt_init();
    /*
     * Under GuC submission Linux enables and unmasks only the user
     * interrupt (gt/intel_gt_irq.c:263-304). I: the engine IMR, which Linux
     * does not write under GuC, unmasks the same bit only.
     */
    hw_wr(R_RCS_BCS_EN, EV_USER << 16 | EV_USER);
    hw_wr(R_BCS_MASK, ~(EV_USER << 16));
    hw_wr(R_IMR, ~EV_USER);
}

/*
 * GGTT entries: 64 bits at BAR0 + 8 MiB, bit 0 present, address bits 45:12
 * (Linux 7.4 gt/intel_ggtt.c:281-299, gt/intel_gtt.h:100, 152).
 */
static uint64_t ggtt_pte(uint32_t ggtt)
{
    uint32_t o = HW_GGTT_OFF + (ggtt >> 12) * 8;

    return (uint64_t)hw_rd(o + 4) << 32 | hw_rd(o);
}

uint64_t bcs_ggtt_pa(uint32_t ggtt)
{
    uint64_t e = ggtt_pte(ggtt);

    return (e & 1) ? (e & 0x3ffffffff000ull) | (ggtt & 0xfffu) : ~0ull;
}

/*
 * The surface's pages at HW_DRAW_VA, 4 KiB PTEs as Linux encodes a scanout
 * buffer: present | RW | PAT index 3 (gt/gen8_ppgtt.c:61-85, PAT0 bit 3 and
 * PAT1 bit 4, gt/intel_gtt.h:93-95). A display surface is I915_CACHE_NONE
 * without eDRAM (gem/i915_gem_domain.c:446-447, i915_drv.h:560), PAT
 * index 3 on graphics 12 (i915_pci.c:58-64), uncached (gt/intel_gtt.c:
 * 540-551); all Linux 7.4. The page tables follow the PML4's.
 */
uint32_t bcs_map_ggtt(uint32_t ggtt, uint32_t bytes, struct hw_map_info *mi)
{
    uint32_t pd = PML4 + 0x2000, pt0 = PML4 + 0x4000, i, n = (bytes + 4095u) >> 12;
    uint64_t prev = 0;

    mi->first_pte = ggtt_pte(ggtt & ~0xfffu);
    mi->pages = 0;
    mi->contiguous = 1;
    if (n == 0 || bytes > HW_DRAW_MAX)
        return 0;
    zero(pt0, ((n + 511u) / 512u) * 4096u);
    for (i = 0; i < (n + 511u) / 512u; i++)
        s64(pd + 8 * ((HW_DRAW_VA >> 21) + i), (uint64_t)(pt0 + i * 4096u) | 3);
    for (i = 0; i < n; i++) {
        uint64_t pa = bcs_ggtt_pa((ggtt & ~0xfffu) + i * 4096u);

        if (pa == ~0ull)
            return 0;
        if (i != 0 && pa != prev + 4096u)
            mi->contiguous = 0;
        prev = pa;
        s64(pt0 + 8 * i, pa | 0x18u | 3u);
    }
    mi->pages = n;
    return n;
}

void bcs_lrc(uint32_t lrca, uint32_t ring, uint32_t tail) { lrc_init(lrca, ring, tail); }
uint32_t bcs_vec(void) { return vec_seen; }
void bcs_vec_clear(void) { vec_seen = 0; }

void bcs_test(const char *cmd, const struct coh_mode *cm)
{
    tick_mode = has(cmd, "mode=bcs-tick");
    engine_init();
    ppgtt_init();
    {
        /* "blitsrc=wb": the copy source without cache maintenance (cohcheck r). */
        struct coh_mode wb = { 0 };
        write_src(has(cmd, "blitsrc=wb") ? &wb : cm);
    }
    if (has(cmd, "mode=bcs-") && !tick_mode) {
        refusal(cmd);
        return;
    }
    test_fill();
    test_copy_batch();
    test_two_elements();
    test_scanout();
    test_semaphore();
}
