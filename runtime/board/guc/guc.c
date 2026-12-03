/*
 * gfxdev test guest: GuC high-level emulation, modes mode=guc* (t8). The
 * guest drives the GuC model the way a Linux 6.1-like driver does: GuC
 * reset, WOPCM, parameters, firmware DMA of a fake blob, MMIO messages,
 * CT buffers, then context registration and submission on the copy engine.
 * The fake blob is built here: a CSS header we write (layout facts from
 * Linux uc/intel_uc_fw_abi.h:49-84) followed by zero bytes. It contains no
 * firmware code; the model never executes the blob. The first boot prints
 * the blob's CSS header fields (GUCCSS lines). Before the DMA the guest
 * programs what a real GuC load needs (SHIM_CONTROL, GT_PM_CONFIG, the RSA
 * signature in UOS_RSA_SCRATCH; Linux v6.1 uc/intel_guc_fw.c:17-60) and
 * polls resets, the DMA and the status as hardware needs, so that the same
 * code runs on the board (test/board/efi.c supplies the real blob there).
 *
 * Memory (guest physical; the GGTT maps it 1:1), besides bcs.c's:
 *   0x05000000 fake blob       0x05010000 ADS (policies at +0x2000)
 *   0x05020000 CT: H2G descriptor, G2H descriptor (+0x800), H2G ring
 *              (+0x1000, 4 KiB), G2H ring (+0x2000, 16 KiB), as Linux lays
 *              them out (uc/intel_guc_ct.c:218-260)
 *   0x05030000 SLPC shared data 0x05031000 engine usage buffer
 * With coh=flush the guest flushes everything the GuC model reads (t8k).
 * Every MMIO message, H2G and G2H message and the boot status are recorded
 * (guctrace.h); mode=guc compares the trace with guc_trace.exp, the trace
 * gfxdev produces, and "trace=dump" prints it (lines "T ...").
 * Register and message facts: README.md of tools/gfxdev and src/guc.h.
 */
#include <stdint.h>

#include "guctrace.h"
#include "hw.h"

#define R_GUC_STATUS    0xc000u
#define R_WOPCM_SIZE    0xc050u
#define R_SOFT_SCRATCH  0xc180u
#define R_DMA_ADDR0_LO  0xc300u
#define R_DMA_ADDR0_HI  0xc304u
#define R_DMA_ADDR1_LO  0xc308u
#define R_DMA_ADDR1_HI  0xc30cu
#define R_DMA_SIZE      0xc310u
#define R_DMA_CTRL      0xc314u
#define R_SHIM_CONTROL  0xc064u
#define R_RSA_SCRATCH   0xc200u
#define R_GT_PM_CONFIG  0x13816cu
#define R_WOPCM_OFFSET  0xc340u
#define R_GDRST         0x941cu
#define R_GT_DW0        0x190018u
#define R_GUC_INTR_EN   0x190038u
#define R_IDENTITY0     0x190060u
#define R_SELECTOR0     0x190070u
#define R_GUC_INTR_MASK 0x1900e8u
#define R_HOST_INTR     0x1901f0u
#define R_MMIO_SCRATCH  0x190240u
#define R_BCS_EL_STATUS 0x22234u
#define R_BCS_EL_CONTROL 0x22550u

#define FW      0x05000000u
#define ADS     0x05010000u
#define POL     (ADS + 0x2000u)
#define CTB     0x05020000u
#define H2G_D   CTB
#define G2H_D   (CTB + 0x800u)
#define H2G_R   (CTB + 0x1000u)
#define H2G_DW  1024u
#define G2H_R   (CTB + 0x2000u)
#define G2H_DW  4096u
#define SLPC    0x05030000u
#define UTIL    0x05031000u
#define GUC_END 0x05040000u
/* Where the board image puts the real blob (hw_guc_blob); at most 1 MiB. */
#define BLOB_MAX 0x00100000u

/* bcs.c memory: LRCA, ring, batch, HWSP, the PPGTT window. */
#define HWSP    0x04000000u
#define LRCA    0x04010000u
#define RING    0x04020000u
#define BB1     0x04030000u
#define WIN_PA  0x04200000u
#define WIN_VA  0x10000000u
#define PITCH   1024u

#define WOPCM_SIZE  0x00100000u
#define WOPCM_OFF   0x00080000u
#define UCODE       0x4000u     /* bytes after the CSS header */
#define ST_READY    0x8000f0ecu
#define ST_BADVER   0x800070ecu

/* HXG (uc/abi/guc_messages_abi.h:9-219) and actions (uc/abi/guc_actions_abi.h). */
#define EVT(a)      (1u << 28 | (a))
#define OK(d)       (0xf0000000u | (d))
#define FAIL(e)     (0xe0000000u | (e))
#define A_SELF_CFG  0x0508u
#define A_CTB       0x4509u
#define A_POLICY    0x0506u
#define A_SCHED     0x1000u
#define A_MODE_SET  0x1001u
#define A_MODE_DONE 0x1002u
#define A_CTX_RESET 0x1008u
#define A_CTX_POL   0x100bu
#define A_SLPC      0x3003u
#define A_GUCRC     0x3004u
#define A_HUC       0x4000u
#define A_REGISTER  0x4502u
#define A_DEREG     0x4503u
#define A_DEREG_DONE 0x4600u
#define A_UTIL      0x550au
#define CTX_ID      5u

static volatile uint32_t guc_id_seen;
static int css_shown;
static uint32_t fake_vf;        /* vf_version of the fake blob (mode=guc-css706) */
static uint32_t h2g_tail, g2h_head, fence;
static const char *mode;
static const struct coh_mode *gcm;

/*
 * Flush what the GuC model is about to read, as the coh= mode says (t8k with
 * tools/cohcheck: coh=none leaves the lines dirty, coh=flush cleans them).
 */
static void fl(uint32_t a, uint32_t bytes)
{
    uint32_t lo = a & ~63u, hi = (a + bytes + 63u) & ~63u;

    if (bytes != 0)
        coh_flush(gcm, (volatile uint32_t *)(uintptr_t)lo, hi - lo);
}

/* Reads here are of memory the GuC or the engine wrote (hw_inval). */
static uint32_t m32(uint32_t a)
{
    hw_inval(a, 4);
    return *(volatile uint32_t *)(uintptr_t)a;
}
static void s32(uint32_t a, uint32_t v) { *(volatile uint32_t *)(uintptr_t)a = v; }
static void zero(uint32_t a, uint32_t n) { while (n) { s32(a, 0); a += 4; n -= 4; } }

static int has(const char *s, const char *w)
{
    for (; *s; s++) {
        const char *a = s, *b = w;
        while (*b && *a == *b) { a++; b++; }
        if (!*b) return 1;
    }
    return 0;
}

/* GuC part of the MSI handler: GT_INTR_DW0 bit 25, identity class 4. */
void guc_isr(void)
{
    uint32_t id;

    if (!(hw_rd(R_GT_DW0) & (1u << 25)))
        return;
    hw_wr(R_SELECTOR0, 1u << 25);
    id = hw_rd(R_IDENTITY0);
    if (id & (1u << 31)) {
        guc_id_seen = id;
        hw_wr(R_IDENTITY0, 1u << 31);
    }
    hw_wr(R_GT_DW0, 1u << 25);
}

/* ---- boot: GuC reset, WOPCM, parameters, firmware DMA (uc/intel_uc.c:445-540) ---- */

static void blob(uint32_t major, uint32_t minor, uint32_t patch)
{
    uint32_t key = 64, mod = 64, exp = 1, hdr = 32 + key + mod + exp, i;

    zero(FW, 128 + UCODE + 4 * key);
    s32(FW + 4 * 1, hdr);                   /* header_size_dw */
    s32(FW + 4 * 6, hdr + UCODE / 4);       /* size_dw */
    s32(FW + 4 * 7, key);
    s32(FW + 4 * 8, mod);
    s32(FW + 4 * 9, exp);
    s32(FW + 4 * 16, major << 16 | minor << 8 | patch);
    s32(FW + 4 * 17, fake_vf);
    for (i = 0; i < key; i++)                /* a marker, not a signature */
        s32(FW + 128 + UCODE + 4 * i, 0x52534100u | i);
    fl(FW, 128);
}

static void put_ver(uint32_t v)
{
    gt_putd(v >> 16 & 0xff);
    hw_puts(".");
    gt_putd(v >> 8 & 0xff);
    hw_puts(".");
    gt_putd(v & 0xff);
}

/*
 * The blob's CSS header fields (Linux uc/intel_uc_fw_abi.h:49-84; vf_version
 * is dword 17, v7.4-rc4 uc/intel_uc_fw_abi.h:77), printed as GUCCSS lines.
 * The submission interface version is derived as v7.4-rc4
 * uc/intel_uc_fw.c:572-585 does: from vf_version for 70.6 and later, else
 * implied (1.1.0 for 70.3-70.5, 1.0.0 before). Sizes as Linux v6.1
 * uc/intel_uc_fw.c:501-504 computes them.
 */
static void css_print(uint32_t a)
{
    uint32_t hdr = m32(a + 4 * 1), size = m32(a + 4 * 6), key = m32(a + 4 * 7);
    uint32_t sw = m32(a + 4 * 16), vf = m32(a + 4 * 17), sub;
    uint32_t major = sw >> 16 & 0xff, minor = sw >> 8 & 0xff;
    const char *how = " implied";

    if (major >= 70 && minor >= 6) {
        sub = vf;
        how = " from vf_version";
    } else {
        sub = major >= 70 && minor >= 3 ? 1u << 16 | 1u << 8 : 1u << 16;
    }
    hw_puts("GUCCSS sw_version ");
    put_ver(sw);
    hw_puts(" vf_version ");
    gt_putx(vf);
    hw_puts(" submission ");
    put_ver(sub);
    hw_puts(how);
    hw_puts("\nGUCCSS header_dw ");
    gt_putd(hdr);
    hw_puts(" size_dw ");
    gt_putd(size);
    hw_puts(" key_dw ");
    gt_putd(key);
    hw_puts(" modulus_dw ");
    gt_putd(m32(a + 4 * 8));
    hw_puts(" exponent_dw ");
    gt_putd(m32(a + 4 * 9));
    hw_puts("\nGUCCSS ucode_bytes ");
    gt_putd(size > hdr ? (size - hdr) * 4 : 0);
    hw_puts(" rsa_bytes ");
    gt_putd(key * 4);
    hw_puts(" private_data_size ");
    gt_putx(m32(a + 4 * 30));
    hw_puts(" date ");
    gt_putx(m32(a + 4 * 5));
    hw_puts("\n");
}

/* GUC_STATUS fields (Linux v6.1 uc/intel_guc_reg.h:16-33). */
static uint32_t st_bootrom(uint32_t st) { return st >> 1 & 0x7f; }
static uint32_t st_ukernel(uint32_t st) { return st >> 8 & 0xff; }

static void status_print(uint32_t st)
{
    hw_puts("GUCSTATUS ");
    gt_putx(st);
    hw_puts(" bootrom ");
    gt_putx(st_bootrom(st));
    hw_puts(" ukernel ");
    gt_putx(st_ukernel(st));
    hw_puts(" mia ");
    gt_putx(st >> 16 & 7);
    hw_puts(" auth ");
    gt_putx(st >> 30);
    hw_puts("\n");
}

static uint32_t boot(uint32_t major, uint32_t minor)
{
    uint32_t a, i, st, fw = FW, bytes, hdr, ucode, key;

    /* The board image supplies the real blob; the guest builds the fake one. */
    bytes = hw_guc_blob(&fw);
    for (a = FW; a < GUC_END; a += 4096)
        hw_wr64(HW_GGTT_OFF + (a >> 12) * 8, (uint64_t)a | 1);
    for (a = fw; bytes != 0 && a < fw + bytes; a += 4096)
        hw_wr64(HW_GGTT_OFF + (a >> 12) * 8, (uint64_t)a | 1);
    hw_wr(HW_R_GFX_FLSH_CNTL, 1);
    /* GuC domain reset, polled as Linux does (gt/intel_reset.c:278, :720-733). */
    hw_wr(R_GDRST, 1u << 3);
    for (i = 0; i < 4000000u && (hw_rd(R_GDRST) & 8); i++) { }
    hw_check("GuC GDRST bit 3 done", hw_rd(R_GDRST) & 8, 0);
    hw_check("GuC status: MIA in reset", hw_rd(R_GUC_STATUS), 1);
    hw_wr(R_WOPCM_SIZE, WOPCM_SIZE);
    hw_wr(R_WOPCM_OFFSET, WOPCM_OFF);
    hw_check("GuC WOPCM size locked", hw_rd(R_WOPCM_SIZE), WOPCM_SIZE | 1);
    hw_check("GuC WOPCM offset valid", hw_rd(R_WOPCM_OFFSET), WOPCM_OFF | 1);
    /* ADS with valid policies, engine reset on (uc/intel_guc_ads.c:140-156). */
    zero(ADS, 0x3000);
    s32(ADS + 4100, POL);
    s32(POL + 68, 1);
    fl(ADS + 4100, 4);
    fl(POL, 80);
    /* Parameters (uc/intel_guc.c:341-359): SLPC feature, ADS page, device id. */
    hw_wr(R_SOFT_SCRATCH, 0);
    for (i = 1; i < 15; i++)
        hw_wr(R_SOFT_SCRATCH + 4 * i, 0);
    hw_wr(R_SOFT_SCRATCH + 4 * 2, 1u << 2);
    hw_wr(R_SOFT_SCRATCH + 4 * 4, (ADS >> 12) << 1);
    hw_wr(R_SOFT_SCRATCH + 4 * 5, 0x46d0u << 16);
    if (bytes == 0) {
        blob(major, minor, 1);
        fw = FW;
    }
    if (!css_shown) {
        css_print(fw);
        css_shown = 1;
    }
    /* Sizes from the CSS header (Linux v6.1 uc/intel_uc_fw.c:501-504). */
    hdr = m32(fw + 4 * 1);
    ucode = (m32(fw + 4 * 6) - hdr) * 4;
    key = m32(fw + 4 * 7);
    /*
     * Before the DMA, as Linux v6.1 uc/intel_guc_fw.c:17-37 does for graphics
     * 12.0: SHIM_CONTROL (read caches, MIA clock gating, SRAM not zeroed, MIA
     * caching; bits uc/intel_guc_reg.h:87-95) and GT_PM_CONFIG doorbell enable
     * (:76-77). Then the RSA signature, key_size_dw dwords after the header
     * and uCode, into UOS_RSA_SCRATCH 0-63 (uc/intel_guc_fw.c:45-60,
     * uc/intel_uc_fw.c:946-951); a key above 256 bytes would go through
     * memory instead (uc/intel_uc_fw.c:809-816), which this guest does not do.
     */
    hw_wr(R_SHIM_CONTROL, 1u << 0 | 1u << 1 | 1u << 2 | 1u << 9 | 1u << 10 | 1u << 15);
    hw_wr(R_GT_PM_CONFIG, 1);
    for (i = 0; i < 64; i++)
        hw_wr(R_RSA_SCRATCH + 4 * i, i < key ? m32(fw + 128 + ucode + 4 * i) : 0);
    hw_check("GuC SHIM_CONTROL", hw_rd(R_SHIM_CONTROL), 0x8607u);
    hw_check("GuC RSA scratch 0 and 63 hold the blob's RSA dwords",
             (hw_rd(R_RSA_SCRATCH) ^ m32(fw + 128 + ucode)) |
             (hw_rd(R_RSA_SCRATCH + 252) ^ m32(fw + 128 + ucode + 252)), 0);
    /* Firmware DMA (uc/intel_uc_fw.c:717-760). */
    hw_wr(R_DMA_ADDR0_LO, fw);
    hw_wr(R_DMA_ADDR0_HI, 0);
    hw_wr(R_DMA_ADDR1_LO, 0x2000);
    hw_wr(R_DMA_ADDR1_HI, 7u << 16);        /* WOPCM space */
    hw_wr(R_DMA_SIZE, 128 + ucode);
    hw_wr(R_DMA_CTRL, 0x00110011u);         /* masked: UOS_MOVE | START */
    /* START clears when the copy is done; then UOS_MOVE is cleared (:751-759). */
    for (i = 0; i < 4000000u && (hw_rd(R_DMA_CTRL) & 1); i++) { }
    hw_wr(R_DMA_CTRL, 0x00100000u);
    /*
     * Linux polls until the uKernel reports READY (uc/intel_guc_fw.c:89-99,
     * :124); it reports an EXCEPTION or a boot ROM RSA failure on the way
     * out (:138-147). Stop at any of the three.
     */
    for (i = 0, st = 1; i < 4000000u; i++) {
        st = hw_rd(R_GUC_STATUS);
        if (st_ukernel(st) == 0xf0 || st_ukernel(st) == 0x70 || st_bootrom(st) == 0x50)
            break;
    }
    gt_rec("boot status", &st, 1, 0, 0);
    status_print(st);
    return st;
}

/* ---- MMIO messages (uc/intel_guc.c:474-576) ---- */

static uint32_t mmio(uint32_t d0, uint32_t d1, uint32_t d2, uint32_t d3)
{
    uint32_t n, v = 0;

    hw_wr(R_MMIO_SCRATCH, d0);
    hw_wr(R_MMIO_SCRATCH + 4, d1);
    hw_wr(R_MMIO_SCRATCH + 8, d2);
    hw_wr(R_MMIO_SCRATCH + 12, d3);
    hw_wr(R_HOST_INTR, 1);
    for (n = 0; n < 4000000u; n++) {
        v = hw_rd(R_MMIO_SCRATCH);
        /* origin GuC and not NO_RESPONSE_BUSY */
        if ((v & 0x80000000u) && (v >> 28 & 7) != 3) break;
    }
    {
        uint32_t req[4] = { d0, d1, d2, d3 };
        gt_rec("mmio", req, 4, &v, 1);
    }
    return v;
}

static uint32_t self_cfg(uint32_t key, uint32_t len, uint32_t v)
{
    return mmio(A_SELF_CFG, key << 16 | len, v, 0);
}

/* Register the CT buffers and enable them (uc/intel_guc_ct.c:291-343). */
static void ct_enable(void)
{
    uint32_t ok = 1;

    zero(CTB, 0x6000);
    fl(CTB, 0x1000);
    h2g_tail = g2h_head = 0;
    ok &= self_cfg(0x0905, 2, G2H_R) == OK(1);
    ok &= self_cfg(0x0906, 2, G2H_D) == OK(1);
    ok &= self_cfg(0x0907, 1, G2H_DW * 4) == OK(1);
    ok &= self_cfg(0x0902, 2, H2G_R) == OK(1);
    ok &= self_cfg(0x0903, 2, H2G_D) == OK(1);
    ok &= self_cfg(0x0904, 1, H2G_DW * 4) == OK(1);
    hw_check("GuC six SELF_CFG replies success", ok, 1);
    hw_check("GuC CONTROL_CTB enable", mmio(A_CTB, 1, 0, 0), OK(0));
    /* GuC interrupts: GuC-to-host only (uc/intel_guc.c:128-139). */
    hw_wr(R_GT_DW0, 1u << 25);
    hw_wr(R_GUC_INTR_EN, (1u << 15) << 16);
    hw_wr(R_GUC_INTR_MASK, ~((1u << 15) << 16));
}

/* ---- CT messages (uc/abi/guc_communication_ctb_abi.h:20-116) ---- */

static void h2g(uint32_t f, const uint32_t *hxg, uint32_t n)
{
    uint32_t i, start = h2g_tail, m[16];

    m[0] = f << 16 | n;
    for (i = 0; i < n && i < 15; i++)
        m[i + 1] = hxg[i];
    gt_rec("h2g", m, i + 1, 0, 0);
    s32(H2G_R + 4 * h2g_tail, f << 16 | n);
    h2g_tail = (h2g_tail + 1) % H2G_DW;
    for (i = 0; i < n; i++) {
        s32(H2G_R + 4 * h2g_tail, hxg[i]);
        h2g_tail = (h2g_tail + 1) % H2G_DW;
    }
    if (h2g_tail > start) {
        fl(H2G_R + 4 * start, 4 * (h2g_tail - start));
    } else {
        fl(H2G_R + 4 * start, 4 * (H2G_DW - start));
        fl(H2G_R, 4 * h2g_tail);
    }
    s32(H2G_D + 4, h2g_tail);
    fl(H2G_D, 64);
    hw_wr(R_HOST_INTR, 1);
}

/* Wait for one G2H message (header first); returns its dword count or 0. */
static uint32_t g2h(uint32_t *m)
{
    uint32_t n, i;

    for (n = 0; n < 4000000u && m32(G2H_D + 4) == g2h_head; n++)
        (void)hw_rd(R_GUC_STATUS);
    if (m32(G2H_D + 4) == g2h_head) {
        gt_rec("g2h timeout", m, 0, 0, 0);
        return 0;
    }
    n = (m32(G2H_R + 4 * g2h_head) & 0xff) + 1;
    for (i = 0; i < n && i < 8; i++)
        m[i] = m32(G2H_R + 4 * ((g2h_head + i) % G2H_DW));
    gt_rec("g2h", m, i, 0, 0);
    g2h_head = (g2h_head + n) % G2H_DW;
    s32(G2H_D, g2h_head);
    fl(G2H_D, 4);
    return n;
}

/* Wait until the model has consumed the H2G ring. */
static void h2g_drain(void)
{
    uint32_t n;

    for (n = 0; n < 4000000u && m32(H2G_D) != h2g_tail && m32(H2G_D + 8) == 0; n++)
        (void)hw_rd(R_GUC_STATUS);
}

/* A request: the reply's HXG dword 0 (0 if none or the fence is wrong). */
static uint32_t request(const uint32_t *hxg, uint32_t n)
{
    uint32_t m[8];

    fence = (fence + 1) & 0xffffu;
    h2g(fence, hxg, n);
    if (g2h(m) != 2 || m[0] >> 16 != fence)
        return 0;
    return m[1];
}

static void event2(uint32_t a, uint32_t d1) { uint32_t m[2] = { EVT(a), d1 }; h2g(0, m, 2); }
static void event3(uint32_t a, uint32_t d1, uint32_t d2)
{
    uint32_t m[3] = { EVT(a), d1, d2 };
    h2g(0, m, 3);
}

/* The next G2H message is notification a with payload d1 (and d2 if n == 4). */
static int g2h_is(uint32_t a, uint32_t d1, uint32_t d2, uint32_t n)
{
    uint32_t m[8], got = g2h(m);

    return got == n && m[1] == (0x80000000u | 1u << 28 | a) && m[2] == d1 &&
           (n < 4 || m[3] == d2);
}

/* ---- contexts on the copy engine ---- */

static uint32_t rp;
static void emit(uint32_t v) { s32(rp, v); rp += 4; }
static uint32_t tail(void) { if ((rp - RING) & 4) emit(0); return rp - RING; }

static void fill(uint32_t x1, uint32_t x2, uint32_t color, uint32_t breadcrumb)
{
    emit((2u << 29) | (0x50u << 22) | (3u << 20) | 5);  /* XY_COLOR_BLT, 32 bpp */
    emit((3u << 24) | (0xf0u << 16) | PITCH);
    emit(0u << 16 | x1);
    emit(4u << 16 | x2);
    emit(WIN_VA);
    emit(0);
    emit(color);
    emit((0x26u << 23) | (1u << 21) | (1u << 14) | (1u << 8) | 2);  /* flush, store idx, notify */
    emit(0x100 | 4);
    emit(0);
    emit(breadcrumb);
    emit(0x02u << 23);                              /* MI_USER_INTERRUPT */
}

/* Row 3 of the target holds color a in [a1, a2), color b in [b1, b2), else 0. */
static int row_is(uint32_t a1, uint32_t a2, uint32_t a, uint32_t b1, uint32_t b2, uint32_t b)
{
    uint32_t x, want;

    for (x = 0; x < 64; x++) {
        want = x >= a1 && x < a2 ? a : x >= b1 && x < b2 ? b : 0;
        if (m32(WIN_PA + 3 * PITCH + 4 * x) != want)
            return 0;
    }
    return 1;
}

/* REGISTER_CONTEXT, v70 (uc/intel_guc_submission.c:2285-2306, 2602-2663). */
static void reg(uint32_t id)
{
    /* hwlrca_lo: LRCA | valid | legacy 64-bit | privileged (gt/intel_lrc.c:1380-1394) */
    uint32_t m[12] = { EVT(A_REGISTER), 1, id, 3, 1, 0, 0, 0, 0, 0,
                       LRCA | 1u | 3u << 3 | 1u << 8, 0 };
    uint32_t pol[8] = { EVT(A_CTX_POL), id, 0x2001u << 16 | 1, 1000,
                        0x2002u << 16 | 1, 640000, 0x2003u << 16 | 1, 2 };

    h2g(0, m, 12);
    h2g(0, pol, 8);
}

/* t8b: what Linux sends after CT enable (uc/intel_uc.c:517-532). */
static void services(void)
{
    uint32_t pol[2] = { EVT(A_POLICY), POL };
    uint32_t util[3] = { A_UTIL, UTIL, 0 };
    uint32_t slpc[4] = { A_SLPC, 0u << 8 | 2, SLPC, 0 };
    uint32_t query[4] = { A_SLPC, 5u << 8 | 2, SLPC, 0 };
    uint32_t rc[2] = { A_GUCRC, 1 };
    uint32_t huc[2] = { A_HUC, 0x1000 };

    zero(SLPC, 4096);
    hw_check("GuC AUTHENTICATE_HUC: NOT_SUPPORTED", request(huc, 2), FAIL(0x20));
    hw_check("GuC SET_ENG_UTIL_BUFF", request(util, 3), OK(0));
    hw_check("GuC SLPC reset", request(slpc, 4), OK(0));
    hw_check("GuC SLPC global_state RUNNING", m32(SLPC + 4), 3);
    hw_check("GuC SLPC query", request(query, 4), OK(0));
    hw_check("GuC SETUP_PC_GUCRC", request(rc, 2), OK(0));
    h2g(0, pol, 2);
    h2g_drain();
    hw_check("GuC policy event consumed", m32(H2G_D + 8) | (m32(H2G_D) ^ h2g_tail), 0);
}

/*
 * Wait for the batch's breadcrumb (written after its fill and flush): the
 * G2H reply of the enable comes before the engine runs, so the guest may
 * see it while the device is still executing (bounded; the checks then
 * report a timeout).
 */
static void wait_bc(uint32_t v)
{
    uint32_t n;

    for (n = 0; n < 4000000u && m32(HWSP + 0x100) != v; n++)
        (void)hw_rd(R_GUC_STATUS);
}

/* t8c: register, enable (the first submission), fill + store + user interrupt. */
static void first_fill(uint32_t color)
{
    uint32_t t;

    zero(WIN_PA, PITCH * 8);
    zero(HWSP + 0x100, 4);
    rp = RING;
    zero(RING, 4096);
    fill(8, 24, color, 0xc0ffeeu);
    t = tail();
    bcs_lrc(LRCA, RING, t);
    fl(LRCA + 4096, 64);
    bcs_vec_clear();
    guc_id_seen = 0;
    reg(CTX_ID);
    event3(A_MODE_SET, CTX_ID, 1);
    hw_check("GuC MODE_DONE(enable)", g2h_is(A_MODE_DONE, CTX_ID, 1, 4), 1);
    wait_bc(0xc0ffeeu);
    hw_check("GuC fill: pixels", row_is(8, 24, color, 0, 0, 0), 1);
    hw_check("GuC fill: breadcrumb", m32(HWSP + 0x100), 0xc0ffeeu);
    hw_check("GuC fill: head written back", m32(LRCA + 4096 + 5 * 4), t);
    hw_spin(2000);
    hw_check("GuC fill: BCS user+flush, no context switch",
             bcs_vec() & ((1u << 0) | (1u << 4) | (1u << 8)), (1u << 0) | (1u << 4));
    hw_check("GuC G2H interrupt: identity class 4, vector bit 15",
             guc_id_seen & 0x800fffffu, 0x80048000u);
}

/* t8d: move the tail, SCHED_CONTEXT twice. */
static void resubmit(void)
{
    uint32_t t;

    fill(32, 40, 0x00ff00ffu, 0xbeefu);
    t = tail();
    s32(LRCA + 4096 + 7 * 4, t);
    fl(LRCA + 4096, 64);
    event2(A_SCHED, CTX_ID);
    event2(A_SCHED, CTX_ID);                        /* nothing new to run */
    h2g_drain();
    hw_spin(2000);
    wait_bc(0xbeefu);
    hw_check("GuC resubmit: pixels", row_is(8, 24, 0x00336699u, 32, 40, 0x00ff00ffu), 1);
    hw_check("GuC resubmit: breadcrumb", m32(HWSP + 0x100), 0xbeefu);
    hw_check("GuC resubmit: head written back", m32(LRCA + 4096 + 5 * 4), t);
}

/* t8e: disable, then deregister; notifications in order. */
static void teardown(void)
{
    event3(A_MODE_SET, CTX_ID, 0);
    event2(A_DEREG, CTX_ID);
    hw_check("GuC MODE_DONE(disable)", g2h_is(A_MODE_DONE, CTX_ID, 0, 4), 1);
    hw_check("GuC DEREGISTER_DONE", g2h_is(A_DEREG_DONE, CTX_ID, 0, 3), 1);
}

/* t8g/t8h: refused programming. Strict mode stops the run (exit 3); lax mode goes on. */
static void refusal(void)
{
    uint32_t util[3] = { A_UTIL, UTIL, 0 };

    if (has(mode, "mode=guc-badev")) {
        event2(0x0003, 0);                          /* defined, never sent by Linux */
        h2g_drain();
        hw_check("GuC unknown event dropped (lax), next request works", request(util, 3), OK(0));
        return;
    }
    if (has(mode, "mode=guc-tail")) {
        s32(H2G_D + 4, H2G_DW + 3);                 /* tail beyond the ring */
        hw_wr(R_HOST_INTR, 1);
        {
            uint32_t n;
            for (n = 0; n < 4000000u && m32(H2G_D + 8) == 0; n++)
                (void)hw_rd(R_GUC_STATUS);
        }
        hw_check("GuC H2G status overflow (lax)", m32(H2G_D + 8), 1);
        hw_check("GuC CT disable", mmio(A_CTB, 0, 0, 0), OK(0));
        zero(CTB, 0x6000);
        fl(CTB, 0x1000);
        h2g_tail = g2h_head = 0;
        hw_check("GuC CT re-enable", mmio(A_CTB, 1, 0, 0), OK(0));
        hw_check("GuC request after re-enable", request(util, 3), OK(0));
        return;
    }
    if (has(mode, "mode=guc-unreg")) {
        event2(A_SCHED, 9);                         /* never registered */
        h2g_drain();
        hw_check("GuC SCHED_CONTEXT on unregistered dropped (lax)", request(util, 3), OK(0));
        return;
    }
    if (has(mode, "mode=guc-elsp")) {
        rp = RING;
        zero(RING, 4096);
        bcs_lrc(LRCA, RING, 0);
        fl(LRCA + 4096, 64);
        reg(CTX_ID);
        h2g_drain();
        hw_wr(R_BCS_EL_CONTROL, 1);                 /* execlists while the GuC owns BCS */
        hw_check("GuC: execlist Load dropped (lax)", hw_rd(R_BCS_EL_STATUS) & 1, 1);
        return;
    }
}

/* t8j: a batch that chains to itself hangs the engine. */
static void hang(void)
{
    uint32_t t, util[3] = { A_UTIL, UTIL, 0 };

    rp = RING;
    zero(RING, 4096);
    emit((0x31u << 23) | 1);                        /* MI_BATCH_BUFFER_START, GGTT */
    emit(BB1);
    emit(0);
    t = tail();
    s32(BB1, (0x31u << 23) | 1);
    s32(BB1 + 4, BB1);
    s32(BB1 + 8, 0);
    bcs_lrc(LRCA, RING, t);
    fl(LRCA + 4096, 64);
    reg(CTX_ID);
    event3(A_MODE_SET, CTX_ID, 1);
    hw_check("GuC hang: MODE_DONE", g2h_is(A_MODE_DONE, CTX_ID, 1, 4), 1);
    hw_check("GuC hang: CONTEXT_RESET_NOTIFICATION", g2h_is(A_CTX_RESET, CTX_ID, 0, 3), 1);
    hw_check("GuC hang: head moved to the tail", m32(LRCA + 4096 + 5 * 4), t);
    hw_check("GuC hang: GuC still answers", request(util, 3), OK(0));
}

/* t8i: GuC reset mid-session, reload, submit again. */
static int booted(uint32_t st)
{
    if (st_ukernel(st) == 0xf0)
        return 1;
    hw_puts("GuC did not reach READY; stopping (no messages sent)\n");
    return 0;
}

static int reset_reload(void)
{
    uint32_t st = boot(70, 1);

    hw_check("GuC second boot", st, ST_READY);
    if (!booted(st))
        return 0;
    ct_enable();
    first_fill(0x00445566u);
    teardown();
    return 1;
}

/*
 * mode=guc: the whole sequence, then the trace comparison. If a load does
 * not reach READY (on the board: a blob or setup the firmware refuses), the
 * run stops there: every later step would only time out.
 */
uint32_t guc_test(const char *cmd, const struct coh_mode *cm)
{
    uint32_t st, d;

    mode = cmd;
    gcm = cm;
    gt_clear();
    css_shown = 0;
    fake_vf = 0;
    bcs_guc_setup();
    if (has(cmd, "mode=guc-v69")) {
        hw_check("GuC 69.0.x refused: uKernel EXCEPTION (lax)", boot(69, 0), ST_BADVER);
        return 0;
    }
    if (has(cmd, "mode=guc-css706")) {
        /* A 70.6 header carries the submission version in vf_version. */
        fake_vf = 1u << 16 | 2u << 8 | 3u;
        hw_check("GuC 70.6.1 boots (NOTE: not the pinned 70.1.x)", boot(70, 6), ST_READY);
        return 0;
    }
    st = boot(70, 1);
    hw_check("GuC boot: status READY", st, ST_READY);
    if (!booted(st))
        return ~0u;
    ct_enable();
    if (has(cmd, "mode=guc-hang")) {
        hang();
        return 0;
    }
    if (has(cmd, "mode=guc-")) {
        refusal();
        return 0;
    }
    services();
    first_fill(0x00336699u);
    resubmit();
    teardown();
    if (!reset_reload())
        return ~0u;
    if (has(cmd, "trace=dump"))
        gt_dump();
    d = gt_compare(guc_trace_exp, 40);
    hw_check("GuC trace: lines that differ from guc_trace.exp", d, 0);
    return d;
}
