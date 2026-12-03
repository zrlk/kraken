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
 *   0x05000000 fake blob
 *   0x05020000 CT: H2G descriptor, G2H descriptor (+0x800), H2G ring
 *              (+0x1000, 4 KiB), G2H ring (+0x2000, 16 KiB), as Linux lays
 *              them out (uc/intel_guc_ct.c:218-260)
 *   0x05030000 SLPC shared data (2 pages, struct slpc_shared_data,
 *              uc/abi/guc_actions_slpc_abi.h)
 *   0x05200000-0x05afffff the ADS blob, laid out as Linux builds it
 *              (uc/intel_guc_ads.c:22-69): guc_ads, policies, system
 *              info, engine usage, register lists, then 4 KiB aligned the
 *              golden contexts, the w/a KLVs, the capture lists and the
 *              firmware's private data (8 MiB + 4 KiB for 70.49.4)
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
#define R_GUC_HEADER_INFO 0xc014u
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
/* Fault report (gt/intel_gt_regs.h:328-332, :392-393, :1035-1041; gt/intel_gt.c:329-389). */
#define R_RING_FAULT    0xcec4u
#define R_FAULT_DATA0   0xceb8u
#define R_FAULT_DATA1   0xcebcu
/* GT frequency (gt/intel_gt_regs.h:773-816, :1555-1557; drm/intel/mchbar_regs.h:228). */
#define R_RPNSWREQ      0xa008u
#define R_RP_CONTROL    0xa024u
#define R_RP_STATE_CAP  0x145998u
#define R_RPSTAT1       0x1381b4u
/* Media fuses and doorbells (gt/intel_gt_regs.h:633-635; uc/intel_guc_reg.h). */
#define R_MEDIA_FUSE    0x9140u
#define R_DIST_DBS      0x0d08u

#define FW      0x05000000u
#define ADS     0x05200000u
#define ADS_END 0x05b00000u     /* the board image puts huc.bin there */
/* struct __guc_ads_blob (uc/intel_guc_ads.c:61-68; uc/intel_guc_fwif.h:351-452). */
#define POL     (ADS + 4572u)                   /* after sizeof(struct guc_ads) */
#define SYSINFO (POL + 96u)
#define USAGE   (SYSINFO + 640u)
#define REGSET  (USAGE + 16384u)
/* SET_ENG_UTIL_BUFF names the ADS engine usage records (uc/intel_guc_submission.c:1585-1601, intel_guc_ads.c:1052-1056). */
#define UTIL    USAGE
#define CTB     0x05020000u
#define H2G_D   CTB
#define G2H_D   (CTB + 0x800u)
#define H2G_R   (CTB + 0x1000u)
#define H2G_DW  1024u
#define G2H_R   (CTB + 0x2000u)
#define G2H_DW  4096u
#define SLPC    0x05030000u
#define SLPC_BYTES 8192u        /* SLPC_SHARED_DATA_SIZE_BYTE_MAX (uc/abi/guc_actions_slpc_abi.h:58) */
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
#define ST_READY    0x8002f0ecu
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

/*
 * Optional platform facts (hw.h): the board image sets them before
 * guc_test, the QEMU guest leaves them.
 */
uint32_t (*hw_ms)(void);
uint32_t hw_pci_id_rev;
uint32_t (*hw_huc_blob)(uint32_t *at);

static uint32_t now_ms(void) { return hw_ms != 0 ? hw_ms() : 0; }

static void s8(uint32_t a, uint8_t v) { *(volatile uint8_t *)(uintptr_t)a = v; }

static uint32_t page_align(uint32_t v) { return (v + 4095u) & ~4095u; }

/* ---- GT frequency for the load (uc/intel_uc.c:476-480) ---- */

static uint32_t old_swreq, old_rpctl;
static int freq_raised;

/* The actual frequency: CAGF, RPSTAT1 bits 19:11, in units of 50/3 MHz (gt/intel_rps.c:2114-2143, :2091-2099, :1657-1663). */
static uint32_t freq_mhz(void)
{
    return ((hw_rd(R_RPSTAT1) >> 11 & 0x1ffu) * 50u + 1u) / 3u;
}

/*
 * The SLPC path of intel_rps_raise_unslice (gt/intel_rps.c:2661-2684): RP0
 * from RP_STATE_CAP bits 7:0 (RPn bits 23:16) in 50 MHz units, times 3 for
 * the 16.67 MHz ratio unit (:1108-1117, :1137-1170), requested in RPNSWREQ
 * bits 31:23 with software control enabled around the write (:2652-2659).
 */
static void freq_raise(void)
{
    uint32_t cap = hw_rd(R_RP_STATE_CAP), rp0 = (cap & 0xffu) * 3u, rpn = (cap >> 16 & 0xffu) * 3u;

    old_swreq = hw_rd(R_RPNSWREQ);
    old_rpctl = hw_rd(R_RP_CONTROL);
    hw_puts("GUCFREQ RP_STATE_CAP ");
    gt_putx(cap);
    hw_puts(" RP0 ratio ");
    gt_putd(rp0);
    hw_puts(" (");
    gt_putd((rp0 * 50u + 1u) / 3u);
    hw_puts(" MHz) RPn ratio ");
    gt_putd(rpn);
    hw_puts(" actual ");
    gt_putd(freq_mhz());
    hw_puts(" MHz\n");
    freq_raised = 0;
    if (rp0 == 0) {
        hw_puts("GUCFREQ RP0 reads 0: no frequency request\n");
        return;
    }
    hw_wr(R_RP_CONTROL, 2u << 9);
    hw_wr(R_RPNSWREQ, rp0 << 23);
    hw_wr(R_RP_CONTROL, 0);
    freq_raised = 1;
    hw_puts("GUCFREQ requested RPNSWREQ ");
    gt_putx(rp0 << 23);
    hw_puts(" (was ");
    gt_putx(old_swreq);
    hw_puts(", RP_CONTROL was ");
    gt_putx(old_rpctl);
    hw_puts(")\n");
}

/* Put the request back as it was (Linux lowers it again, gt/intel_rps.c:2686-2709). */
static void freq_restore(void)
{
    if (!freq_raised)
        return;
    hw_wr(R_RP_CONTROL, 2u << 9);
    hw_wr(R_RPNSWREQ, old_swreq);
    hw_wr(R_RP_CONTROL, old_rpctl);
    freq_raised = 0;
    hw_puts("GUCFREQ request restored: RPNSWREQ ");
    gt_putx(hw_rd(R_RPNSWREQ));
    hw_puts(" actual ");
    gt_putd(freq_mhz());
    hw_puts(" MHz\n");
}

/* ---- the ADS (uc/intel_guc_ads.c:885-947, intel_uc.c:492 intel_guc_ads_reset) ---- */

/*
 * The engines of this GT in intel_engine_id order (gt/intel_engine_types.h):
 * the ADL-P/N platform_engine_mask (i915_pci.c:683-690), VCS and VECS as
 * the media fuse leaves them (gt/intel_engine_cs.c:752-815). GuC class
 * (uc/intel_guc_fwif.h:39-44), engine class (render 0, video 1, video
 * enhancement 2, copy 3), instance, MMIO base (i915_reg.h:240-262).
 */
struct eng {
    uint8_t gclass, inst;
    uint32_t base;
};
static const struct eng engs[5] = {
    { 0, 0, 0x002000u }, { 3, 0, 0x022000u }, { 1, 0, 0x1c0000u },
    { 1, 2, 0x1d0000u }, { 2, 0, 0x1c8000u },
};
static uint32_t eng_present[5];

/* Logical instance (gt/intel_engine_cs.c:905-946): VCS in the order 0, 2, ... */
static uint32_t eng_logical(uint32_t i) { return i == 3 ? eng_present[2] : 0; }

/*
 * One engine's save/restore list, sorted by offset as guc_mmio_reg_add
 * keeps it (uc/intel_guc_ads.c:301-335, :375-431): RING_MODE (masked),
 * HWS_PGA, IMR, the 12 FORCE_TO_NONPRIV slots, the 32 LNCFCMOCS. Not
 * here: the engine's workaround list and EU_PERF_CNTL0-6, which need MCR
 * steering (:337-360) and the per-platform workaround tables.
 */
static uint32_t regset(uint32_t at, uint32_t base)
{
    uint32_t r[47], n = 0, i, j, t;

    r[n++] = base + 0x29cu;
    r[n++] = base + 0x80u;
    r[n++] = base + 0xa8u;
    for (i = 0; i < 12; i++)
        r[n++] = base + 0x4d0u + 4 * i;
    for (i = 0; i < 32; i++)
        r[n++] = 0xb020u + 4 * i;
    for (i = 1; i < n; i++)
        for (j = i; j > 0 && r[j - 1] > r[j]; j--) {
            t = r[j];
            r[j] = r[j - 1];
            r[j - 1] = t;
        }
    for (i = 0; i < n; i++) {
        /* struct guc_mmio_reg { offset, value, flags, mask } (uc/intel_guc_fwif.h:370-381) */
        s32(at + 16 * i, r[i]);
        s32(at + 16 * i + 8, r[i] == base + 0x29cu ? 1u : 0u);  /* GUC_REGSET_MASKED */
    }
    return n;
}

/*
 * Build the ADS as Linux does before each load: zeroed, then policies,
 * system info, golden context slots (left empty at load time, filled only
 * later by Linux, :606-668), the register lists, the capture lists, the
 * private data pointer. Returns 0 if it does not fit the window.
 */
static uint32_t ads_build(uint32_t fw)
{
    uint32_t fuse = ~hw_rd(R_MEDIA_FUSE), vdbox = fuse & 0x05u, vebox = fuse >> 16 & 0x01u;
    uint32_t *present = eng_present, mask[4], i, k, n, a, nreg = 0, golden, gsize = 0, waklv, cap, priv, psize, end;

    present[0] = present[1] = 1;
    present[2] = vdbox & 1u;
    present[3] = vdbox >> 2 & 1u;
    present[4] = vebox & 1u;
    /* engine_enabled_masks per GuC class (:508-521): render, video, video enhancement, copy */
    mask[0] = 1;
    mask[1] = vdbox;
    mask[2] = vebox;
    mask[3] = 1;
    for (i = 0; i < 5; i++)
        nreg += present[i] ? 47u : 0u;
    golden = page_align(REGSET + 16 * nreg);
    /* Context sizes (gt/intel_engine_cs.c:274-341): render 14 pages, the others 2. */
    for (k = 0; k < 4; k++)
        gsize += mask[k] ? (k == 0 ? 14u : 2u) * 4096u : 0u;
    waklv = golden + gsize;
    cap = waklv + 4096u;                    /* guc_prep_waklv: one page (:879-883) */
    priv = cap + 4096u;                     /* the null capture list only, see below */
    psize = page_align(m32(fw + 4 * 30));   /* guc_ads_private_data_size (:103-106) */
    end = priv + psize;
    hw_puts("GUCADS base ");
    gt_putx(ADS);
    hw_puts(" size ");
    gt_putx(end - ADS);
    hw_puts(" regs ");
    gt_putd(nreg);
    hw_puts(" golden ");
    gt_putx(golden);
    hw_puts(" capture ");
    gt_putx(cap);
    hw_puts(" private ");
    gt_putx(priv);
    hw_puts(" bytes ");
    gt_putx(psize);
    hw_puts("\n");
    if (end > ADS_END) {
        hw_puts("GUCADS does not fit below ");
        gt_putx(ADS_END);
        hw_puts("; no load\n");
        return 0;
    }
    zero(ADS, end - ADS);
    /* Policies (:161-178): DPC promote time, max work items, engine reset on, valid. */
    s32(POL + 64, 500000);
    s32(POL + 72, 15);
    s32(POL + 76, 0);
    s32(POL + 68, 1);
    /* System info (:885-912): mapping table, engine masks, slices, SFC, doorbells. */
    for (i = 0; i < 512; i++)
        s8(SYSINFO + i, 32);                /* GUC_MAX_INSTANCES_PER_CLASS: unused */
    for (i = 0; i < 5; i++)
        if (present[i])
            s8(SYSINFO + engs[i].gclass * 32u + eng_logical(i), engs[i].inst);
    for (k = 0; k < 4; k++)
        s32(SYSINFO + 512 + 4 * k, mask[k]);
    s32(SYSINFO + 576 + 0, 1);              /* one slice (gen12 slice_mask 1) */
    s32(SYSINFO + 576 + 4, vdbox);          /* SFC: even VDBOX instances (gt/intel_engine_cs.c:725-750) */
    s32(SYSINFO + 576 + 8, (hw_rd(R_DIST_DBS) >> 16 & 0xffu) + 1);
    /* Golden context slots in engine class order (:529-604): LRCA, engine state size. */
    for (k = 0, a = golden; k < 4; k++) {
        /* engine classes 0-3 map to GuC classes 0, 1, 2, 3 (uc/intel_guc_fwif.h:165-172) */
        uint32_t size = (k == 0 ? 14u : 2u) * 4096u;

        if (!mask[k])
            continue;
        s32(ADS + 4180 + 4 * k, size - (4096u + 80u * 4u));     /* LRC_SKIP_SIZE (:523-528) */
        s32(ADS + 4116 + 4 * k, a);
        a += size;
    }
    /*
     * Capture lists (:702-818): the first page holds a list with zero
     * descriptors (16 zero bytes, intel_guc_capture.c getnullheader); here
     * every class, instance and global list points at it.
     */
    for (i = 0; i < 2; i++) {
        for (k = 0; k < 16; k++) {
            s32(ADS + 4252 + 4 * (16 * i + k), cap);
            s32(ADS + 4380 + 4 * (16 * i + k), cap);
        }
        s32(ADS + 4508 + 4 * i, cap);
    }
    s32(ADS + 4100, POL);
    s32(ADS + 4104, SYSINFO);
    /* Register lists (:465-506) in engine id order. */
    for (i = 0, a = REGSET; i < 5; i++) {
        if (!present[i])
            continue;
        n = regset(a, engs[i].base);
        s32(ADS + (engs[i].gclass * 32u + engs[i].inst) * 8u, a);
        s32(ADS + (engs[i].gclass * 32u + engs[i].inst) * 8u + 4, n);
        a += 16 * n;
    }
    /* No w/a KLVs apply to graphics 12.0 (:836-877). Private data last (:941-943). */
    s32(ADS + 4244, priv);
    fl(ADS, end - ADS);
    hw_puts("GUCADS engines vcs ");
    gt_putx(vdbox);
    hw_puts(" vecs ");
    gt_putx(vebox);
    hw_puts(" (media fuse ");
    gt_putx(~fuse);
    hw_puts(") doorbells per sqidi ");
    gt_putd(m32(SYSINFO + 584));
    hw_puts("\n");
    return ADS;
}

/* ---- the load wait (uc/intel_guc_fw.c:100-284) ---- */

/* guc_load_done (:106-150): 1 READY, -1 a failure code, 0 still loading. */
static int load_done(uint32_t st)
{
    switch (st_ukernel(st)) {
    case 0xf0:
        return 1;
    case 0x02: case 0x03: case 0x04: case 0x07: case 0x60:
    case 0x70: case 0x71: case 0x73: case 0x74: case 0x75:
        return -1;
    }
    switch (st_bootrom(st)) {
    case 0x13: case 0x50: case 0x73: case 0x74: case 0x75:
    case 0x77: case 0x79: case 0x7a: case 0x7e: case 0x2b:
        return -1;
    }
    return 0;
}

/* GUC_LOAD_RETRY_LIMIT (debug builds) times 1000 ms (:160-164, :200-209). */
#define LOAD_MS 20000u
#define LOAD_SHOWN 48u

static void st_line(const char *what, uint32_t t, uint32_t st)
{
    hw_puts(what);
    gt_putd(t);
    hw_puts(" ms GUC_STATUS ");
    gt_putx(st);
    hw_puts(" bootrom ");
    gt_putx(st_bootrom(st));
    hw_puts(" ukernel ");
    gt_putx(st_ukernel(st));
    hw_puts("\n");
}

static uint32_t load_wait(void)
{
    uint32_t st, last = ~0u, t0 = now_ms(), t = 0, n, shown = 0, f0 = freq_mhz(), uk, br;
    int done;

    for (n = 0;; n++) {
        st = hw_rd(R_GUC_STATUS);
        t = now_ms() - t0;
        if (st != last) {
            if (shown < LOAD_SHOWN)
                st_line("GUCWAIT +", t, st);
            else if (shown == LOAD_SHOWN)
                hw_puts("GUCWAIT later changes not printed\n");
            shown++;
            last = st;
        }
        done = load_done(st);
        if (done != 0)
            break;
        if (hw_ms != 0 ? t >= LOAD_MS || n >= 400000000u : n >= 4000000u)
            break;
    }
    if (done == 1) {
        hw_puts("GUCLOAD ready after ");
        gt_putd(t);
        hw_puts(" ms, freq ");
        gt_putd(f0);
        hw_puts(" -> ");
        gt_putd(freq_mhz());
        hw_puts(" MHz\n");
        return st;
    }
    /* What Linux prints on a failed load (:212-268). */
    uk = st_ukernel(st);
    br = st_bootrom(st);
    hw_puts(done == 0 ? "GUCLOAD failed (timeout): status " : "GUCLOAD failed: status ");
    gt_putx(st);
    hw_puts(" time ");
    gt_putd(t);
    hw_puts(" ms freq ");
    gt_putd(freq_mhz());
    hw_puts(" MHz status changes ");
    gt_putd(shown);
    hw_puts("\nGUCLOAD status: reset ");
    gt_putd(st & 1u);
    hw_puts(" bootrom ");
    gt_putx(br);
    hw_puts(" ukernel ");
    gt_putx(uk);
    hw_puts(" mia ");
    gt_putx(st >> 16 & 7u);
    hw_puts(" auth ");
    gt_putx(st >> 30);
    hw_puts("\n");
    if (br == 0x13) {
        hw_puts("GUCLOAD invalid key requested, header ");
        gt_putx(hw_rd(R_GUC_HEADER_INFO));
        hw_puts("\n");
    } else if (br == 0x50) {
        hw_puts("GUCLOAD firmware signature verification failed\n");
    } else if (br == 0x2b) {
        hw_puts("GUCLOAD firmware production part check failure\n");
    }
    if (uk == 0x70) {
        hw_puts("GUCLOAD firmware exception, EIP ");
        gt_putx(hw_rd(R_SOFT_SCRATCH + 4 * 13));
        hw_puts("\n");
    } else if (uk == 0x74) {
        hw_puts("GUCLOAD illegal register in save/restore workaround list\n");
    } else if (uk == 0x75) {
        hw_puts("GUCLOAD invalid w/a KLV entry\n");
    } else if (uk == 0x05) {
        hw_puts("GUCLOAD still extracting hwconfig table\n");
    }
    return st;
}

/*
 * Optional HuC upload where Linux does it, after the reset and before the
 * ADS and the parameters (uc/intel_uc.c:485-494): intel_huc_fw_upload
 * (uc/intel_huc_fw.c:277-284) DMAs the CSS header and uCode with
 * HUC_UKERNEL to destination 0 (uc/intel_uc_fw.c:1041-1084, sizes
 * :599-604 as for the GuC). No authentication is requested.
 */
static void huc_upload(void)
{
    uint32_t at = 0, bytes = hw_huc_blob(&at), a, i, hdr, ucode;

    hdr = m32(at + 4 * 1);
    ucode = (m32(at + 4 * 6) - hdr) * 4;
    hw_puts("GUCBOARD HuC: \\kraken\\huc.bin bytes ");
    gt_putd(bytes);
    hw_puts(", CSS version ");
    put_ver(m32(at + 4 * 16));
    if (m32(at + 4 * 6) < hdr || 128u + ucode > bytes) {
        hw_puts(", CSS sizes do not fit the file: skipped\n");
        return;
    }
    for (a = at; a < at + bytes; a += 4096)
        hw_wr64(HW_GGTT_OFF + (a >> 12) * 8, (uint64_t)a | 1);
    hw_wr(HW_R_GFX_FLSH_CNTL, 1);
    hw_wr(R_DMA_ADDR0_LO, at);
    hw_wr(R_DMA_ADDR0_HI, 0);
    hw_wr(R_DMA_ADDR1_LO, 0);
    hw_wr(R_DMA_ADDR1_HI, 7u << 16);        /* WOPCM space */
    hw_wr(R_DMA_SIZE, 128 + ucode);
    hw_wr(R_DMA_CTRL, 0x02010201u);         /* masked: HUC_UKERNEL | START */
    for (i = 0; i < 4000000u && (hw_rd(R_DMA_CTRL) & 1); i++) { }
    hw_puts(hw_rd(R_DMA_CTRL) & 1 ? ", DMA timeout\n" : ", DMA done\n");
    hw_wr(R_DMA_CTRL, 0x02000000u);
}

static uint32_t boot(uint32_t major, uint32_t minor)
{
    uint32_t a, i, st, fw = FW, bytes, hdr, ucode, key, ads, sw, p[6];

    /* The board image supplies the real blob; the guest builds the fake one. */
    bytes = hw_guc_blob(&fw);
    if (bytes == 0) {
        blob(major, minor, 1);
        fw = FW;
    }
    for (a = FW; a < GUC_END; a += 4096)
        hw_wr64(HW_GGTT_OFF + (a >> 12) * 8, (uint64_t)a | 1);
    for (a = ADS; a < ADS_END; a += 4096)
        hw_wr64(HW_GGTT_OFF + (a >> 12) * 8, (uint64_t)a | 1);
    for (a = fw; bytes != 0 && a < fw + bytes; a += 4096)
        hw_wr64(HW_GGTT_OFF + (a >> 12) * 8, (uint64_t)a | 1);
    hw_wr(HW_R_GFX_FLSH_CNTL, 1);
    if (!css_shown) {
        css_print(fw);
        css_shown = 1;
    }
    /* Sizes from the CSS header (Linux v6.1 uc/intel_uc_fw.c:501-504). */
    hdr = m32(fw + 4 * 1);
    ucode = (m32(fw + 4 * 6) - hdr) * 4;
    key = m32(fw + 4 * 7);
    sw = m32(fw + 4 * 16) & 0xffffffu;
    /* RP0 for the load, before the GuC reset (uc/intel_uc.c:476-480). */
    freq_raise();
    /* GuC domain reset, polled as Linux does (gt/intel_reset.c:278, :720-733). */
    hw_wr(R_GDRST, 1u << 3);
    for (i = 0; i < 4000000u && (hw_rd(R_GDRST) & 8); i++) { }
    hw_check("GuC GDRST bit 3 done", hw_rd(R_GDRST) & 8, 0);
    hw_check("GuC status: MIA in reset", hw_rd(R_GUC_STATUS), 1);
    hw_wr(R_WOPCM_SIZE, WOPCM_SIZE);
    hw_wr(R_WOPCM_OFFSET, WOPCM_OFF);
    hw_check("GuC WOPCM size locked", hw_rd(R_WOPCM_SIZE), WOPCM_SIZE | 1);
    hw_check("GuC WOPCM offset valid", hw_rd(R_WOPCM_OFFSET), WOPCM_OFF | 1);
    if (hw_huc_blob != 0)
        huc_upload();
    ads = ads_build(fw);
    if (ads == 0) {
        freq_restore();
        return 0;
    }
    /*
     * Parameters as guc_init_params builds them (uc/intel_guc.c:360-376),
     * written to SOFT_SCRATCH(1 + i) after SOFT_SCRATCH(0) = 0 (:383-401;
     * indices uc/intel_guc_fwif.h:82-132):
     * LOG_PARAMS 0: no log buffer, so not GUC_LOG_VALID (:263-282).
     * WA: POLLCS for graphics 11 to 12.50 (:297-300), PRE_PARSER for
     * graphics 12.0 (:327-329, gt/intel_reset.c:1711-1723), TSC check on
     * RC6 for firmware 70.7.0 and later (:338-343); the others are DG2,
     * 12.70+ or CCS only.
     * FEATURE: SLPC; GuC submission is used, so not DISABLE_SCHEDULER; no
     * PXP control (CONFIG_DRM_I915_PXP is default n, Kconfig) (:242-261).
     * DEBUG: GUC_LOG_DISABLED, logging off (:228-240, fwif.h:123).
     * ADS: its page in bits 20:1 (:284-290). DEVID: device id << 16 |
     * PCI revision (:348-353).
     */
    p[0] = 0;
    p[1] = 1u << 18 | 1u << 14;
    if (sw >= (70u << 16 | 7u << 8))
        p[1] |= 1u << 22;
    p[2] = 1u << 2;
    p[3] = 1u << 6;
    p[4] = (ads >> 12) << 1;
    p[5] = hw_pci_id_rev != 0 ? hw_pci_id_rev : 0x46d0u << 16;
    hw_wr(R_SOFT_SCRATCH, 0);
    for (i = 0; i < 14; i++)
        hw_wr(R_SOFT_SCRATCH + 4 * (1 + i), i < 6 ? p[i] : 0);
    hw_puts("GUCPARAM log ");
    gt_putx(p[0]);
    hw_puts(" wa ");
    gt_putx(p[1]);
    hw_puts(" feature ");
    gt_putx(p[2]);
    hw_puts(" debug ");
    gt_putx(p[3]);
    hw_puts(" ads ");
    gt_putx(p[4]);
    hw_puts(" devid ");
    gt_putx(p[5]);
    hw_puts("\n");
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
     * Wait as Linux does for READY or one of the failure codes
     * (uc/intel_guc_fw.c:106-150, :170-284), up to 20 s by the platform
     * clock, printing every change of the status with the time.
     */
    st = load_wait();
    freq_restore();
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
/* ---- fault report: a CAT error or a context that does not complete ---- */

static int ctx_trouble;
static int cat_seen;              /* a G2H NOTIFY_MEMORY_CAT_ERROR was read */

/*
 * gen8_check_faults and gen8_report_fault for graphics 12 (gt/intel_gt.c:
 * 329-389): RING_FAULT valid, engine, source, type; the address from
 * FAULT_TLB_DATA0/1 and GGTT or PPGTT. Then the copy engine's error and
 * position registers (gt/intel_engine_regs.h:12-209).
 */
static void fault_dump(const char *when)
{
    static const struct { uint16_t off; const char *name; } r[] = {
        { 0x0b8, " ESR " }, { 0x0b0, " EIR " }, { 0x0b4, " EMR " }, { 0x064, " IPEIR " },
        { 0x068, " IPEHR " }, { 0x06c, " INSTDONE " }, { 0x074, " ACTHD " }, { 0x05c, " ACTHD_UDW " },
        { 0x078, " DMA_FADD " }, { 0x060, " DMA_FADD_UDW " }, { 0x140, " BBADDR " }, { 0x168, " BBADDR_UDW " },
        { 0x110, " BBSTATE " }, { 0x034, " HEAD " }, { 0x030, " TAIL " }, { 0x038, " START " },
        { 0x03c, " CTL " }, { 0x180, " CCID " }, { 0x234, " EXECLIST_STATUS_LO " },
        { 0x238, " EXECLIST_STATUS_HI " }, { 0x3a0, " CONTEXT_STATUS_PTR " },
    };
    uint32_t f = hw_rd(R_RING_FAULT), d0 = hw_rd(R_FAULT_DATA0), d1 = hw_rd(R_FAULT_DATA1), i;

    hw_puts("GUCFAULT ");
    hw_puts(when);
    hw_puts(": RING_FAULT ");
    gt_putx(f);
    hw_puts(f & 1u ? " valid engine " : " not valid engine ");
    gt_putd(f >> 12 & 0x1fu);
    hw_puts(" source ");
    gt_putd(f >> 3 & 0xffu);
    hw_puts(" type ");
    gt_putd(f >> 1 & 3u);
    hw_puts("\nGUCFAULT TLB_DATA0 ");
    gt_putx(d0);
    hw_puts(" DATA1 ");
    gt_putx(d1);
    hw_puts(" address ");
    gt_putx((d1 & 0xfu) << 12 | d0 >> 20);
    hw_puts("_");
    gt_putx(d0 << 12);
    hw_puts(d1 & 0x10u ? " GGTT\n" : " PPGTT\n");
    for (i = 0; i < sizeof(r) / sizeof(r[0]); i++) {
        if (i % 4 == 0)
            hw_puts("GUCFAULT BCS");
        hw_puts(r[i].name);
        gt_putx(hw_rd(0x22000u + r[i].off));
        if (i % 4 == 3 || i + 1 == sizeof(r) / sizeof(r[0]))
            hw_puts("\n");
    }
    hw_puts("GUCFAULT LRC head ");
    gt_putx(m32(LRCA + 4096 + 5 * 4));
    hw_puts(" tail ");
    gt_putx(m32(LRCA + 4096 + 7 * 4));
    hw_puts(" breadcrumb ");
    gt_putx(m32(HWSP + 0x100));
    hw_puts("\n");
}

/*
 * G2H NOTIFY_MEMORY_CAT_ERROR 0x6000: the GuC context id, then (newer
 * firmware) a type dword (xe/xe_guc_submit.c:3546-3560;
 * xe/abi/guc_actions_abi.h:151).
 */
static void cat_report(const uint32_t *m, uint32_t n)
{
    hw_puts("GUCCAT G2H NOTIFY_MEMORY_CAT_ERROR context ");
    gt_putd(m[2]);
    if (n >= 4) {
        hw_puts(" type ");
        gt_putx(m[3]);
    } else {
        hw_puts(" (no type dword)");
    }
    hw_puts("\n");
    ctx_trouble = 1;
    cat_seen = 1;
    fault_dump("after the CAT error");
}

static uint32_t g2h(uint32_t *m)
{
    uint32_t n, i;

    for (n = 0; n < 4000000u && m32(G2H_D + 4) == g2h_head; n++)
        (void)hw_rd(R_GUC_STATUS);
    if (m32(G2H_D + 4) == g2h_head) {
        gt_rec("g2h timeout", m, 0, 0, 0);
        ctx_trouble = 1;
        return 0;
    }
    n = (m32(G2H_R + 4 * g2h_head) & 0xff) + 1;
    for (i = 0; i < n && i < 8; i++)
        m[i] = m32(G2H_R + 4 * ((g2h_head + i) % G2H_DW));
    gt_rec("g2h", m, i, 0, 0);
    g2h_head = (g2h_head + n) % G2H_DW;
    s32(G2H_D, g2h_head);
    fl(G2H_D, 4);
    if (i >= 3 && (m[1] & 0xffffu) == 0x6000u)
        cat_report(m, i);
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

/*
 * slpc_shared_data_reset (uc/intel_guc_slpc.c:392-415, :86-117): zeroed,
 * header.size, GTPERF task enabled, BALANCER and DCC disabled (graphics
 * below 12.70). override_params at byte 192, after the header, platform
 * info and task state cache lines; values after its 8 bit-words
 * (uc/abi/guc_actions_slpc_abi.h:48-72, struct slpc_shared_data).
 */
static void slpc_reset_data(void)
{
    static const uint8_t val[6] = { 1, 0, 0, 1, 0, 1 };   /* ids 0-5: GTPERF on, BALANCER off, DCC off */
    uint32_t i;

    zero(SLPC, SLPC_BYTES);
    s32(SLPC, SLPC_BYTES);
    s32(SLPC + 192, 0x3fu);
    for (i = 0; i < 6; i++)
        s32(SLPC + 224 + 4 * i, val[i]);
    fl(SLPC, SLPC_BYTES);
}

/* guc_action_enable_usage_stats: each engine's record gets context index ~0 (uc/intel_guc_submission.c:1585-1601). */
static void usage_reset(void)
{
    uint32_t i, r;

    for (i = 0; i < 5; i++) {
        if (!eng_present[i])
            continue;
        r = USAGE + (engs[i].gclass * 32u + eng_logical(i)) * 32u;
        s32(r, 0xffffffffu);
        s32(r + 4, 0);
        s32(r + 12, 0);
        fl(r, 32);
    }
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

    slpc_reset_data();
    usage_reset();
    /* No HuC uploaded: the board's firmware answers error 0x70 (run 3). */
    hw_check("GuC AUTHENTICATE_HUC without a HuC: error 0x70", request(huc, 2), FAIL(0x70));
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
    if (m32(HWSP + 0x100) != v) {
        ctx_trouble = 1;
        fault_dump("breadcrumb timeout");
    }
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
    hw_check("GuC fill: BCS user interrupt only",
             bcs_vec() & ((1u << 0) | (1u << 4) | (1u << 8)), 1u << 0);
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

/*
 * Board image drawing, after guc_test (hw.h). XY_COLOR_BLT in the 7-dword
 * form Linux emits on graphics 8 and later: 32 bpp with both byte-mask bits,
 * ROP 0xF0, linear pitch in bytes, 48-bit base (Linux 7.4
 * gt/intel_migrate.c:962-969, gt/intel_gpu_commands.h:240, 274-280; T2i:
 * 55730-55803). The breadcrumb store, flush and notify are fill()'s. It
 * prints only a CAT error's report; guc_blit_print gives the outcome.
 */
static uint32_t blit_id;
static int blit_on, blit_bc, blit_cat, blit_off;

int guc_blit(uint32_t id, uint32_t va, uint32_t pitch, const struct hw_rect *r, uint32_t n)
{
    const uint32_t bc = 0x00d4a3u + id;
    uint32_t i, t, m[8];
    int on, off, ret;

    rp = RING;
    zero(RING, 4096);
    zero(HWSP + 0x100, 4);
    fl(HWSP + 0x100, 4);
    for (i = 0; i < n; i++) {
        emit((2u << 29) | (0x50u << 22) | (3u << 20) | 5);
        emit((3u << 24) | (0xf0u << 16) | pitch);
        emit(r[i].y << 16 | r[i].x);
        emit((r[i].y + r[i].h) << 16 | (r[i].x + r[i].w));
        emit(va);
        emit(0);
        emit(r[i].color);
    }
    emit((0x26u << 23) | (1u << 21) | (1u << 14) | (1u << 8) | 2);  /* flush, store idx, notify */
    emit(0x100 | 4);
    emit(0);
    emit(bc);
    emit(0x02u << 23);                              /* MI_USER_INTERRUPT */
    t = tail();
    fl(RING, t);
    bcs_lrc(LRCA, RING, t);
    fl(LRCA, 2 * 4096);
    ctx_trouble = 0;
    cat_seen = 0;
    reg(id);
    event3(A_MODE_SET, id, 1);
    on = g2h_is(A_MODE_DONE, id, 1, 4);
    wait_bc(bc);
    hw_spin(2000);
    if (!cat_seen && m32(G2H_D + 4) != g2h_head)
        (void)g2h(m);                               /* a CAT error after the breadcrumb */
    ret = cat_seen ? 1 : !on || m32(HWSP + 0x100) != bc ? 2 : 0;
    event3(A_MODE_SET, id, 0);
    event2(A_DEREG, id);
    off = g2h_is(A_MODE_DONE, id, 0, 4);
    off = g2h_is(A_DEREG_DONE, id, 0, 3) && off;
    blit_id = id;
    blit_on = on;
    blit_bc = m32(HWSP + 0x100) == bc;
    blit_cat = cat_seen;
    blit_off = off;
    return ret;
}

/* What the last guc_blit saw (printed later: the console must not scroll over the screen). */
void guc_blit_print(void)
{
    hw_puts("GUCDRAW context ");
    gt_putd(blit_id);
    hw_puts(blit_on ? ": enabled" : ": no MODE_DONE(enable)");
    hw_puts(blit_bc ? ", breadcrumb landed" : ", no breadcrumb");
    hw_puts(blit_cat ? ", CAT error" : "");
    hw_puts(blit_off ? ", disabled and deregistered\n" : ", disable/deregister not confirmed\n");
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

    hw_check("GuC second boot: uKernel READY", st_ukernel(st), 0xf0);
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
    ctx_trouble = 0;
    fake_vf = 0;
    bcs_guc_setup();
    if (has(cmd, "mode=guc-v69")) {
        hw_check("GuC 69.0.x refused: uKernel EXCEPTION (lax)", boot(69, 0), ST_BADVER);
        return 0;
    }
    if (has(cmd, "mode=guc-css706")) {
        /* A 70.6 header carries the submission version in vf_version. */
        fake_vf = 1u << 16 | 2u << 8 | 3u;
        hw_check("GuC 70.6.1 boots (NOTE: not the pinned 70.1.x)", st_ukernel(boot(70, 6)), 0xf0);
        return 0;
    }
    st = boot(70, 1);
    /* Linux checks only the uKernel field (uc/intel_guc_fw.c:106-116); MIA varies. */
    hw_check("GuC boot: uKernel READY", st_ukernel(st), 0xf0);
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
    if (!reset_reload()) {
        if (ctx_trouble)
            fault_dump("at the end");
        return ~0u;
    }
    if (ctx_trouble)
        fault_dump("at the end");
    if (has(cmd, "trace=dump"))
        gt_dump();
    d = gt_compare(guc_trace_exp, 40);
    hw_check("GuC trace: lines that differ from guc_trace.exp", d, 0);
    return d;
}
