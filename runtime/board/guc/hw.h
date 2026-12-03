/* Helpers of the gfxdev test guest shared by its parts (main.c defines them). */
#ifndef GFXTEST_HW_H
#define GFXTEST_HW_H

#include <stdint.h>

#include "coh.h"

#define HW_GGTT_OFF 0x800000u
#define HW_R_GFX_FLSH_CNTL 0x101008u
#define HW_R_GFX_MSTR_INTR 0x190010u
#define HW_R_PLANE_SURF_1_A 0x7019cu
#define HW_SURF_GGTT 0x01000000u
#define HW_SURF_PA 0x02000000u

uint32_t hw_rd(uint32_t off);
void hw_wr(uint32_t off, uint32_t v);
void hw_wr64(uint32_t off, uint64_t v);
void hw_check(const char *what, uint32_t got, uint32_t want);
void hw_puts(const char *s);
uint32_t hw_msis(void);
uint32_t hw_iir_seen(void);
void hw_clear_iir_seen(void);
void hw_spin(uint32_t n);
/*
 * Platform hooks for the board image (test/board/efi.c); the QEMU guest's
 * (main.c) are trivial. hw_inval: make the CPU see what the device wrote to
 * [a, a + bytes) (guest: nothing to do). hw_guc_blob: the GuC blob to load,
 * its size in bytes and its address in *at; 0 means the guest builds its
 * fake blob.
 */
void hw_inval(uint32_t a, uint32_t bytes);
uint32_t hw_guc_blob(uint32_t *at);
/*
 * Optional board facts, defined in guc.c and set by the board image before
 * guc_test (the QEMU guest leaves them 0): hw_ms, a millisecond clock for
 * the GuC load wait (0: the wait counts polls); hw_pci_id_rev, the PCI
 * device id << 16 | revision for GUC_CTL_DEVID (0: 0x46d0 << 16, revision
 * 0); hw_huc_blob, like hw_guc_blob for a HuC blob (0: no HuC upload).
 */
extern uint32_t (*hw_ms)(void);
extern uint32_t hw_pci_id_rev;
extern uint32_t (*hw_huc_blob)(uint32_t *at);

/* bcs.c: copy engine tests (mode=bcs*), and its part of the MSI handler. */
void bcs_test(const char *cmd, const struct coh_mode *cm);
void bcs_isr(void);
/* bcs.c helpers for the GuC tests: engine and PPGTT setup, ring context, vector. */
void bcs_guc_setup(void);
void bcs_lrc(uint32_t lrca, uint32_t ring, uint32_t tail);
uint32_t bcs_vec(void);
void bcs_vec_clear(void);
/*
 * Board image drawing (test/board/efi.c): bcs_map_ggtt maps the pages behind
 * bytes at GGTT address ggtt into the copy engine's PPGTT at HW_DRAW_VA and
 * returns the page count (0: a GGTT entry is not present or the range is
 * larger than HW_DRAW_MAX); it reports the first GGTT entry and whether the
 * pages are physically contiguous. bcs_ggtt_pa: the physical address behind
 * a GGTT address (~0 if not present).
 */
#define HW_DRAW_VA  0x30000000u
#define HW_DRAW_MAX 0x02000000u
#define HW_FILL_VA  0x10000000u     /* ordinary memory, 2 MiB, at HW_FILL_PA */
#define HW_FILL_PA  0x04200000u
struct hw_map_info { uint64_t first_pte; uint32_t pages, contiguous; };
uint32_t bcs_map_ggtt(uint32_t ggtt, uint32_t bytes, struct hw_map_info *mi);
uint64_t bcs_ggtt_pa(uint32_t ggtt);

/*
 * guc.c: GuC tests (mode=guc*), and its part of the MSI handler. guc_test
 * returns the number of lines in which the message trace differs from the
 * expected one (mode=guc; 0 in the other modes, ~0 if the GuC did not boot).
 */
uint32_t guc_test(const char *cmd, const struct coh_mode *cm);
/*
 * guc.c, board image only, after guc_test with the GuC running: one
 * XY_COLOR_BLT per rectangle into the surface at PPGTT address va (pitch in
 * bytes), submitted with a new GuC context id, then a flush, a breadcrumb
 * store and a user interrupt; the context is disabled and deregistered
 * afterwards. Returns 0 when the breadcrumb landed and no CAT error came,
 * 1 on a CAT error (G2H NOTIFY_MEMORY_CAT_ERROR; the fault registers are
 * printed), 2 on any other failure. guc_blit_print prints what the last
 * one saw (context, breadcrumb, CAT error, deregistration).
 */
struct hw_rect { uint32_t x, y, w, h, color; };
int guc_blit(uint32_t id, uint32_t va, uint32_t pitch, const struct hw_rect *r, uint32_t n);
void guc_blit_print(void);
void guc_isr(void);

#endif
