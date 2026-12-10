/*
 * rtldev configuration space image and write mask (cfg.h).
 */
#include <string.h>

#include "cfg.h"
#include "cfg_board.h"

void
cfg_image(uint8_t *cfg, int intx_only)
{
    size_t i;

    memset(cfg, 0, CFG_SPACE_SIZE);
    for (i = 0; i < sizeof(cfg_board) / sizeof(cfg_board[0]); i++) {
        memcpy(cfg + cfg_board[i].off, cfg_board[i].b, 16);
    }
    if (intx_only) {
        /* PM (0x40) -> Express (0x70) -> end: MSI (0x50, 14 bytes with the
         * 64-bit address) and MSI-X (0xb0, 12 bytes) leave the list. */
        cfg[CAP_PM + 1] = CAP_EXP;
        cfg[CAP_EXP + 1] = 0x00;
        memset(cfg + CAP_MSI, 0, 0x0e);
        memset(cfg + CAP_MSIX, 0, 0x0c);
    }
}

/* Bytes a write may change outside the standard header (PCI Express 6.0
 * register attributes; I: the vendor area 0x700-0xfff is stored as
 * written, design 1.1). */
int
cfg_writable(uint32_t off, int intx_only)
{
    if (!intx_only &&
        ((off >= CAP_MSI + 2 && off < CAP_MSI + 0x0e) ||     /* MSI control, address, data */
         (off >= CAP_MSIX + 3 && off < CAP_MSIX + 4))) {     /* MSI-X enable, mask */
        return 1;
    }
    return (off >= CAP_PM + 4 && off < CAP_PM + 6) ||          /* PMCSR */
           (off >= CAP_EXP + 8 && off < CAP_EXP + 0x0a) ||     /* DevCtl */
           (off >= CAP_EXP + 0x10 && off < CAP_EXP + 0x12) ||  /* LnkCtl */
           (off >= CAP_EXP + 0x28 && off < CAP_EXP + 0x2a) ||  /* DevCtl2 */
           (off >= CAP_EXP + 0x30 && off < CAP_EXP + 0x32) ||  /* LnkCtl2 */
           (off >= ECAP_AER + 4 && off < ECAP_AER + 0x1c) ||   /* AER status, masks, control */
           (off >= ECAP_LTR + 4 && off < ECAP_LTR + 8) ||      /* LTR latencies */
           (off >= ECAP_L1SS + 8 && off < ECAP_L1SS + 0x10) || /* L1SS control */
           (off >= 0x700 && off < CFG_SPACE_SIZE);
}
