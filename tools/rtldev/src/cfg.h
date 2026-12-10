/*
 * rtldev configuration space: the board's reset image (cfg_board.h) and
 * the bytes a write may change, with the INTx-only variant (--intx-only:
 * no MSI or MSI-X capability, so a driver that needs a message interrupt
 * must refuse the function). Host-independent, so test/unit.c checks it.
 */
#ifndef RTLDEV_CFG_H
#define RTLDEV_CFG_H

#include <stdint.h>

#define CFG_SPACE_SIZE  4096

/* Capabilities of the board function (board lspci -vvv, 01:00.0). */
#define CAP_PM      0x40
#define CAP_MSI     0x50
#define CAP_EXP     0x70
#define CAP_MSIX    0xb0
#define ECAP_AER    0x100
#define ECAP_LTR    0x170
#define ECAP_L1SS   0x178

/* The whole 4 KiB reset image into cfg. intx_only: the MSI (0x50) and
 * MSI-X (0xb0) capabilities are unlinked (PM points to Express, Express
 * ends the list) and their bytes zeroed; the interrupt pin stays INTA. */
void cfg_image(uint8_t *cfg, int intx_only);

/* Whether a configuration write may change the byte at off (outside the
 * standard header, which belongs to libvfio-user and QEMU). */
int cfg_writable(uint32_t off, int intx_only);

#endif
