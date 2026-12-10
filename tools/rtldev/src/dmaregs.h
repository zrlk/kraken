/* tools/rtldev: the DMA region table (src/dmaregs.c). */
#ifndef RTLDEV_DMAREGS_H
#define RTLDEV_DMAREGS_H

#include <stddef.h>

#include "libvfio-user.h"

/* The most DMA regions the device takes (libvfio-user's default is 16). */
#define RTL_DMA_REGIONS 1024

/* After vfu_setup_device_dma and before vfu_realize_ctx: room for n DMA regions.
 * 0, or -1 (errno set) when the table cannot be made. */
int rtl_dma_regions(vfu_ctx_t *ctx, size_t n);

#endif
