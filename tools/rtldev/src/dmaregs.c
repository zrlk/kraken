/* tools/rtldev: the DMA region table (untrusted tooling).
 *
 * libvfio-user's vfu_setup_device_dma makes a controller for MAX_DMA_REGIONS (16)
 * regions, and QEMU with intel-iommu gives the device one region per mapping it
 * replays.  A driver that maps every buffer on its own (the receive pool of
 * Scc/Test/rtl/RxPool.u: 32 buffers, each its own creation and mapping, besides the
 * rings and the tally block) needs more, and the board's chip has no such limit.
 * rtl_dma_regions replaces the controller, still empty before vfu_realize_ctx, with one
 * for n regions.  Built with libvfio-user's own flags: it needs the library's private
 * headers (the library itself is unchanged). */
#include <stddef.h>
#include <stdint.h>

#include "private.h"
#include "dma.h"

#include "dmaregs.h"

int
rtl_dma_regions(vfu_ctx_t *ctx, size_t n)
{
    dma_controller_t *d = dma_controller_create(ctx, n, MAX_DMA_SIZE);

    if (d == NULL) {
        return -1;
    }
    if (ctx->dma != NULL) {
        dma_controller_destroy(ctx->dma);
    }
    ctx->dma = d;
    return 0;
}
