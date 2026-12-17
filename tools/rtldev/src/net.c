/*
 * rtldev: the stream framing of QEMU's -netdev stream, the netdev the hub
 * harness peers with a hubport (qemu_hub.py:73-74). Each frame is a 4-byte
 * big-endian length followed by the frame, without FCS: QEMU sends
 * htonl(size) then the bytes (QEMU 11.0.5 net/stream_data.c:34-41), and the
 * harness's injection port sends len(frame).to_bytes(4, "big") + frame
 * (qemu_hub.py:115).
 */
#include <string.h>

#include "rtl.h"

void
rtl_frame_header(uint32_t len, uint8_t hdr[4])
{
    hdr[0] = (uint8_t)(len >> 24);
    hdr[1] = (uint8_t)(len >> 16);
    hdr[2] = (uint8_t)(len >> 8);
    hdr[3] = (uint8_t)len;
}

int
rtl_framer_feed(struct rtl_framer *f, const uint8_t *b, uint32_t n,
                void (*frame)(void *opaque, const uint8_t *frame, uint32_t len), void *opaque)
{
    while (n > 0) {
        uint32_t want, take;

        if (f->have < 4) {
            want = 4;
        } else {
            uint32_t len = (uint32_t)f->buf[0] << 24 | f->buf[1] << 16 | f->buf[2] << 8 | f->buf[3];

            if (len == 0 || len > RTL_MAX_FRAME) {
                return -1;
            }
            want = 4 + len;
        }
        take = want - f->have < n ? want - f->have : n;
        memcpy(f->buf + f->have, b, take);
        f->have += take;
        b += take;
        n -= take;
        if (f->have == want && want > 4) {
            frame(opaque, f->buf + 4, want - 4);
            f->have = 0;
        }
    }
    /* A header that completes at the end of the input is checked now. */
    if (f->have == 4) {
        uint32_t len = (uint32_t)f->buf[0] << 24 | f->buf[1] << 16 | f->buf[2] << 8 | f->buf[3];

        if (len == 0 || len > RTL_MAX_FRAME) {
            return -1;
        }
    }
    return 0;
}
