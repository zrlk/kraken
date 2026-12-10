/*
 * rtldev: the TX and RX engines (descriptor rings, OWN handover, RingEnd
 * wrap), the offloads (padding, VLAN, checksum v2, TCP segmentation in the
 * Linux v2 form), the receive filter and the counter block.
 *
 * Citations as in regs.c: "M:n" = Linux 7.4-rc4 r8169_main.c line n,
 * "F:n"/"FH:n" = FreeBSD if_re.c / if_rlreg.h. "I:" marks behaviour that
 * neither driver's source nor a board fact fixes; each says what was
 * checked.
 */
#include <stdlib.h>
#include <string.h>

#include "rtl.h"

#define ETH_HLEN    14
#define ETH_ZLEN    60
#define VLAN_HLEN   4
#define ETH_P_IP    0x0800
#define ETH_P_IPV6  0x86dd
#define ETH_P_8021Q 0x8100
#define IPPROTO_TCP 6
#define IPPROTO_UDP 17

/* The longest run of descriptors the engines walk without finding
 * RingEnd. I: the hardware has no ring length register (both drivers use
 * 256 entries, M:75, FH:780, and mark the end with RingEnd); a ring with
 * no RingEnd in 1024 entries is treated as a driver fault. */
#define RING_MAX    1024

static uint32_t
win32(const struct rtl *m, uint32_t off)
{
    return (uint32_t)m->win[off] | (uint32_t)m->win[off + 1] << 8 |
           (uint32_t)m->win[off + 2] << 16 | (uint32_t)m->win[off + 3] << 24;
}

static uint16_t
win16(const struct rtl *m, uint32_t off)
{
    return (uint16_t)(m->win[off] | m->win[off + 1] << 8);
}

static uint32_t le32(const uint8_t *p) { return p[0] | p[1] << 8 | p[2] << 16 | (uint32_t)p[3] << 24; }
static uint64_t le64(const uint8_t *p) { return le32(p) | (uint64_t)le32(p + 4) << 32; }
static void put_le32(uint8_t *p, uint32_t v) { p[0] = v; p[1] = v >> 8; p[2] = v >> 16; p[3] = v >> 24; }
static void put_le64(uint8_t *p, uint64_t v) { put_le32(p, (uint32_t)v); put_le32(p + 4, (uint32_t)(v >> 32)); }
static void put_le16(uint8_t *p, uint16_t v) { p[0] = v; p[1] = v >> 8; }
static uint16_t be16(const uint8_t *p) { return (uint16_t)(p[0] << 8 | p[1]); }
static uint32_t be32(const uint8_t *p) { return (uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3]; }
static void put_be16(uint8_t *p, uint16_t v) { p[0] = v >> 8; p[1] = (uint8_t)v; }
static void put_be32(uint8_t *p, uint32_t v) { p[0] = v >> 24; p[1] = v >> 16; p[2] = v >> 8; p[3] = (uint8_t)v; }

static int
dma_read(struct rtl *m, uint64_t a, void *b, uint32_t n)
{
    return m->ops != NULL && m->ops->dma_read != NULL ? m->ops->dma_read(m->opaque, a, b, n) : -1;
}

static int
dma_write(struct rtl *m, uint64_t a, const void *b, uint32_t n)
{
    return m->ops != NULL && m->ops->dma_write != NULL ? m->ops->dma_write(m->opaque, a, b, n) : -1;
}

void
ring_reset(struct rtl *m)
{
    m->tx_idx = m->rx_idx = 0;
    m->tx_kick = 0;
    m->tx_busy = 0;
    m->cntr_cmd = 0;
    if (m->race_n != 0) {
        rtl_log(m, "rx-race: %u held frame(s) dropped by the reset", m->race_n);
    }
    while (m->race_n != 0) {
        free(m->race_q[--m->race_n].f);
    }
    memset(m->slot_addr, 0, sizeof(m->slot_addr));
    if (m->tx_race_held || m->tx_hold_held) {
        rtl_log(m, "tx-race/tx-hold: held TX pass dropped by the reset");
    }
    m->tx_race_held = m->tx_hold_held = 0;
    m->tx_held_due_ns = 0;
    memset(m->zc_addr, 0, sizeof(m->zc_addr));
}

/* --zc-check: a buffer's key: its host address when the host can tell (one
 * buffer mapped at two IOVAs, as lend and devMapO may do, has one host
 * address), else its bus address. */
static uint64_t
zc_key(struct rtl *m, uint64_t addr)
{
    uintptr_t h = m->ops != NULL && m->ops->dma_host != NULL ? m->ops->dma_host(m->opaque, addr) : 0;

    return h != 0 ? (uint64_t)h : addr;
}

/* --zc-check: the TX frame whose first descriptor is idx with buffer addr. */
static void
zc_tx_check(struct rtl *m, unsigned idx, uint64_t addr)
{
    uint64_t rb = (uint64_t)win32(m, R_RXDESC_HI) << 32 | win32(m, R_RXDESC_LO);
    uint64_t key = zc_key(m, addr);
    unsigned k;

    for (k = 0; k < 1024; k++) {
        if (m->zc_addr[k] != 0 && key >= m->zc_addr[k] && key < m->zc_addr[k] + m->zc_size[k]) {
            break;
        }
    }
    if (k == 1024) {
        m->zc_from_other++;
        rtl_log(m, "zc: tx desc %u from non-rx buffer 0x%llx", idx, (unsigned long long)addr);
    } else {
        uint8_t d[4] = { 0 };

        m->zc_from_rx++;
        rtl_log(m, "zc: tx desc %u from rx slot %u (bus 0x%llx)", idx, k, (unsigned long long)addr);
        if (dma_read(m, rb + 16u * k, d, 4) == 0 && (le32(d) & DESC_OWN)) {
            m->zc_armed++;
            rtl_refuse(m, "zc: TX desc %u sends from RX slot %u's buffer 0x%llx while that slot is "
                       "armed again (OWN set): the NIC may write it during the send", idx, k,
                       (unsigned long long)addr);
        }
    }
    if (m->p.zc_ro) {
        uint8_t b = 0;

        if (dma_read(m, addr, &b, 1) == 0 && dma_write(m, addr, &b, 1) == 0) {
            m->zc_writable++;
            rtl_log(m, "zc: tx desc %u buffer 0x%llx is writable by the device", idx,
                    (unsigned long long)addr);
        } else {
            m->zc_ro++;
            rtl_log(m, "zc: tx desc %u buffer 0x%llx is read-only for the device (write refused)",
                    idx, (unsigned long long)addr);
        }
    }
}

/* ---- checksums ---- */

static uint32_t
sum16(uint32_t s, const uint8_t *p, uint32_t n)
{
    uint32_t i;

    for (i = 0; i + 1 < n; i += 2) {
        s += be16(p + i);
    }
    if (n & 1) {
        s += (uint32_t)p[n - 1] << 8;
    }
    return s;
}

static uint16_t
fold(uint32_t s)
{
    while (s >> 16) {
        s = (s & 0xffff) + (s >> 16);
    }
    return (uint16_t)~s;
}

/* The pseudo-header sum for an L4 segment of len bytes and protocol proto,
 * over the IPv4 or IPv6 header at ip. */
static uint32_t
pseudo(const uint8_t *ip, int v6, uint8_t proto, uint32_t len)
{
    uint32_t s = 0;

    if (v6) {
        s = sum16(s, ip + 8, 32);
        s += len >> 16;
        s += len & 0xffff;
    } else {
        s = sum16(s, ip + 12, 8);
        s += len;
    }
    return s + proto;
}

/* Where a frame's headers are: L3 after any 802.1Q tags, its version, the
 * L4 offset and protocol (IPv6: the next header of the fixed header; I:
 * extension headers are not walked, neither driver asks for checksums over
 * them: Linux's IPv6 path uses ipv6_hdr()->nexthdr, M:5024-5027), and the
 * L3 payload end from the IP length field. */
struct hdrs {
    uint32_t l3, l4, end;
    int v6, frag;
    uint8_t proto;
};

static int
parse(const uint8_t *f, uint32_t len, struct hdrs *h)
{
    uint32_t off = 12;
    uint16_t type;

    memset(h, 0, sizeof(*h));
    if (len < ETH_HLEN) {
        return -1;
    }
    type = be16(f + off);
    while (type == ETH_P_8021Q && off + 6 <= len) {
        off += 4;
        type = be16(f + off);
    }
    h->l3 = off + 2;
    if (type == ETH_P_IP) {
        uint32_t ihl, tot;

        if (h->l3 + 20 > len || (f[h->l3] >> 4) != 4) {
            return -1;
        }
        ihl = (uint32_t)(f[h->l3] & 0xf) * 4;
        tot = be16(f + h->l3 + 2);
        if (ihl < 20 || tot < ihl || h->l3 + tot > len) {
            return -1;
        }
        h->l4 = h->l3 + ihl;
        h->end = h->l3 + tot;
        h->proto = f[h->l3 + 9];
        h->frag = (be16(f + h->l3 + 6) & 0x3fff) != 0;
        return 0;
    }
    if (type == ETH_P_IPV6) {
        if (h->l3 + 40 > len || (f[h->l3] >> 4) != 6) {
            return -1;
        }
        h->v6 = 1;
        h->l4 = h->l3 + 40;
        h->end = h->l4 + be16(f + h->l3 + 4);
        h->proto = f[h->l3 + 6];
        if (h->end > len) {
            return -1;
        }
        return 0;
    }
    return -1;
}

static void
ipv4_csum(uint8_t *f, const struct hdrs *h)
{
    put_be16(f + h->l3 + 10, 0);
    put_be16(f + h->l3 + 10, fold(sum16(0, f + h->l3, h->l4 - h->l3)));
}

/* Fills the TCP or UDP checksum of the segment [l4, end). */
static void
l4_csum(uint8_t *f, const struct hdrs *h, uint8_t proto)
{
    uint32_t n = h->end - h->l4, at = h->l4 + (proto == IPPROTO_TCP ? 16 : 6);
    uint16_t c;

    put_be16(f + at, 0);
    c = fold(sum16(pseudo(f + h->l3, h->v6, proto, n), f + h->l4, n));
    if (proto == IPPROTO_UDP && c == 0) {
        c = 0xffff;     /* RFC 768: a computed 0 is sent as all ones */
    }
    put_be16(f + at, c);
}

/* Whether the TCP or UDP checksum of [l4, end) is right. */
static int
l4_ok(const uint8_t *f, const struct hdrs *h, uint8_t proto)
{
    uint32_t n = h->end - h->l4;

    if (proto == IPPROTO_UDP && !h->v6 && be16(f + h->l4 + 6) == 0) {
        return 1;       /* RFC 768: no checksum over IPv4 */
    }
    return fold(sum16(pseudo(f + h->l3, h->v6, proto, n), f + h->l4, n)) == 0;
}

/* ---- CRC-32 (IEEE 802.3) ---- */

static uint32_t
crc32_le(const uint8_t *p, uint32_t n)
{
    uint32_t c = 0xffffffffu, i;
    int k;

    for (i = 0; i < n; i++) {
        c ^= p[i];
        for (k = 0; k < 8; k++) {
            c = (c >> 1) ^ (0xedb88320u & -(c & 1));
        }
    }
    return ~c;
}

/* Linux's ether_crc (big-endian bit order, not inverted), whose top 6 bits
 * index the multicast filter (M:3153; FreeBSD the same, F:662). */
static uint32_t
ether_crc_be(const uint8_t *p, uint32_t n)
{
    uint32_t c = 0xffffffffu, i;
    int k;

    for (i = 0; i < n; i++) {
        uint8_t b = p[i];

        for (k = 0; k < 8; k++, b >>= 1) {
            c = (c << 1) ^ ((((c >> 31) ^ b) & 1) ? 0x04c11db7u : 0);
        }
    }
    return c;
}

/* ---- TX ---- */

static void
wire(struct rtl *m, const uint8_t *f, uint32_t len, uint32_t opts2)
{
    uint8_t out[RTL_MAX_FRAME + VLAN_HLEN];
    uint32_t n = 0;

    if (opts2 & TXD_VLAN) {
        /* The tag is byte-swapped in opts2 15:0 (M:2087-2091, FH:673-674). */
        uint16_t tci = (uint16_t)((opts2 & 0xff) << 8 | (opts2 >> 8 & 0xff));

        memcpy(out, f, 12);
        put_be16(out + 12, ETH_P_8021Q);
        put_be16(out + 14, tci);
        memcpy(out + 16, f + 12, len - 12);
        n = len + VLAN_HLEN;
    } else {
        memcpy(out, f, len);
        n = len;
    }
    /* Padding to 60 bytes: Linux does not pad for VER_46 (M:4950-4973) and
     * FreeBSD sets AUTOPAD for the 8168H (F:1528), so the chip pads.
     * I: padded after the tag is inserted (the frame on the wire is at
     * least 60 bytes); not checked against silicon. */
    if (n < ETH_ZLEN) {
        memset(out + n, 0, ETH_ZLEN - n);
        n = ETH_ZLEN;
    }
    m->cnt.tx_packets++;
    if (m->ops != NULL && m->ops->tx_frame != NULL) {
        m->ops->tx_frame(m->opaque, out, n);
    }
}

/* Checksum v2 (M:5017-5041, FH:676-678): IPv4 header checksum on IPv4_CS,
 * TCP or UDP checksum at the L4 offset of opts2 27:18. Returns -1 after a
 * refusal. */
static int
tx_csum(struct rtl *m, uint8_t *f, uint32_t len, uint32_t opts2, unsigned e)
{
    struct hdrs h;
    uint32_t off = (opts2 >> 18) & 0x3ff;
    int tcp = (opts2 & TXD_TCP_CS) != 0, udp = (opts2 & TXD_UDP_CS) != 0;
    int v4 = (opts2 & TXD_IPV4_CS) != 0, v6 = (opts2 & TXD_IPV6_CS) != 0;

    if ((tcp && udp) || (v4 && v6)) {
        rtl_refuse(m, "TX desc %u opts2 0x%08x: checksum bits TCP(30)+UDP(31) or IPv4(29)+IPv6(28) "
                   "together", e, opts2);
        return -1;
    }
    if (parse(f, len, &h) != 0 || (v4 && h.v6) || (v6 && !h.v6)) {
        rtl_refuse(m, "TX desc %u opts2 0x%08x: checksum bits on a frame that is not %s", e, opts2,
                   v6 ? "IPv6" : v4 ? "IPv4" : "IP");
        return -1;
    }
    if ((tcp || udp) && !v4 && !v6) {
        rtl_refuse(m, "TX desc %u opts2 0x%08x: TCP/UDP checksum (bits 30/31) without IPv4(29) "
                   "or IPv6(28)", e, opts2);
        return -1;
    }
    if (off != 0) {
        if (off != h.l4) {
            rtl_refuse(m, "TX desc %u opts2 0x%08x: L4 offset (bits 27:18) %u, the headers put L4 "
                       "at %u", e, opts2, off, h.l4);
            return -1;
        }
    } else if (tcp || udp) {
        /* I: an offset of 0 (FreeBSD sets none, F:2905-2913) makes the chip
         * find L4 from the IP header; neither source says how the silicon
         * locates it. */
        rtl_log(m, "TX desc %u: checksum with L4 offset 0: L4 found by parsing at %u", e, h.l4);
    }
    if ((tcp && h.proto != IPPROTO_TCP) || (udp && h.proto != IPPROTO_UDP)) {
        rtl_refuse(m, "TX desc %u opts2 0x%08x: %s checksum bit on IP protocol %u", e, opts2,
                   tcp ? "TCP(30)" : "UDP(31)", h.proto);
        return -1;
    }
    if (v4) {
        ipv4_csum(f, &h);
    }
    if (tcp || udp) {
        l4_csum(f, &h, h.proto);
    }
    return 0;
}

/* TCP segmentation, Linux v2 form (M:5000-5016): opts1 GTSENV4/6, the TCP
 * header offset in opts1 24:18, the MSS in opts2 28:18. Each segment gets
 * the headers with the IP length (and IPv4 id + n, header checksum), the
 * TCP sequence number + n * MSS, FIN and PSH only on the last segment, CWR
 * only on the first, and a fresh TCP checksum. I: these per-segment rules
 * are the usual TSO contract (Linux's software GSO, net/ipv4/tcp_offload.c,
 * does the same); the silicon's rules are not documented. */
static int
tx_tso(struct rtl *m, uint8_t *f, uint32_t len, uint32_t opts1, uint32_t opts2, unsigned e)
{
    uint8_t seg[RTL_MAX_FRAME];
    struct hdrs h;
    uint32_t thoff = (opts1 >> 18) & 0x7f, mss = (opts2 >> 18) & 0x7ff;
    uint32_t hlen, pay, done, seq, n;
    uint16_t id = 0;
    int v6 = (opts1 & TXD_GTSENV6) != 0;

    if ((opts1 & TXD_GTSENV4) && v6) {
        rtl_refuse(m, "TX desc %u opts1 0x%08x: GTSENV4(26) and GTSENV6(25) together", e, opts1);
        return -1;
    }
    if (parse(f, len, &h) != 0 || h.v6 != v6 || h.proto != IPPROTO_TCP) {
        rtl_refuse(m, "TX desc %u opts1 0x%08x: GTSENV%c on a frame that is not TCP over IPv%c", e,
                   opts1, v6 ? '6' : '4', v6 ? '6' : '4');
        return -1;
    }
    if (thoff != h.l4 || mss == 0 || h.l4 + 20 > len) {
        rtl_refuse(m, "TX desc %u: TSO TCP offset (opts1 24:18) %u (headers: %u), MSS (opts2 "
                   "28:18) %u", e, thoff, h.l4, mss);
        return -1;
    }
    hlen = h.l4 + (uint32_t)(f[h.l4 + 12] >> 4) * 4;
    if (hlen > len) {
        rtl_refuse(m, "TX desc %u: TSO frame shorter than its headers", e);
        return -1;
    }
    pay = h.end - hlen;
    seq = be32(f + h.l4 + 4);
    if (!v6) {
        id = be16(f + h.l3 + 4);
    }
    for (done = 0, n = 0; done < pay || n == 0; done += mss, n++) {
        uint32_t chunk = pay - done < mss ? pay - done : mss;
        struct hdrs s = h;
        uint8_t flags = f[h.l4 + 13];

        memcpy(seg, f, hlen);
        memcpy(seg + hlen, f + hlen + done, chunk);
        s.end = hlen + chunk;
        if (v6) {
            put_be16(seg + h.l3 + 4, (uint16_t)(s.end - h.l4));
        } else {
            put_be16(seg + h.l3 + 2, (uint16_t)(s.end - h.l3));
            put_be16(seg + h.l3 + 4, (uint16_t)(id + n));
            ipv4_csum(seg, &s);
        }
        put_be32(seg + h.l4 + 4, seq + done);
        if (done + chunk < pay) {
            flags &= (uint8_t)~0x09;    /* FIN, PSH */
        }
        if (n > 0) {
            flags &= (uint8_t)~0x80;    /* CWR */
        }
        seg[h.l4 + 13] = flags;
        l4_csum(seg, &s, IPPROTO_TCP);
        wire(m, seg, s.end, opts2 & (TXD_VLAN | 0xffff));
        if (pay == 0) {
            break;
        }
    }
    return 0;
}

int
ring_tx_busy(const struct rtl *m)
{
    return m->tx_kick || m->tx_busy;
}

void
ring_txpoll(struct rtl *m)
{
    if (m->tx_busy) {
        /* --txpoll-drop-busy: the doorbell is lost (M:5261-5265). */
        m->txpoll_drops++;
        rtl_log(m, "TxPoll dropped (%lu): the TX engine is busy for %llu us more "
                "(--txpoll-drop-busy)", m->txpoll_drops,
                (unsigned long long)(m->tx_busy_ns > m->now_ns ?
                                     (m->tx_busy_ns - m->now_ns) / 1000 : 0));
        return;
    }
    m->tx_kick = 1;
    if (m->p.tx_sync) {
        rtl_run(m);
    }
}

/* Processes the TX ring from tx_idx up to the first descriptor the driver
 * owns (OWN clear): each frame is FirstFrag .. LastFrag, every descriptor of
 * it owned by the chip. All its data is read before any write-back; then
 * OWN is cleared in each of its descriptors, first to last (M:5227-5272,
 * F:2417-2470 walk from the oldest and stop at OWN). TxOK once at the end
 * if any frame went out. */
static void
tx_run(struct rtl *m)
{
    uint64_t base = (uint64_t)win32(m, R_TXDESC_HI) << 32 | win32(m, R_TXDESC_LO);
    unsigned walked = 0, sent = 0;

    while (walked < RING_MAX) {
        unsigned idx = m->tx_idx, e = idx, nd = 0, i;
        unsigned ent[64];
        uint32_t o1[64], first1 = 0, first2 = 0, len = 0;
        uint8_t d[16];

        if (dma_read(m, base + 16u * idx, d, 16) != 0) {
            rtl_refuse(m, "TX desc %u at 0x%llx: DMA read failed (not mapped)", idx,
                       (unsigned long long)(base + 16u * idx));
            break;
        }
        if (!(le32(d) & DESC_OWN)) {
            break;      /* the driver's: the ring is done */
        }
        for (;;) {
            uint32_t opts1 = le32(d), opts2 = le32(d + 4), n = opts1 & 0xffff;
            uint64_t addr = le64(d + 8);

            if (nd == 0) {
                if (!(opts1 & DESC_FS)) {
                    rtl_refuse(m, "TX desc %u opts1 0x%08x: owned by the chip without FirstFrag "
                               "(bit 29) at a frame start", e, opts1);
                    return;
                }
                first1 = opts1;
                first2 = opts2;
            } else if (opts1 & DESC_FS) {
                rtl_refuse(m, "TX desc %u opts1 0x%08x: FirstFrag (bit 29) inside a frame", e,
                           opts1);
                return;
            }
            if (opts1 & TXD_LSO_V1) {
                /* D2: only the Linux v2 form is modelled. */
                rtl_refuse(m, "TX desc %u opts1 0x%08x: bit 27 (large send v1: FreeBSD LGSEND, "
                           "Linux TD_LSO) is not the v2 form this chip uses (bits 26/25)", e,
                           opts1);
                if (m->p.strict) {
                    return;
                }
            }
            if (opts1 & 0x00030000u) {
                rtl_refuse(m, "TX desc %u opts1 0x%08x: bits 17:16 (v0 checksum TD0_UDP_CS/"
                           "TD0_TCP_CS) on a v2 chip", e, opts1);
                if (m->p.strict) {
                    return;
                }
            }
            if (nd == 64 || len + n > RTL_MAX_FRAME) {
                rtl_refuse(m, "TX desc %u: frame of more than 64 descriptors or %u bytes", e,
                           RTL_MAX_FRAME);
                return;
            }
            if (n != 0 && dma_read(m, addr, m->txbuf + len, n) != 0) {
                rtl_refuse(m, "TX desc %u: DMA read of the buffer at 0x%llx+%u failed (not mapped)",
                           e, (unsigned long long)addr, n);
                return;
            }
            len += n;
            ent[nd] = e;
            o1[nd] = opts1;
            nd++;
            e = (opts1 & DESC_EOR) ? 0 : e + 1;
            if (opts1 & DESC_LS) {
                break;
            }
            if (dma_read(m, base + 16u * e, d, 16) != 0) {
                rtl_refuse(m, "TX desc %u at 0x%llx: DMA read failed (not mapped)", e,
                           (unsigned long long)(base + 16u * e));
                return;
            }
            if (!(le32(d) & DESC_OWN)) {
                rtl_refuse(m, "TX desc %u: the frame from desc %u continues into a descriptor "
                           "the driver owns (OWN clear, no LastFrag before it)", e, idx);
                return;
            }
        }
        if (m->p.zc_check) {
            uint8_t z[16];

            if (dma_read(m, base + 16u * idx, z, 16) == 0) {
                zc_tx_check(m, idx, le64(z + 8));
            }
        }
        /* Write-back: OWN cleared and the length (bits 15:0) zero, the
         * other bits as the driver wrote them. The board's RTL8168h wrote
         * back 0x30000000 for a descriptor armed as 0xb000002a (FS | LS,
         * 42 bytes): OWN and the length cleared, no status bit (board run
         * of the R-b unit, "err 30000000"). Linux reads only OWN
         * (M:5227-5240); FreeBSD reads the status bits 21-25 in the LastFrag
         * descriptor (FH:686-692), which stay 0 here: no error. */
        for (i = 0; i < nd; i++) {
            uint8_t w[4];

            put_le32(w, o1[i] & ~(DESC_OWN | 0xffffu));
            if (dma_write(m, base + 16u * ent[i], w, 4) != 0) {
                rtl_refuse(m, "TX desc %u: DMA write-back failed (not mapped)", ent[i]);
                return;
            }
        }
        m->tx_idx = e;
        walked += nd;
        if (len < 12) {
            rtl_refuse(m, "TX desc %u: frame of %u bytes, shorter than two addresses", idx, len);
            continue;
        }
        if (first1 & (TXD_GTSENV4 | TXD_GTSENV6)) {
            if (tx_tso(m, m->txbuf, len, first1, first2, idx) == 0) {
                sent++;
            }
            continue;
        }
        if (first1 & 0x01fc0000u) {
            rtl_refuse(m, "TX desc %u opts1 0x%08x: a TCP offset (bits 24:18) without GTSENV4/6",
                       idx, first1);
        }
        if (first2 & (TXD_IPV4_CS | TXD_IPV6_CS | TXD_TCP_CS | TXD_UDP_CS)) {
            if (tx_csum(m, m->txbuf, len, first2, idx) != 0 && m->p.strict) {
                continue;
            }
        } else if (first2 & ~(TXD_VLAN | 0xffffu)) {
            rtl_refuse(m, "TX desc %u opts2 0x%08x: an L4 offset or MSS (bits 28:18) without a "
                       "checksum or TSO bit", idx, first2);
        }
        /* I: frames above the MTU the drivers program are not refused;
         * MaxTxPacketSize is stored only (README). */
        wire(m, m->txbuf, len, first2);
        sent++;
    }
    if (walked >= RING_MAX) {
        rtl_refuse(m, "TX ring: %u descriptors without returning to the driver's (no RingEnd?)",
                   RING_MAX);
    }
    if (sent > 0 && m->p.tx_noirq) {
        m->tx_noirqs++;
        rtl_log(m, "tx-noirq: %u frame(s) sent and written back, TxOK suppressed (%lu)", sent,
                m->tx_noirqs);
    } else if (sent > 0) {
        if (m->p.txpoll_drop_us != 0) {
            m->tx_busy = 1;
            m->tx_busy_ns = m->now_ns + 1000ull * m->p.txpoll_drop_us;
        } else {
            rtl_raise(m, INT_TXOK);
        }
    }
}

/* ---- counters (M:2155-2212, M:754-767) ---- */

static void
counters_run(struct rtl *m)
{
    uint32_t lo = win32(m, R_CNTR_LO);
    uint64_t addr = (uint64_t)win32(m, R_CNTR_HI) << 32 | (lo & ~0x3fu);

    if (m->cntr_cmd & CNTR_RESET) {
        memset(&m->cnt, 0, sizeof(m->cnt));
    }
    if (m->cntr_cmd & CNTR_DUMP) {
        uint8_t b[RTL_COUNTERS];

        memset(b, 0, sizeof(b));
        put_le64(b + 0, m->cnt.tx_packets);
        put_le64(b + 8, m->cnt.rx_packets);
        put_le64(b + 16, m->cnt.tx_errors);
        put_le32(b + 24, m->cnt.rx_errors);
        put_le16(b + 28, m->cnt.rx_missed);
        put_le64(b + 40, m->cnt.rx_unicast);
        put_le64(b + 48, m->cnt.rx_broadcast);
        put_le32(b + 56, m->cnt.rx_multicast);
        if (dma_write(m, addr, b, sizeof(b)) != 0) {
            rtl_refuse(m, "CounterAddr 0x%llx: DMA write of the counter block failed (not mapped)",
                       (unsigned long long)addr);
        }
    }
    /* The command bits clear when done (the drivers wait for that,
     * M:2150-2164). I: a reset with a dump writes the zeroed block. */
    lo &= ~(uint32_t)(CNTR_RESET | CNTR_DUMP);
    m->win[R_CNTR_LO] = (uint8_t)lo;
    m->cntr_cmd = 0;
}

/* The due --rx-rewrites: entry i is due at its time, or (rx_rw_arm) once its
 * descriptor's opts1 has OWN set again. Each is logged with the old byte, the
 * time since the write-back and opts1 as it reads now (OWN set: the driver had
 * armed it again, so its copy was complete before this write). */
void
rx_rewrite_run(struct rtl *m)
{
    unsigned i = 0;

    while (i < m->rw_n) {
        uint8_t old = 0, d[4] = { 0 };
        uint32_t o1;

        if (dma_read(m, m->rw[i].desc, d, 4) != 0) {
            rtl_log(m, "rx-rewrite: DMA read of the descriptor failed");
            m->rw[i] = m->rw[--m->rw_n];
            continue;
        }
        o1 = le32(d);
        if (m->p.rx_rw_arm ? !(o1 & DESC_OWN) : m->now_ns < m->rw[i].due_ns) {
            i++;
            continue;
        }
        if (dma_read(m, m->rw[i].addr, &old, 1) != 0 ||
            dma_write(m, m->rw[i].addr, &m->p.rx_rw_val, 1) != 0) {
            rtl_log(m, "rx-rewrite: DMA failed at 0x%llx", (unsigned long long)m->rw[i].addr);
        } else {
            m->rw_count++;
            rtl_log(m, "rx-rewrite %u: byte %u 0x%02x -> 0x%02x, %llu us after OWN clear; "
                    "opts1 now 0x%08x", m->rw_count, m->p.rx_rw_off, old, m->p.rx_rw_val,
                    (unsigned long long)((m->now_ns - m->rw[i].t0_ns) / 1000), o1);
        }
        m->rw[i] = m->rw[--m->rw_n];
    }
}

/* --tx-race / --tx-hold: decides whether a pending TxPoll's pass runs now.
 * 0: it stays pending (descriptors keep OWN set), held or still waiting. */
static int
tx_gate(struct rtl *m)
{
    if (m->tx_race_held || m->tx_hold_held) {
        return 0;
    }
    m->tx_passes++;
    if (m->p.tx_race_every != 0 && m->tx_passes % m->p.tx_race_every == 0) {
        m->tx_race_held = 1;
        m->tx_held_due_ns = m->now_ns + 1000ull * (m->p.tx_race_us ? m->p.tx_race_us : 1000000u);
        rtl_log(m, "tx-race: TX pass %lu held for the next IntrStatus write", m->tx_passes);
        return 0;
    }
    if (m->p.tx_hold_on) {
        m->tx_hold_held = 1;
        m->tx_holds++;
        m->tx_held_due_ns = m->p.tx_hold_never ? 0 : m->now_ns + 1000ull * m->p.tx_hold_us;
        if (m->p.tx_hold_never) {
            rtl_log(m, "tx-hold: TX pass %lu held for ever (descriptors keep OWN)", m->tx_passes);
        } else {
            rtl_log(m, "tx-hold: TX pass %lu held for %u us", m->tx_passes, m->p.tx_hold_us);
        }
        return 0;
    }
    return 1;
}

void
rtl_run(struct rtl *m)
{
    if (m->rw_n != 0) {
        rx_rewrite_run(m);
    }
    if (m->tx_busy && m->now_ns >= m->tx_busy_ns) {
        /* --txpoll-drop-busy: the pass ends, the engine idles, TxOK. */
        m->tx_busy = 0;
        rtl_raise(m, INT_TXOK);
    }
    rtl_co_run(m);
    if (m->race_n != 0 && m->now_ns >= m->race_due_ns) {
        rx_race_release(m, 0);
    }
    if (m->cntr_cmd) {
        counters_run(m);
    }
    if (m->tx_hold_held && m->tx_held_due_ns != 0 && m->now_ns >= m->tx_held_due_ns) {
        m->tx_hold_held = 0;
        m->tx_held_due_ns = 0;
        rtl_log(m, "tx-hold: held TX pass runs now");
        m->tx_kick = 0;
        if (m->win[R_CHIPCMD] & CMD_TE) {
            tx_run(m);
        }
    }
    if (m->tx_race_held && m->now_ns >= m->tx_held_due_ns) {
        tx_race_release(m, 0);
    }
    if (m->tx_kick && !tx_gate(m)) {
        return;
    }
    if (m->tx_kick) {
        m->tx_kick = 0;
        if (m->win[R_CHIPCMD] & CMD_TE) {
            tx_run(m);
        }
    }
}

void
tx_race_release(struct rtl *m, int in_write)
{
    uint16_t st;

    m->tx_race_held = 0;
    m->tx_held_due_ns = 0;
    m->tx_kick = 0;
    if (m->win[R_CHIPCMD] & CMD_TE) {
        tx_run(m);
    }
    st = (uint16_t)(m->win[R_INTRSTATUS] | m->win[R_INTRSTATUS + 1] << 8);
    if (in_write) {
        m->tx_race_hit++;
        rtl_log(m, "tx-race: held TX pass run inside the IntrStatus write (status %04x after "
                "the pass, %s the acknowledge)", st, in_write == 2 ? "before" : "after");
    } else {
        m->tx_race_late++;
        rtl_log(m, "tx-race: no IntrStatus write within %u us: held TX pass run late (status %04x)",
                m->p.tx_race_us ? m->p.tx_race_us : 1000000u, st);
    }
}

/* ---- RX ---- */

/* The receive filter (RxConfig accept bits, MAR; M:3131-3169, F:675-731).
 * Multicast hash: bit b = top 6 bits of ether_crc; Linux swaps and
 * byte-reverses the two words for this chip (M:3157-3161) and FreeBSD
 * writes the same image (F:711-718), so the bit lives in MAR byte
 * 7 - (b >> 3), bit b & 7 (design 1.12). */
static int
rx_accept(const struct rtl *m, const uint8_t *f, int *kind)
{
    uint32_t rc = win32(m, R_RXCONFIG);
    static const uint8_t bc[6] = { 0xff, 0xff, 0xff, 0xff, 0xff, 0xff };

    if (memcmp(f, bc, 6) == 0) {
        *kind = 1;
        return (rc & RX_ACCEPT_BROADCAST) != 0;
    }
    if (f[0] & 1) {
        unsigned b = ether_crc_be(f, 6) >> 26;

        *kind = 2;
        return (rc & RX_ACCEPT_MULTICAST) && (m->win[R_MAR0 + 7 - (b >> 3)] >> (b & 7) & 1);
    }
    *kind = 0;
    return (rc & RX_ACCEPT_ALLPHYS) ||
           ((rc & RX_ACCEPT_MYPHYS) && memcmp(f, m->win + R_MAC0, 6) == 0);
}

/* --rx-slot-check: the descriptors a frame is about to take (nd of them:
 * slot ent[i] & 0xffff, buffer addr[i], bufsz[i] bytes) against the slot table
 * and the ring as it reads now. M1: a slot armed with the address of its last
 * frame. M6: a buffer overlapping one armed (OWN set) at another slot. Each
 * finding is a refusal; returns 0 when strict refused (the frame is dropped). */
static int
slot_check(struct rtl *m, uint64_t base, unsigned nd, const unsigned *ent,
           const uint64_t *addr, const uint32_t *bufsz)
{
    unsigned i, j;
    int ok = 1;

    for (i = 0; i < nd; i++) {
        unsigned e = ent[i] & 0xffff;

        m->slot_frames++;
        rtl_log(m, "rx-slot %u <- 0x%llx (%u bytes)", e, (unsigned long long)addr[i], bufsz[i]);
        if (e < 1024 && m->slot_addr[e] == addr[i]) {
            m->slot_m1++;
            rtl_refuse(m, "rx-slot %u: armed again with the address of its last frame 0x%llx "
                       "(address words not rewritten, M1)", e, (unsigned long long)addr[i]);
            ok = 0;
        }
        for (j = 0; j < RING_MAX; j++) {
            uint8_t d[16];
            uint32_t o1;
            uint64_t a;

            if (dma_read(m, base + 16u * j, d, 16) != 0) {
                break;
            }
            o1 = le32(d);
            a = le64(d + 8);
            if (j != e && (o1 & DESC_OWN) && a < addr[i] + bufsz[i] &&
                addr[i] < a + (o1 & RXD_LEN_MASK)) {
                m->slot_m6++;
                rtl_refuse(m, "rx-slot %u: buffer 0x%llx overlaps 0x%llx armed at slot %u (M6)",
                           e, (unsigned long long)addr[i], (unsigned long long)a, j);
                ok = 0;
            }
            if (o1 & DESC_EOR) {
                break;
            }
        }
    }
    for (i = 0; i < nd; i++) {
        if ((ent[i] & 0xffff) < 1024) {
            m->slot_addr[ent[i] & 0xffff] = addr[i];
        }
    }
    return ok || !m->p.strict;
}

int
rtl_rx_input(struct rtl *m, const uint8_t *in, uint32_t inlen)
{
    uint8_t *c;

    m->race_seen++;
    if (m->p.race_every == 0 || (m->race_n == 0 && m->race_seen % m->p.race_every != 0)) {
        return rtl_rx_frame(m, in, inlen);
    }
    if (m->race_n == 8 || (c = malloc(inlen ? inlen : 1)) == NULL) {
        rtl_log(m, "rx-race: frame %lu not held (queue full)", m->race_seen);
        return rtl_rx_frame(m, in, inlen);
    }
    memcpy(c, in, inlen);
    if (m->race_n == 0) {
        m->race_due_ns = m->now_ns + 1000ull * (m->p.race_us ? m->p.race_us : 1000000u);
    }
    m->race_q[m->race_n].f = c;
    m->race_q[m->race_n].len = inlen;
    m->race_n++;
    rtl_log(m, "rx-race: frame %lu (%u bytes) held for the next IntrStatus write", m->race_seen,
            inlen);
    return 2;
}

void
rx_race_release(struct rtl *m, int in_write)
{
    unsigned i, n = m->race_n, taken = 0;
    uint16_t st = (uint16_t)(m->win[R_INTRSTATUS] | m->win[R_INTRSTATUS + 1] << 8);

    m->race_n = 0;
    for (i = 0; i < n; i++) {
        taken += rtl_rx_frame(m, m->race_q[i].f, m->race_q[i].len) == 1;
        free(m->race_q[i].f);
    }
    m->race_taken += taken;
    if (in_write) {
        m->race_hit++;
        rtl_log(m, "rx-race: %u frame(s) written inside the IntrStatus write (status %04x %s "
                "the acknowledge), %u taken", n, st, in_write == 2 ? "before" : "after", taken);
    } else {
        m->race_late++;
        rtl_log(m, "rx-race: no IntrStatus write within %u us: %u frame(s) delivered late, "
                "%u taken", m->p.race_us ? m->p.race_us : 1000000u, n, taken);
    }
}

void
rtl_rdu_relatch(struct rtl *m, const char *why)
{
    uint64_t base = (uint64_t)win32(m, R_RXDESC_HI) << 32 | win32(m, R_RXDESC_LO);
    uint8_t d[4];

    if (!m->p.rdu_relatch || !(m->win[R_CHIPCMD] & CMD_RE) || base == 0 ||
        (win16(m, R_INTRSTATUS) & INT_RXOVERFLOW)) {
        return;
    }
    /* I: an unreadable descriptor (ring not mapped yet) latches nothing; the
     * chip's fetch would fault instead, which the IOMMU reports. */
    if (dma_read(m, base + 16u * m->rx_idx, d, 4) != 0 || (le32(d) & DESC_OWN)) {
        return;
    }
    m->rdu_relatched++;
    if (win16(m, R_INTRMASK) & INT_RXOVERFLOW) {
        m->rdu_unmasked++;
    }
    if (m->rdu_relatched <= 3) {
        rtl_log(m, "rdu-relatch: desc %u is the driver's with RE on: RxOverflow latched again "
                "(%s, IntrMask %04x)%s", m->rx_idx, why, win16(m, R_INTRMASK),
                m->rdu_relatched == 3 ? "; further ones counted only" : "");
    }
    rtl_raise(m, INT_RXOVERFLOW);
}

int
rtl_rx_frame(struct rtl *m, const uint8_t *in, uint32_t inlen)
{
    uint64_t base = (uint64_t)win32(m, R_RXDESC_HI) << 32 | win32(m, R_RXDESC_LO);
    uint8_t f[RTL_MAX_FRAME + 4];
    uint32_t len = inlen, opts1s = 0, opts2 = 0, fcs, done, max;
    unsigned e, nd, i, ent[64];
    uint32_t bufsz[64];
    uint64_t addr[64];
    uint16_t cp = win16(m, R_CPLUSCMD);
    int kind;

    if (!(m->win[R_CHIPCMD] & CMD_RE) || inlen < 12 || inlen > RTL_MAX_FRAME) {
        return 0;
    }
    if (!rx_accept(m, in, &kind)) {
        return 0;
    }
    memcpy(f, in, inlen);
    if (len < ETH_ZLEN) {
        /* I: frames from QEMU may be shorter than 60 bytes; on a wire the
         * sender pads them, so the model pads before the FCS. */
        memset(f + len, 0, ETH_ZLEN - len);
        len = ETH_ZLEN;
    }
    /* VLAN strip (CPlusCmd bit 6, M:601): the tag goes to opts2 bit 16 with
     * the TCI byte-swapped in 15:0 (M:2093-2110, FH:726-728). */
    if ((cp & CPCMD_RXVLAN) && be16(f + 12) == ETH_P_8021Q) {
        uint16_t tci = be16(f + 14);

        opts2 = RXD_VLAN_TAG | (uint32_t)(tci >> 8) | (uint32_t)(tci & 0xff) << 8;
        memmove(f + 12, f + 16, len - 16);
        len -= VLAN_HLEN;
        if (len < ETH_ZLEN) {
            memset(f + len, 0, ETH_ZLEN - len);
            len = ETH_ZLEN;
        }
    }
    /* Checksum status (CPlusCmd bit 5, M:602): Linux's layout (D1): PID1
     * bit 18 UDP, PID0 bit 17 TCP, both for other IP, fail bits 16/15/14
     * (M:690-707), and opts2 bit 30 IPv4 / 31 IPv6 that FreeBSD's DESCV2 path
     * reads (F:2370-2378, FH:730-731). FreeBSD shifts opts1 right by one
     * before testing (F:2263-2264), which lands on the same bits. I: an
     * IPv4 fragment is reported as IP only, no L4 check. */
    if (cp & CPCMD_RXCSUM) {
        struct hdrs h;

        if (parse(f, len, &h) == 0) {
            opts2 |= h.v6 ? RXD_IPV6 : RXD_IPV4;
            if (!h.v6 && fold(sum16(0, f + h.l3, h.l4 - h.l3)) != 0) {
                opts1s |= RXD_IPFAIL;
            }
            if (!h.frag && h.proto == IPPROTO_TCP && h.end >= h.l4 + 20) {
                opts1s |= RXD_PID0 | (l4_ok(f, &h, IPPROTO_TCP) ? 0 : RXD_TCPFAIL);
            } else if (!h.frag && h.proto == IPPROTO_UDP && h.end >= h.l4 + 8) {
                opts1s |= RXD_PID1 | (l4_ok(f, &h, IPPROTO_UDP) ? 0 : RXD_UDPFAIL);
            } else {
                opts1s |= RXD_PID1 | RXD_PID0;
            }
        }
    }
    /* The FCS: both drivers subtract 4 bytes (M:5422-5423, F:2334-2337). */
    fcs = crc32_le(f, len);
    put_le32(f + len, fcs);
    len += 4;
    if (len > RXD_LEN_MASK) {
        /* I: the length field is 14 bits (M:5417, FH:722); a longer frame is
         * dropped and counted as an error. */
        m->cnt.rx_errors++;
        rtl_log(m, "RX frame of %u bytes does not fit the 14-bit length: dropped", len);
        return 0;
    }
    max = win16(m, R_RXMAXSIZE);
    if (max != 0 && len > max) {
        /* I: a frame above RxMaxSize is dropped and counted as an error
         * (neither driver relies on it: Linux programs 16384, M:3024). */
        m->cnt.rx_errors++;
        rtl_log(m, "RX frame of %u bytes above RxMaxSize %u: dropped", len, max);
        return 0;
    }
    /* Descriptors: enough owned ones for the whole frame are found before
     * anything is written. I: when there are not enough, the frame is
     * dropped, MissedPkt and rx_missed count it and RxOverflow is raised;
     * neither source says what the silicon raises (Linux treats
     * RxOverflow like RxFIFOOver, M:5491-5503; FreeBSD restarts on it). */
    for (nd = 0, done = 0, e = m->rx_idx; done < len; nd++) {
        uint8_t d[16];
        uint32_t o1;

        if (nd == 64) {
            rtl_refuse(m, "RX frame of %u bytes needs more than 64 descriptors", len);
            return 0;
        }
        if (dma_read(m, base + 16u * e, d, 16) != 0) {
            rtl_refuse(m, "RX desc %u at 0x%llx: DMA read failed (not mapped)", e,
                       (unsigned long long)(base + 16u * e));
            return 0;
        }
        o1 = le32(d);
        if (!(o1 & DESC_OWN)) {
            uint32_t mp = win32(m, R_MISSEDPKT) + 1;

            m->win[R_MISSEDPKT] = (uint8_t)mp;
            m->win[R_MISSEDPKT + 1] = (uint8_t)(mp >> 8);
            m->win[R_MISSEDPKT + 2] = (uint8_t)(mp >> 16);
            m->win[R_MISSEDPKT + 3] = (uint8_t)(mp >> 24);
            m->cnt.rx_missed++;
            rtl_log(m, "RX frame of %u bytes: desc %u is the driver's (OWN clear): dropped, "
                    "RxOverflow", len, e);
            rtl_raise(m, INT_RXOVERFLOW);
            return 0;
        }
        bufsz[nd] = o1 & RXD_LEN_MASK;
        addr[nd] = le64(d + 8);
        if (bufsz[nd] == 0) {
            rtl_refuse(m, "RX desc %u opts1 0x%08x: buffer size (bits 13:0) 0", e, o1);
            return 0;
        }
        ent[nd] = e;
        done += bufsz[nd];
        e = (o1 & DESC_EOR) ? 0 : e + 1;
        if (o1 & DESC_EOR) {
            ent[nd] |= 0x80000000u;     /* remember RingEnd for the write-back */
        }
    }
    if (m->p.rx_slot_check && !slot_check(m, base, nd, ent, addr, bufsz)) {
        return 0;
    }
    /* Data, then opts2, then opts1 with OWN clear, descriptor by
     * descriptor. Length (bits 13:0): the bytes in a non-last descriptor;
     * the whole frame with FCS in the last (FreeBSD sizes the last piece
     * from the total, F:2307-2315; Linux takes whole frames only and drops
     * split ones, M:5428-5434). RingEnd is kept (Linux re-reads it, M:4563). */
    for (i = 0, done = 0; i < nd; i++) {
        uint32_t chunk = len - done < bufsz[i] ? len - done : bufsz[i];
        unsigned idx = ent[i] & 0xffff;
        uint32_t o1 = (ent[i] & 0x80000000u) ? DESC_EOR : 0;
        uint8_t w[8];

        if (dma_write(m, addr[i], f + done, chunk) != 0) {
            rtl_refuse(m, "RX desc %u: DMA write of the buffer at 0x%llx+%u failed (not mapped)",
                       idx, (unsigned long long)addr[i], chunk);
            return 0;
        }
        done += chunk;
        if (i == 0) {
            o1 |= DESC_FS;
        }
        if (i == nd - 1) {
            o1 |= DESC_LS | opts1s | len;
        } else {
            o1 |= chunk;
        }
        put_le32(w, o1);
        put_le32(w + 4, opts2);
        if (dma_write(m, base + 16u * idx + 4, w + 4, 4) != 0 ||
            dma_write(m, base + 16u * idx, w, 4) != 0) {
            rtl_refuse(m, "RX desc %u: DMA write-back failed (not mapped)", idx);
            return 0;
        }
    }
    m->rx_idx = e;
    if (m->p.zc_check) {
        for (i = 0; i < nd; i++) {
            if ((ent[i] & 0xffff) < 1024) {
                m->zc_addr[ent[i] & 0xffff] = zc_key(m, addr[i]);
                m->zc_size[ent[i] & 0xffff] = bufsz[i];
            }
        }
    }
    if (m->p.rx_rw_on && m->p.rx_rw_off < len && m->p.rx_rw_off < bufsz[0]) {
        if (m->rw_n == 8) {
            rtl_log(m, "rx-rewrite: 8 pending, this frame's is not done");
        } else {
            m->rw[m->rw_n].addr = addr[0] + m->p.rx_rw_off;
            m->rw[m->rw_n].desc = base + 16u * (ent[0] & 0xffff);
            m->rw[m->rw_n].t0_ns = m->now_ns;
            m->rw[m->rw_n].due_ns = m->now_ns + 1000ull * m->p.rx_rw_us;
            m->rw_n++;
            if (!m->p.rx_rw_arm && m->p.rx_rw_us == 0) {
                rx_rewrite_run(m);
            }
        }
    }
    m->cnt.rx_packets++;
    if (kind == 1) {
        m->cnt.rx_broadcast++;
    } else if (kind == 2) {
        m->cnt.rx_multicast++;
    } else {
        m->cnt.rx_unicast++;
    }
    rtl_raise(m, INT_RXOK);
    return 1;
}
