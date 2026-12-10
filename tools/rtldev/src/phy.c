/*
 * rtldev: the internal PHY (design 1.6, 2.3, 2.4). One OCP-addressed word
 * store reached two ways: GPHY_OCP (Linux, M:1237-1261) and PHYAR with a
 * page latch (FreeBSD, F:451-519). MII register r of page 0 is OCP
 * 0xa400 + 2r; register r >= 16 of page p is OCP (p << 4) + 2(r - 16)
 * (M:1434-1459).
 *
 * "RP:n" = Linux 7.4-rc4 drivers/net/phy/realtek/realtek_main.c line n;
 * "PC:n" = r8169_phy_config.c; "FW" = linux-firmware rtl_nic/rtl8168h-2.fw.
 */
#include <string.h>

#include "rtl.h"

#define OCP_STD     0xa400
#define O(r)        (OCP_STD + 2 * (r))
#define BMCR        O(0)
#define BMSR        O(1)
#define PHYID1      O(2)
#define PHYID2      O(3)
#define ANAR        O(4)
#define ANLPAR      O(5)
#define ANER        O(6)
#define CTRL1000    O(9)
#define STAT1000    O(10)
#define ESTATUS     O(15)
#define PHYSR       O(0x1a)         /* MII_RESV2 (RP:235-240) */
#define PARAM_ADDR  0xa436          /* page 0xa43 reg 0x13 (PC:45-52) */
#define PARAM_DATA  0xa438          /* page 0xa43 reg 0x14 */
#define PATCH_REQ   0xb820          /* page 0xb82 reg 0x10 bit 4 (FW ops 152-155) */
#define PATCH_RDY   0xb800          /* page 0xb80 reg 0x10 bit 6 (FW ops 156-163) */

#define BMCR_RESET      0x8000
#define BMCR_SPEED100   0x2000
#define BMCR_ANENABLE   0x1000
#define BMCR_PDOWN      0x0800
#define BMCR_ANRESTART  0x0200
#define BMCR_FULLDPLX   0x0100
#define BMCR_SPEED1000  0x0040

/* BMSR abilities: 100FD/HD, 10FD/HD, extended status, preamble
 * suppression, AN ability, extended capability (I: chosen, design 2.3). */
#define BMSR_BASE       0x7949
#define BMSR_LSTATUS    0x0004
#define BMSR_ANEGDONE   0x0020

/* I: the link partner advertises 10/100/1000 full and half and symmetric
 * pause (design 2.4), reproducing the board's "1Gbps/Full - flow control
 * rx/tx" (BF dmesg). */
#define LPA_ALL         (0x4000 | 0x0400 | 0x01e1)
#define LPA_1000ALL     0x0c00

static uint16_t *
w(struct rtl *m, uint32_t a)
{
    return &m->phy.ocp[(a >> 1) & (PHY_OCP_WORDS - 1)];
}

/* OCP words either driver touches (design 1.6). */
static int
phy_addr_ok(uint32_t a)
{
    static const uint16_t one[] = {
        0xa442,                         /* page 0xa44 reg 0x11 (PC:723-731) */
        0xa5c4, 0xa5d0, 0xa5d2,         /* EEE via VEND2 (RP:252-254, RP:1769-1800) */
        0xa616,                         /* 2.5G ability (RP:2829-2862) */
        0xb800, 0xb820, 0xb82e,         /* patch handshake (FW ops 151-209) */
        0xbcdc, 0xbcde, 0xbcfc,         /* PC:818-826 */
        0xc426,                         /* page 0xc42 reg 0x13 (M:3910-3916) */
    };
    size_t i;

    if (a >= 0xa400 && a <= 0xa43e) {
        return 1;                       /* MII block, pages 0xa42/0xa43 */
    }
    for (i = 0; i < sizeof(one) / sizeof(one[0]); i++) {
        if (one[i] == a) {
            return 1;
        }
    }
    return 0;
}

/* Negotiated (or forced) result: speed 10/100/1000, full duplex, pause. */
struct result {
    unsigned speed;
    int full, pause;
};

static struct result
resolve(struct rtl *m)
{
    struct result r = { 10, 0, 0 };
    uint16_t bmcr = *w(m, BMCR), anar = *w(m, ANAR), c1000 = *w(m, CTRL1000);

    if (!(bmcr & BMCR_ANENABLE)) {
        r.speed = (bmcr & BMCR_SPEED1000) ? 1000 : (bmcr & BMCR_SPEED100) ? 100 : 10;
        r.full = (bmcr & BMCR_FULLDPLX) != 0;
        return r;
    }
    if (c1000 & 0x0200) {
        r.speed = 1000, r.full = 1;
    } else if (c1000 & 0x0100) {
        r.speed = 1000;
    } else if (anar & 0x0100) {
        r.speed = 100, r.full = 1;
    } else if (anar & 0x0080) {
        r.speed = 100;
    } else if (anar & 0x0040) {
        r.full = 1;
    }
    r.pause = r.full && (anar & 0x0400) != 0;
    return r;
}

static void
set_link(struct rtl *m, int up)
{
    if (m->phy.link == up) {
        return;
    }
    m->phy.link = up;
    if (up) {
        struct result r = resolve(m);
        int an = (*w(m, BMCR) & BMCR_ANENABLE) != 0;

        *w(m, ANLPAR) = an ? LPA_ALL : 0;
        *w(m, ANER) = an ? 0x0001 : 0;
        /* Local/remote receiver OK, master (I:), partner 1000 FD/HD. */
        *w(m, STAT1000) = an ? (0x7000 | LPA_1000ALL) : 0;
        *w(m, PHYSR) = (uint16_t)(0x0004 | (r.full ? 0x0008 : 0) | 0x0800 |
                                  (r.speed == 1000 ? 0x0020 : r.speed == 100 ? 0x0010 : 0));
        rtl_log(m, "link up: %u Mb/s %s%s", r.speed, r.full ? "full" : "half",
                r.pause ? ", flow control rx/tx" : "");
    } else {
        *w(m, ANLPAR) = 0;
        *w(m, ANER) = 0;
        *w(m, STAT1000) = 0;
        *w(m, PHYSR) = 0;
        rtl_log(m, "link down");
    }
    rtl_raise(m, INT_LINKCHG);
}

static int
can_link(struct rtl *m)
{
    return m->p.partner && !(*w(m, BMCR) & BMCR_PDOWN);
}

/* Link drops and negotiation (or forced-mode link-up) restarts. */
static void
restart(struct rtl *m)
{
    set_link(m, 0);
    m->phy.an_pending = can_link(m);
    m->phy.an_done_ns = m->now_ns + (uint64_t)m->p.an_delay_ms * 1000000u;
}

void
phy_link_update(struct rtl *m)
{
    if (!can_link(m)) {
        m->phy.an_pending = 0;
        set_link(m, 0);
    } else if (!m->phy.link && !m->phy.an_pending) {
        restart(m);
    }
}

void
phy_tick(struct rtl *m)
{
    if (m->phy.an_pending && m->now_ns >= m->phy.an_done_ns) {
        m->phy.an_pending = 0;
        if (can_link(m)) {
            set_link(m, 1);
        }
    }
}

static void
defaults(struct rtl *m)
{
    *w(m, BMCR) = BMCR_ANENABLE | BMCR_FULLDPLX | BMCR_SPEED1000;  /* 0x1140 */
    *w(m, PHYID1) = 0x001c;             /* RTL_GENERIC_PHYID 0x001cc800 (RP:262) */
    *w(m, PHYID2) = 0xc800;
    *w(m, ANAR) = 0x01e1;               /* I: 10/100 FD/HD, selector 1 */
    *w(m, CTRL1000) = 0x0300;           /* I: 1000 FD/HD */
    *w(m, ESTATUS) = 0x3000;            /* 1000T FD/HD */
    *w(m, 0xa616) = 0;                  /* no 2.5G (RP:2829-2862) */
}

void
phy_reset(struct rtl *m)
{
    memset(&m->phy, 0, sizeof(m->phy));
    defaults(m);
    m->phy.an_pending = can_link(m);
    m->phy.an_done_ns = m->now_ns + (uint64_t)m->p.an_delay_ms * 1000000u;
}

uint8_t
phy_status_byte(const struct rtl *m)
{
    struct rtl *mm = (struct rtl *)m;
    struct result r;
    uint8_t v;

    if (!m->phy.link) {
        return 0;
    }
    r = resolve(mm);
    v = PHYS_LINK | (r.full ? PHYS_FULLDUP : 0);
    v |= r.speed == 1000 ? PHYS_1000F : r.speed == 100 ? 0x08 : 0x04;
    if (r.pause) {
        v |= PHYS_TXFLOW | PHYS_RXFLOW;
    }
    return v;
}

int
phy_ocp_read(struct rtl *m, uint32_t a, uint16_t *val)
{
    if (!phy_addr_ok(a)) {
        rtl_refuse(m, "PHY OCP read of 0x%04x: not an address the drivers use", a);
        if (m->p.strict) {
            *val = 0;
            return -1;
        }
    }
    switch (a) {
    case BMSR:
        *val = BMSR_BASE | (m->phy.link ? BMSR_LSTATUS : 0) |
               (m->phy.link && (*w(m, BMCR) & BMCR_ANENABLE) ? BMSR_ANEGDONE : 0);
        break;
    case PARAM_DATA:
        *val = m->phy.param[m->phy.param_addr];
        break;
    case PATCH_RDY:
        /* Stub: patch RAM ready while requested (FW ops 152-163). */
        *val = (uint16_t)((*w(m, PATCH_RDY) & ~0x40) | ((*w(m, PATCH_REQ) & 0x10) ? 0x40 : 0));
        break;
    case 0xc426:
    case 0xbcdc:
        *val = 0;       /* stubs, I: board values unknown (design 2.1) */
        break;
    default:
        *val = *w(m, a);
        break;
    }
    return 0;
}

static int
read_only(uint32_t a)
{
    return a == BMSR || a == PHYID1 || a == PHYID2 || a == ANLPAR || a == ANER ||
           a == STAT1000 || a == ESTATUS || a == PHYSR || a == 0xa616;
}

int
phy_ocp_write(struct rtl *m, uint32_t a, uint16_t v)
{
    if (!phy_addr_ok(a) || read_only(a)) {
        rtl_refuse(m, "PHY OCP write 0x%04x to 0x%04x: %s", v, a,
                   read_only(a) ? "read-only register" : "not an address the drivers use");
        if (m->p.strict || read_only(a)) {
            return -1;
        }
    }
    switch (a) {
    case BMCR: {
        uint16_t old = *w(m, BMCR);

        if (v & BMCR_RESET) {
            /* Self-clears at once (I:) and restores the defaults
             * (M:2683-2699, phy_device.c genphy_soft_reset). */
            defaults(m);
            *w(m, BMCR) = (uint16_t)(*w(m, BMCR) | (v & BMCR_PDOWN));
            restart(m);
            break;
        }
        *w(m, BMCR) = (uint16_t)(v & ~BMCR_ANRESTART);
        if ((v & BMCR_PDOWN) && !(old & BMCR_PDOWN)) {
            phy_link_update(m);         /* power-down drops the link */
        } else if ((v & BMCR_ANRESTART) || ((old & BMCR_PDOWN) && !(v & BMCR_PDOWN)) ||
                   ((old ^ v) & (BMCR_ANENABLE | BMCR_SPEED100 | BMCR_SPEED1000 |
                                 BMCR_FULLDPLX))) {
            restart(m);
        }
        break;
    }
    case PARAM_ADDR:
        m->phy.param_addr = v;
        break;
    case PARAM_DATA:
        /* I: no auto-increment; parameter 0xa014 is the patch RAM data
         * port whose pointer parameter 0xa012 sets (FW ops 172-183). */
        m->phy.param[m->phy.param_addr] = v;
        if (m->phy.param_addr == 0xa012) {
            m->phy.patch_ptr = v;
        } else if (m->phy.param_addr == 0xa014) {
            m->phy.patch[m->phy.patch_ptr % PHY_PATCH_WORDS] = v;
            m->phy.patch_ptr++;
        }
        break;
    default:
        *w(m, a) = v;
        break;
    }
    return 0;
}

/* ---- PHYAR view (FreeBSD). The paged view is deferred (decision 22):
 * strict refuses registers 16-30 on a page other than 0. ---- */

static int
mii_addr(struct rtl *m, unsigned reg, uint32_t *a)
{
    uint16_t pg = m->phy.phyar_page;

    if (pg == 0 || reg < 16) {
        *a = O(reg);
        if (pg != 0) {
            rtl_log(m, "PHYAR reg 0x%02x on page 0x%x: I: standard register", reg, pg);
        }
        return 0;
    }
    rtl_refuse(m, "PHYAR reg 0x%02x on page 0x%x: the paged view is deferred", reg, pg);
    if (m->p.strict) {
        return -1;
    }
    *a = ((uint32_t)pg << 4) + 2 * (reg - 16);
    return 0;
}

uint16_t
phy_mii_read(struct rtl *m, unsigned reg)
{
    uint32_t a;
    uint16_t v = 0;

    if (reg == 0x1f) {
        return m->phy.phyar_page;
    }
    if (mii_addr(m, reg, &a) == 0) {
        phy_ocp_read(m, a, &v);
    }
    return v;
}

void
phy_mii_write(struct rtl *m, unsigned reg, uint16_t val)
{
    uint32_t a;

    if (reg == 0x1f) {
        m->phy.phyar_page = val;
        return;
    }
    if (mii_addr(m, reg, &a) == 0) {
        phy_ocp_write(m, a, val);
    }
}
