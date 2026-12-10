/*
 * rtldev: the indirect register families (design 1.4): ERI (EXGMAC), MAC
 * OCP, PHY OCP, EPHY, CSI and PHYAR, with their flag protocol.
 *
 * Flag rule (all flag-polled families): bit 31 of the command register. A
 * write command sets it and the device clears it when done; a read command
 * leaves it clear and the device sets it when the data is ready
 * (M:1172-1261, M:1592-1613, F:451-519). With --flag-busy-reads N the
 * command register shows "not done" for N reads first.
 */
#include <string.h>

#include "rtl.h"

#define FLAG 0x80000000u

/* ---- addresses either driver uses (design 1.4 and 1.6) ---- */

/* ERI EXGMAC addresses (VER_46): FIFO sizes and pause thresholds
 * (M:3502-3518), packet filter and WoL (M:1831-1835, M:1949-1953, M:3890),
 * 0x5f0, 0xc0, 0xb8 (M:3892-3897), 0x1b0 (M:3904, M:5679-5690), MAC
 * address (M:6158-6172). */
static const uint16_t ERI_OK[] = { 0xb8, 0xc0, 0xc8, 0xcc, 0xd0, 0xdc, 0xe0, 0xe4,
                                   0xe8, 0x1b0, 0x5f0 };

static int
eri_ok(uint32_t a)
{
    size_t i;

    for (i = 0; i < sizeof(ERI_OK) / sizeof(ERI_OK[0]); i++) {
        if (ERI_OK[i] == a) {
            return 1;
        }
    }
    return 0;
}

/* MAC OCP words (VER_46, Linux only): see design 1.4. */
static int
mac_ocp_ok(uint32_t a)
{
    static const uint16_t one[] = {
        0xc094, 0xc09e, 0xc0ac, 0xc0b2,         /* M:3917-3925, M:3313, M:6869 */
        0xd412, 0xd420,                         /* M:3910-3922 */
        0xdd00, 0xdd02,                         /* ADC bias, M:2709-2723 */
        0xe02c, 0xe02e, 0xe032, 0xe034, 0xe038, /* LTR, M:3334-3434 */
        0xe048,                                 /* EEE TX idle, M:2452-2468 */
        0xe052, 0xe056, 0xe092, 0xe094,         /* M:3917-3920, M:3466-3499 */
        0xe0a2, 0xe0a6, 0xe0a8, 0xe0d6,         /* M:3409-3414, M:3921 */
        0xe63e, 0xe8de,                         /* M:3923, M:6174-6182 */
    };
    size_t i;

    for (i = 0; i < sizeof(one) / sizeof(one[0]); i++) {
        if (one[i] == a) {
            return 1;
        }
    }
    /* LTR latency block (M:3338-3426), MCU code and breakpoints
     * (rtl8168h-2.fw through mac_mcu_write, M:1461-1469; M:3855-3866). */
    return (a >= 0xcdd0 && a <= 0xcdfa) || (a >= 0xf800 && a <= 0xfbfe) ||
           (a >= 0xfc20 && a <= 0xfc3e);
}

/* EPHY registers VER_46 touches (M:3871-3880). */
static int
ephy_ok(unsigned r)
{
    return r == 0x01 || r == 0x04 || r == 0x05 || r == 0x06 || r == 0x1d || r == 0x1e;
}

/* ---- flag helper ---- */

static uint32_t
flag_read(struct rtl *m, unsigned *busy, uint32_t cmd)
{
    int write = (cmd & FLAG) != 0;
    int done;

    if (*busy > 0) {
        (*busy)--;
        done = 0;
    } else {
        done = 1;
    }
    /* Write: flag high while busy. Read: flag high once done. */
    (void)m;
    return (cmd & ~FLAG) | ((write ? !done : done) ? FLAG : 0);
}

static int
start_cmd(struct rtl *m, unsigned *busy, const char *fam, uint32_t val)
{
    if (*busy > 0) {
        rtl_refuse(m, "%s command 0x%08x while the previous one is busy", fam, val);
        if (m->p.strict) {
            return -1;
        }
    }
    *busy = m->p.flag_busy_reads;
    return 0;
}

/* ---- store helpers ---- */

static uint32_t
win32(const struct rtl *m, uint32_t off)
{
    return (uint32_t)m->win[off] | (uint32_t)m->win[off + 1] << 8 |
           (uint32_t)m->win[off + 2] << 16 | (uint32_t)m->win[off + 3] << 24;
}

static void
win32_put(struct rtl *m, uint32_t off, uint32_t v)
{
    m->win[off] = (uint8_t)v;
    m->win[off + 1] = (uint8_t)(v >> 8);
    m->win[off + 2] = (uint8_t)(v >> 16);
    m->win[off + 3] = (uint8_t)(v >> 24);
}

/* ERI 0xe0/0xe4 mirror MAC0-5 (M:6158-6172). I: one store. */
static uint8_t *
eri_byte(struct rtl *m, uint32_t a)
{
    if (a >= 0xe0 && a < 0xe6) {
        return &m->win[R_MAC0 + (a - 0xe0)];
    }
    return &m->eri[a];
}

/* ---- families ---- */

static void
eri_cmd(struct rtl *m, uint32_t val)
{
    uint32_t addr = val & 0xfff, type = (val >> 16) & 3, bm = (val >> 12) & 0xf;
    uint32_t data;
    unsigned i;

    if (type != 0 || (val & 0x7ffc0000u)) {
        rtl_refuse(m, "ERIAR 0x%08x: type %u (only EXGMAC is modelled)", val, type);
        return;
    }
    if ((addr & 3) || bm == 0) {
        rtl_refuse(m, "ERIAR 0x%08x: address not 4-aligned or empty byte mask (M:1179)", val);
        return;
    }
    if (!eri_ok(addr)) {
        rtl_refuse(m, "ERI %s of 0x%03x: not an address the drivers use", (val & FLAG) ? "write" : "read", addr);
        if (m->p.strict) {
            return;
        }
    }
    if (start_cmd(m, &m->busy_eri, "ERI", val) != 0) {
        return;
    }
    if (val & FLAG) {
        data = win32(m, R_ERIDR);
        for (i = 0; i < 4; i++) {
            if (bm & (1u << i)) {
                *eri_byte(m, addr + i) = (uint8_t)(data >> (8 * i));
            }
        }
    } else {
        data = 0;
        for (i = 0; i < 4; i++) {
            if (addr + i == 0xe6 || addr + i == 0xe7) {
                continue;       /* I: above MAC5 reads 0 */
            }
            data |= (uint32_t)*eri_byte(m, addr + i) << (8 * i);
        }
        win32_put(m, R_ERIDR, data);
    }
    win32_put(m, R_ERIAR, val);
}

static void
mac_ocp_cmd(struct rtl *m, uint32_t val)
{
    uint32_t addr = ((val >> 16) & 0x7fff) << 1;

    if (!(val & FLAG) && (val & 0xffff)) {
        rtl_refuse(m, "OCPDR read 0x%08x: odd address or data bits set (M:1232-1235)", val);
        return;
    }
    if (!mac_ocp_ok(addr)) {
        rtl_refuse(m, "MAC OCP %s of 0x%04x: not an address the drivers use",
                   (val & FLAG) ? "write" : "read", addr);
        if (m->p.strict) {
            return;
        }
    }
    if (val & FLAG) {
        if (addr == 0xc0b2) {
            rtl_log(m, "MAC OCP 0xc0b2 write 0x%04x ignored (stub reads 0)", val & 0xffff);
        } else {
            m->mac_ocp[addr >> 1] = (uint16_t)val;
        }
    }
    m->mac_ocp_addr = (uint16_t)addr;
    win32_put(m, R_OCPDR, val & ~FLAG);
}

static uint32_t
mac_ocp_data(struct rtl *m)
{
    uint32_t a = m->mac_ocp_addr;
    uint16_t d;

    switch (a) {
    case 0xc0b2:
        d = 0;          /* stub: the board printed "can't disable ASPM" (design 1.1) */
        break;
    case 0xdd00:
        d = 0;          /* stub, I: board value unknown */
        break;
    default:
        d = m->mac_ocp[a >> 1];
        break;
    }
    return (a << 15) | d;
}

static void
gphy_cmd(struct rtl *m, uint32_t val)
{
    uint32_t addr = ((val >> 16) & 0x7fff) << 1;
    uint16_t d = 0;

    if (!(val & FLAG) && (val & 0xffff)) {
        rtl_refuse(m, "GPHY_OCP read 0x%08x: odd address or data bits set (M:1232-1235)", val);
        return;
    }
    if (start_cmd(m, &m->busy_gphy, "PHY OCP", val) != 0) {
        return;
    }
    if (val & FLAG) {
        if (phy_ocp_write(m, addr, (uint16_t)val) != 0 && m->p.strict) {
            return;
        }
        win32_put(m, R_GPHY_OCP, val);
    } else {
        if (phy_ocp_read(m, addr, &d) != 0 && m->p.strict) {
            return;
        }
        win32_put(m, R_GPHY_OCP, (val & 0x7fff0000u) | d);
    }
}

static void
ephy_cmd(struct rtl *m, uint32_t val)
{
    unsigned r = (val >> 16) & 0x1f;

    if (val & 0x7fe00000u || (!(val & FLAG) && (val & 0xffff))) {
        rtl_refuse(m, "EPHYAR 0x%08x: bits outside reg/data (M:394-399)", val);
        return;
    }
    if (!ephy_ok(r)) {
        rtl_refuse(m, "EPHY %s of reg 0x%02x: not a register the drivers use",
                   (val & FLAG) ? "write" : "read", r);
        if (m->p.strict) {
            return;
        }
    }
    if (start_cmd(m, &m->busy_ephy, "EPHY", val) != 0) {
        return;
    }
    if (val & FLAG) {
        m->ephy[r] = (uint16_t)val;
        win32_put(m, R_EPHYAR, val);
    } else {
        win32_put(m, R_EPHYAR, (val & 0x001f0000u) | m->ephy[r]);
    }
}

static void
csi_cmd(struct rtl *m, uint32_t val)
{
    uint32_t addr = val & 0xfff, fn = (val >> 16) & 7, be = (val >> 12) & 0xf;

    if (fn != 0 || (val & 0x7ff80000u) || be != 0xf || (addr & 3)) {
        rtl_refuse(m, "CSIAR 0x%08x: function %u, byte enable %x (drivers use 0, 0xf, M:3176-3209)",
                   val, fn, be);
        return;
    }
    if (start_cmd(m, &m->busy_csi, "CSI", val) != 0) {
        return;
    }
    if (val & FLAG) {
        if (m->ops != NULL && m->ops->cfg_write32 != NULL) {
            m->ops->cfg_write32(m->opaque, addr, win32(m, R_CSIDR), 0xf);
        }
    } else {
        win32_put(m, R_CSIDR, m->ops != NULL && m->ops->cfg_read32 != NULL
                                  ? m->ops->cfg_read32(m->opaque, addr) : 0xffffffffu);
    }
    win32_put(m, R_CSIAR, val);
}

static void
phyar_cmd(struct rtl *m, uint32_t val)
{
    unsigned r = (val >> 16) & 0x1f;

    if (val & 0x7fe00000u) {
        rtl_refuse(m, "PHYAR 0x%08x: bits outside reg/data (F:451-519)", val);
        return;
    }
    if (start_cmd(m, &m->busy_phyar, "PHYAR", val) != 0) {
        return;
    }
    if (val & FLAG) {
        phy_mii_write(m, r, (uint16_t)val);
        win32_put(m, R_PHYAR, val);
    } else {
        win32_put(m, R_PHYAR, (val & 0x001f0000u) | phy_mii_read(m, r));
    }
}

uint32_t
ind_read(struct rtl *m, uint32_t off)
{
    switch (off) {
    case R_ERIAR:
        return flag_read(m, &m->busy_eri, win32(m, off));
    case R_GPHY_OCP:
        return flag_read(m, &m->busy_gphy, win32(m, off));
    case R_EPHYAR:
        return flag_read(m, &m->busy_ephy, win32(m, off));
    case R_CSIAR:
        return flag_read(m, &m->busy_csi, win32(m, off));
    case R_PHYAR:
        return flag_read(m, &m->busy_phyar, win32(m, off));
    case R_OCPDR:
        return mac_ocp_data(m);     /* no flag (M:1297-1305) */
    default:                        /* ERIDR, CSIDR */
        return win32(m, off);
    }
}

void
ind_write(struct rtl *m, uint32_t off, uint32_t val)
{
    switch (off) {
    case R_ERIDR:
    case R_CSIDR:
        win32_put(m, off, val);
        break;
    case R_ERIAR:
        eri_cmd(m, val);
        break;
    case R_OCPDR:
        mac_ocp_cmd(m, val);
        break;
    case R_GPHY_OCP:
        gphy_cmd(m, val);
        break;
    case R_EPHYAR:
        ephy_cmd(m, val);
        break;
    case R_CSIAR:
        csi_cmd(m, val);
        break;
    case R_PHYAR:
        phyar_cmd(m, val);
        break;
    }
}

void
ind_reset(struct rtl *m)
{
    memset(m->eri, 0, sizeof(m->eri));
    memset(m->mac_ocp, 0, sizeof(m->mac_ocp));
    memset(m->ephy, 0, sizeof(m->ephy));
    m->mac_ocp_addr = 0;
}
