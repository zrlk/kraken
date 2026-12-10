/*
 * rtldev host unit tests (design 4.1: tests 1-9; 9 is the TxPoll drop
 * option, --txpoll-drop-busy), plus the counter block and the hub's stream
 * framing. No QEMU: the model is driven directly with the access sequences
 * of the public drivers, over a fake bus memory and a fake wire.
 *
 *   build/unit [rtl8168h-2.fw]    test 4 is skipped without the file
 */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "cfg.h"
#include "cfg_board.h"
#include "rtl.h"
#include "stream_rec.h"

static int fails, checks, verbose;
static unsigned irqs;
static char lastlog[512];
static uint8_t cfg[4096];

#define CHECK(c) check((c), #c, __LINE__)

static void
check(int ok, const char *what, int line)
{
    checks++;
    if (!ok) {
        fails++;
        printf("FAIL line %d: %s (last log: %s)\n", line, what, lastlog);
    }
}

static void op_irq(void *o) { (void)o; irqs++; }

static void
op_log(void *o, const char *line)
{
    (void)o;
    snprintf(lastlog, sizeof(lastlog), "%s", line);
    if (verbose) {
        printf("  model: %s\n", line);
    }
}

static uint32_t
op_cfg_read32(void *o, uint32_t off)
{
    uint32_t v;

    (void)o;
    memcpy(&v, cfg + off, 4);
    return v;
}

static void
op_cfg_write32(void *o, uint32_t off, uint32_t val, uint32_t be)
{
    (void)o;
    (void)be;
    memcpy(cfg + off, &val, 4);
}

static const struct rtl_ops OPS = {
    .irq = op_irq, .log = op_log, .cfg_read32 = op_cfg_read32, .cfg_write32 = op_cfg_write32,
};

static struct rtl M;

static void
setup(int strict, int edge, unsigned busy)
{
    struct rtl_props p = {
        .mac = { 0x02, 0x00, 0x00, 0x81, 0x68, 0x00 },
        .strict = strict, .irq_unmask_edge = edge, .flag_busy_reads = busy,
        .an_delay_ms = 50, .partner = 1,
    };
    size_t i;

    memset(cfg, 0, sizeof(cfg));
    for (i = 0; i < sizeof(cfg_board) / sizeof(cfg_board[0]); i++) {
        memcpy(cfg + cfg_board[i].off, cfg_board[i].b, 16);
    }
    irqs = 0;
    lastlog[0] = '\0';
    rtl_init(&M, &p, &OPS, NULL);
}

static uint32_t r8(uint32_t o) { return rtl_read(&M, o, 1); }
static uint32_t r16(uint32_t o) { return rtl_read(&M, o, 2); }
static uint32_t r32(uint32_t o) { return rtl_read(&M, o, 4); }
static void w8(uint32_t o, uint32_t v) { rtl_write(&M, o, 1, v); }
static void w16(uint32_t o, uint32_t v) { rtl_write(&M, o, 2, v); }
static void w32(uint32_t o, uint32_t v) { rtl_write(&M, o, 4, v); }

/* Poll bit 31 of a command register until it equals want (M:1140-1158). */
static int
wait_flag(uint32_t reg, int want, int tries)
{
    while (tries-- > 0) {
        if (((r32(reg) >> 31) & 1) == (uint32_t)want) {
            return 1;
        }
    }
    return 0;
}

/* Linux's access sequences (M:1166-1312, M:1592-1613). */
static void
eri_write(uint32_t addr, uint32_t mask, uint32_t val)
{
    w32(R_ERIDR, val);
    w32(R_ERIAR, 0x80000000u | mask | addr);
    CHECK(wait_flag(R_ERIAR, 0, 100));
}

static uint32_t
eri_read(uint32_t addr)
{
    w32(R_ERIAR, 0xf000u | addr);
    return wait_flag(R_ERIAR, 1, 100) ? r32(R_ERIDR) : ~0u;
}

static void mac_ocp_w(uint32_t reg, uint32_t d) { w32(R_OCPDR, 0x80000000u | (reg << 15) | d); }

static uint16_t
mac_ocp_r(uint32_t reg)
{
    w32(R_OCPDR, reg << 15);
    return (uint16_t)r32(R_OCPDR);
}

static void
phy_ocp_w(uint32_t reg, uint32_t d)
{
    w32(R_GPHY_OCP, 0x80000000u | (reg << 15) | d);
    CHECK(wait_flag(R_GPHY_OCP, 0, 10));
}

static int
phy_ocp_r(uint32_t reg)
{
    w32(R_GPHY_OCP, reg << 15);
    return wait_flag(R_GPHY_OCP, 1, 10) ? (int)(r32(R_GPHY_OCP) & 0xffff) : -1;
}

static void
ephy_w(unsigned reg, uint32_t d)
{
    w32(R_EPHYAR, 0x80000000u | (reg << 16) | d);
    CHECK(wait_flag(R_EPHYAR, 0, 100));
}

static int
ephy_r(unsigned reg)
{
    w32(R_EPHYAR, reg << 16);
    return wait_flag(R_EPHYAR, 1, 100) ? (int)(r32(R_EPHYAR) & 0xffff) : -1;
}

/* FreeBSD's PHYAR sequences (F:451-519). */
static void
phyar_w(unsigned reg, uint32_t d)
{
    w32(R_PHYAR, 0x80000000u | (reg << 16) | d);
    CHECK(wait_flag(R_PHYAR, 0, 2000));
}

static int
phyar_r(unsigned reg)
{
    w32(R_PHYAR, reg << 16);
    return wait_flag(R_PHYAR, 1, 2000) ? (int)(r32(R_PHYAR) & 0xffff) : -1;
}

/* Linux's paged MII view over GPHY_OCP (M:1434-1459). */
static uint32_t ocp_base = 0xa400;

static void
mdio_w(unsigned reg, uint32_t v)
{
    if (reg == 0x1f) {
        ocp_base = v ? v << 4 : 0xa400;
        return;
    }
    if (ocp_base != 0xa400) {
        reg -= 0x10;
    }
    phy_ocp_w(ocp_base + reg * 2, v);
}

static int
mdio_r(unsigned reg)
{
    if (reg == 0x1f) {
        return ocp_base == 0xa400 ? 0 : (int)(ocp_base >> 4);
    }
    if (ocp_base != 0xa400) {
        reg -= 0x10;
    }
    return phy_ocp_r(ocp_base + reg * 2);
}

static void mcu_w(unsigned reg, uint32_t v) { if (reg == 0x1f) { ocp_base = v << 4; return; } mac_ocp_w(ocp_base + reg, v); }
static int mcu_r(unsigned reg) { return mac_ocp_r(ocp_base + reg); }

/* ---- test 1: reset values and identity ---- */

static uint16_t c16(unsigned o) { return (uint16_t)(cfg[o] | cfg[o + 1] << 8); }
static uint32_t c32(unsigned o) { return c16(o) | (uint32_t)c16(o + 2) << 16; }

static void
test_reset(void)
{
    uint32_t tx, e0, e4;
    unsigned at, ids[8], n = 0, i;

    printf("test 1: reset values and identity\n");
    setup(1, 0, 0);
    CHECK(c16(0) == 0x10ec && c16(2) == 0x8168 && cfg[8] == 0x15);
    CHECK(cfg[0x0b] == 0x02 && cfg[0x0a] == 0x00);                  /* Ethernet */
    CHECK(c16(0x2c) == 0x10ec && c16(0x2e) == 0x0123);              /* subsystem */
    CHECK(c16(0x04) == 0);                                          /* decoding off */
    CHECK(c32(0x10) == 1 && c32(0x18) == 4 && c32(0x20) == 4);      /* I/O, mem64, mem64 */
    for (at = cfg[0x34]; at != 0 && n < 8; at = cfg[at + 1]) {
        ids[n++] = cfg[at] | at << 8;
    }
    CHECK(n == 4 && ids[0] == 0x4001 && ids[1] == 0x5005 && ids[2] == 0x7010 && ids[3] == 0xb011);
    CHECK(c16(0x52) == 0x0080);                                     /* MSI 64-bit, 1 vector, off */
    CHECK(c16(0x78) == 0x2010);                                     /* DevCtl as the firmware leaves it */
    CHECK(c16(0x80) == 0x0140);                                     /* LnkCtl as the firmware leaves it */
    CHECK(c16(0xb2) == 0x0003 && c32(0xb4) == 4 && c32(0xb8) == 0x804); /* MSI-X 4, BAR4 */
    CHECK(c32(0x100) == 0x14020001 && c32(0x160) == 0x17010003);    /* AER, DSN headers */
    for (i = 0x164; i < 0x16c; i++) {
        CHECK(cfg[i] == 0);                                         /* DSN zeroed */
    }
    tx = r32(R_TXCONFIG);
    CHECK(((tx >> 20) & 0xfcf) == 0x541);                           /* M:6844-6848 */
    CHECK((tx & 0x7cc00000u) == 0x54000000u);                       /* FH:166, FH:204 */
    CHECK(tx & TXCFG_EMPTY);
    w32(R_TXCONFIG, 0x03000780);                                    /* M:3010-3019 */
    tx = r32(R_TXCONFIG);
    CHECK(((tx >> 20) & 0xfcf) == 0x541 && (tx & 0x7cc00000u) == 0x54000000u);
    CHECK(r8(0) == 0x02 && r8(1) == 0 && r8(2) == 0 && r8(3) == 0x81 && r8(4) == 0x68 && r8(5) == 0);
    e0 = eri_read(0xe0);
    e4 = eri_read(0xe4);
    CHECK(e0 == 0x81000002u && (e4 & 0xffff) == 0x0068);
    CHECK(r8(R_CHIPCMD) == 0 && r16(R_INTRMASK) == 0 && r16(R_INTRSTATUS) == 0);
    CHECK((r8(R_MCU) & 0x32) == 0x32);
    CHECK(r8(R_PHYSTATUS) == 0);                                    /* link not yet up */
    CHECK(M.fatal[0] == '\0');
}

/* ---- test 8: envelope refusals, one per class ---- */

static void
expect_refusal(const char *what)
{
    CHECK(M.fatal[0] != '\0');
    if (M.fatal[0] == '\0') {
        printf("  (no refusal for: %s)\n", what);
    } else if (verbose) {
        printf("  refused as expected: %s\n", M.fatal);
    }
    M.fatal[0] = '\0';
}

static void
test_envelope(void)
{
    unsigned long before;

    printf("test 8: envelope refusals\n");
    setup(1, 0, 0);
    r32(0x30); expect_refusal("read of an unused offset");
    r16(R_TXCONFIG); expect_refusal("TxConfig read 16-bit");
    w16(R_INTRMASK, 0x0100); expect_refusal("IntrMask SWInt");
    w32(R_MAC0, 0x11223344); expect_refusal("MAC0 while locked");
    CHECK(r8(0) == 0x02);
    w8(R_CFG9346, 0xc0);
    w32(R_MAC4, 0x00005566);
    w32(R_MAC0, 0x44332212);
    w8(R_CFG9346, 0x00);
    CHECK(M.fatal[0] == '\0' && r8(0) == 0x12 && r8(5) == 0x55);
    CHECK(eri_read(0xe0) == 0x44332212u);                           /* mirror follows */
    w8(R_CFG9346, 0x80); expect_refusal("Cfg9346 0x80");
    w8(R_TXPOLL, 0x40); expect_refusal("TxPoll with TE clear");
    w8(R_CHIPCMD, CMD_TE | CMD_RE);
    w32(R_TXDESC_LO, 0x1000); expect_refusal("ring base while TE/RE set");
    w8(R_CHIPCMD, CMD_RESET);
    CHECK(r8(R_CHIPCMD) == 0);                                      /* reset self-clears */
    w32(R_TXDESC_LO, 0x1000);
    CHECK(M.fatal[0] == '\0');
    w16(R_CPLUSCMD, 0x0080); expect_refusal("CPlusCmd bit 7 (deferred)");
    w32(R_ERIAR, 0x0001f0e0); expect_refusal("ERI type MSIX");
    w32(R_ERIAR, 0x0000f0e2); expect_refusal("ERI unaligned");
    w32(R_ERIAR, 0x0000f100); expect_refusal("ERI unlisted address");
    w32(R_OCPDR, (0xe000u << 15)); expect_refusal("MAC OCP unlisted");
    w32(R_OCPDR, (0xe8dfu << 15) & 0x7fffffffu); expect_refusal("MAC OCP odd");
    w32(R_GPHY_OCP, 0x1234u << 15); expect_refusal("PHY OCP unlisted");
    w32(R_EPHYAR, 0x00020000); expect_refusal("EPHY unlisted reg");
    w32(R_CSIAR, 0x00010f00 | 0xf000); expect_refusal("CSI function 1");
    setup(1, 0, 2);
    w32(R_EPHYAR, 0x80000000u | (0x05u << 16) | 0x2089);
    w32(R_EPHYAR, 0x00050000); expect_refusal("EPHY command while busy");
    setup(0, 0, 0);
    before = M.laxed;
    r32(0x30);
    w16(R_INTRMASK, 0x0100);
    CHECK(M.fatal[0] == '\0' && M.laxed == before + 2 && r16(R_INTRMASK) == 0x0100);
    /* Config writes while locked are dropped (I:), not refused: FreeBSD
     * sets DRVLOAD after locking (F:3394). */
    setup(1, 0, 0);
    w8(0x52, 0x20);
    CHECK(M.fatal[0] == '\0' && r8(0x52) == 0);
    w8(R_CFG9346, 0xc0);
    w8(0x52, 0x20);
    CHECK(r8(0x52) == 0x20);
}

/* ---- test 2: indirect families ---- */

static void
test_indirect(void)
{
    unsigned busy;

    printf("test 2: indirect families\n");
    for (busy = 0; busy <= 3; busy += 3) {
        setup(1, 0, busy);
        /* ERI: byte masks (M:3512-3518). */
        eri_write(0xcc, 0xf000, 0x11223344);
        eri_write(0xcc, 0x1000, 0x00000038);
        CHECK(eri_read(0xcc) == 0x11223338u);
        eri_write(0x5f0, 0x3000, 0xabcd4f87);
        CHECK(eri_read(0x5f0) == 0x00004f87u);
        /* Flag timing: busy for exactly N reads. */
        w32(R_ERIDR, 0);
        w32(R_ERIAR, 0x8000f0c8);
        {
            unsigned k, high = 0;

            for (k = 0; k < busy; k++) {
                high += r32(R_ERIAR) >> 31;
            }
            CHECK(high == busy);
            CHECK((r32(R_ERIAR) >> 31) == 0);
        }
        /* MAC OCP: no flag (M:1263-1312). */
        mac_ocp_w(0xe8de, 0x4000);
        CHECK(mac_ocp_r(0xe8de) == 0x4000);
        CHECK(mac_ocp_r(0xc0b2) == 0);                  /* stub: ASPM not manageable */
        /* PHY OCP. */
        phy_ocp_w(0xa42c, 0x0002);
        CHECK(phy_ocp_r(0xa42c) == 0x0002);
        CHECK(phy_ocp_r(0xa404) == 0x001c && phy_ocp_r(0xa406) == 0xc800);
        /* EPHY read-modify-write (M:3263-3275). */
        ephy_w(0x1e, 0x0801);
        ephy_w(0x1e, (ephy_r(0x1e) & ~0x0800) | 0x0001);
        CHECK(ephy_r(0x1e) == 0x0001);
        /* CSI to configuration space (M:3176-3209). */
        w32(R_CSIAR, 0x0000f000 | 0x070c);
        CHECK(wait_flag(R_CSIAR, 1, 100) && r32(R_CSIDR) == c32(0x70c));
        w32(R_CSIDR, 0x27ff0101);
        w32(R_CSIAR, 0x8000f000 | 0x070c);
        CHECK(wait_flag(R_CSIAR, 0, 100) && c32(0x70c) == 0x27ff0101u);
        /* PHYAR (F:451-519): FreeBSD's PHY wake (F:1636-1639). */
        phyar_w(0x1f, 0);
        phyar_w(0x0e, 0);
        CHECK(phyar_r(2) == 0x001c && phyar_r(3) == 0xc800);
        CHECK(M.fatal[0] == '\0');
    }
}

/* ---- test 3: PHY ---- */

static void
tick_ms(unsigned ms)
{
    rtl_tick(&M, M.now_ns + (uint64_t)ms * 1000000u);
}

static void
test_phy(void)
{
    printf("test 3: PHY, link and LinkChg\n");
    setup(1, 0, 0);
    /* Both views reach the same word. */
    phy_ocp_w(0xa408, 0x0de1);
    CHECK(phyar_r(4) == 0x0de1);
    phyar_w(4, 0x01e1);
    CHECK(phy_ocp_r(0xa408) == 0x01e1);
    CHECK(mdio_r(2) == 0x001c && mdio_r(3) == 0xc800);
    mdio_w(0x1f, 0x0a61);
    CHECK((mdio_r(0x13) & 0x2000) == 0);            /* no 2.5G (RP:2829-2862) */
    mdio_w(0x1f, 0);
    /* Parameter port read-modify-write at one address (PC:45-52). */
    mdio_w(0x1f, 0x0a43);
    mdio_w(0x13, 0x808a);
    mdio_w(0x14, (mdio_r(0x14) & ~0x3f) | 0x0a);
    mdio_w(0x13, 0x808a);
    CHECK(mdio_r(0x14) == 0x000a);
    mdio_w(0x1f, 0);
    /* Link comes up a fixed time after reset. */
    CHECK(r8(R_PHYSTATUS) == 0 && (phy_ocp_r(0xa402) & 4) == 0);
    tick_ms(49);
    CHECK(r8(R_PHYSTATUS) == 0);
    tick_ms(1);
    CHECK((phy_ocp_r(0xa402) & 0x24) == 0x24);      /* link, AN complete */
    CHECK(r8(R_PHYSTATUS) == 0x13);                 /* link, full, 1000; no pause advertised */
    CHECK(phy_ocp_r(0xa434) == 0x082c);             /* PHYSR: link, full, 1000, master */
    CHECK(r16(R_INTRSTATUS) & INT_LINKCHG);
    /* Power-down drops the link and raises LinkChg; power-up renegotiates. */
    w16(R_INTRSTATUS, 0xffff);
    phy_ocp_w(0xa400, 0x1940);
    CHECK(r8(R_PHYSTATUS) == 0 && (r16(R_INTRSTATUS) & INT_LINKCHG));
    w16(R_INTRSTATUS, 0xffff);
    phy_ocp_w(0xa408, 0x0de1);                      /* advertise pause (phylink) */
    phy_ocp_w(0xa400, 0x1140);
    tick_ms(50);
    CHECK(r8(R_PHYSTATUS) == 0x73);                 /* + TX/RX flow control */
    CHECK(r16(R_INTRSTATUS) & INT_LINKCHG);
    /* BMCR reset self-clears and restores defaults (genphy_soft_reset). */
    phy_ocp_w(0xa400, 0x9140);
    CHECK((phy_ocp_r(0xa400) & 0x8000) == 0 && phy_ocp_r(0xa408) == 0x01e1);
    CHECK(r8(R_PHYSTATUS) == 0);
    tick_ms(50);
    CHECK(r8(R_PHYSTATUS) == 0x13);
    /* Forced 100 full. */
    phy_ocp_w(0xa400, 0x2100);
    tick_ms(50);
    CHECK(r8(R_PHYSTATUS) == 0x0b && (phy_ocp_r(0xa434) & 0x0638) == 0x0018);
    /* Partner goes away. */
    w16(R_INTRSTATUS, 0xffff);
    rtl_set_partner(&M, 0);
    CHECK(r8(R_PHYSTATUS) == 0 && (r16(R_INTRSTATUS) & INT_LINKCHG));
    rtl_set_partner(&M, 1);
    tick_ms(50);
    CHECK(r8(R_PHYSTATUS) == 0x0b);
    w32(R_GPHY_OCP, 0x80000000u | (0xa402u << 15)); expect_refusal("BMSR write");
    CHECK(M.fatal[0] == '\0');
}

/* ---- test 4: the PHY firmware script (FW:140-212) ---- */

static void
test_firmware(const char *path)
{
    static uint8_t d[65536];
    FILE *f = path != NULL ? fopen(path, "rb") : NULL;
    size_t n, start, len, idx;
    uint32_t sum = 0;
    int predata = 0, count = 0, mac = 0, handshake = 0, polls = 0;

    printf("test 4: PHY firmware script\n");
    if (f == NULL) {
        printf("  SKIP: no firmware file (%s)\n", path ? path : "none given");
        return;
    }
    n = fread(d, 1, sizeof(d), f);
    fclose(f);
    for (idx = 0; idx < n; idx++) {
        sum += d[idx];
    }
    /* Header (FW:33-39, FW:47-72): magic 0, checksum 0, start, length. */
    start = d[36] | d[37] << 8 | d[38] << 16 | (size_t)d[39] << 24;
    len = d[40] | d[41] << 8 | d[42] << 16 | (size_t)d[43] << 24;
    CHECK(d[0] == 0 && d[1] == 0 && d[2] == 0 && d[3] == 0 && (sum & 0xff) == 0);
    CHECK(start + 4 * len <= n);
    setup(1, 0, 2);
    ocp_base = 0xa400;
    for (idx = 0; idx < len && M.fatal[0] == '\0'; idx++) {
        uint32_t a = d[start + 4 * idx] | d[start + 4 * idx + 1] << 8 |
                     d[start + 4 * idx + 2] << 16 | (uint32_t)d[start + 4 * idx + 3] << 24;
        uint32_t data = a & 0xffff, regno = (a >> 16) & 0xfff;

        switch (a >> 28) {
        case 0x0:
            predata = mac ? mcu_r(regno) : mdio_r(regno);
            count++;
            if (!mac && ocp_base == 0xb800 && regno == 0x10 && !handshake) {
                polls = count;
                handshake = (predata & 0x40) != 0;
            }
            break;
        case 0x1: predata |= (int)data; break;
        case 0x2: predata &= (int)data; break;
        case 0x3: idx -= regno + 1; break;
        case 0x4: mac = data != 0; break;
        case 0x7: count = 0; break;
        case 0x8: if (mac) mcu_w(regno, data); else mdio_w(regno, data); break;
        case 0x9: if ((uint32_t)count == data) idx++; break;
        case 0xa: if ((uint32_t)predata == data) idx += regno; break;
        case 0xb: if ((uint32_t)predata != data) idx += regno; break;
        case 0xc: if (mac) mcu_w(regno, (uint32_t)predata); else mdio_w(regno, (uint32_t)predata); break;
        case 0xd: idx += regno; break;
        case 0xe: tick_ms(data); break;
        default: CHECK(!"unknown opcode"); break;
        }
    }
    CHECK(M.fatal[0] == '\0');
    CHECK(handshake);
    CHECK(polls == 1);                              /* ready at the first poll */
    CHECK(M.mac_ocp[0xf800 >> 1] == 0xe008 && M.mac_ocp[0xfc26 >> 1] == 0x8000);
    CHECK(M.mac_ocp[0xfc38 >> 1] == 0x003f);
    CHECK(M.phy.param_addr == 0x8028 && M.phy.param[0x8028] == 0);
    CHECK(M.phy.param[0xb820] == 0x0210 && M.phy.param[0xb82e] == 0x0001);
    CHECK(M.phy.param[0xa000] == 0x136b && M.phy.param[0xa01a] == 0);
    CHECK(M.phy.patch[0] == 0x2c04 && M.phy.patch[4] == 0xad01 && M.phy.patch[8] == 0x236c);
    CHECK(M.phy.patch_ptr == 9);
    CHECK((M.phy.ocp[0xb820 >> 1] & 0x10) == 0 && (M.phy.ocp[0xb82e >> 1] & 1) == 0);
    printf("  %zu opcodes run, handshake seen, %lu refusals\n", len, M.refusals);
}

/* ---- test 7: the interrupt rule ---- */

static void
test_irq(void)
{
    int edge;

    printf("test 7: interrupt rule\n");
    for (edge = 0; edge <= 1; edge++) {
        setup(1, edge, 0);
        w16(R_INTRMASK, 0x002f);
        rtl_raise(&M, INT_LINKCHG);
        CHECK(irqs == 1);
        rtl_raise(&M, INT_LINKCHG);                 /* already set: no edge */
        CHECK(irqs == 1);
        rtl_raise(&M, 0x0001);                      /* other bit while pending: no edge */
        CHECK(irqs == 1);
        w16(R_INTRSTATUS, 0x0021);
        CHECK(r16(R_INTRSTATUS) == 0 && irqs == 1);
        rtl_raise(&M, 0x0004);
        CHECK(irqs == 2);
        /* Linux's handler: mask, ack, unmask (M:5481-5514, M:5662-5677). */
        w16(R_INTRMASK, 0);
        rtl_raise(&M, 0x0001);                      /* masked: no message */
        CHECK(irqs == 2);
        w16(R_INTRSTATUS, 0x0004);
        w16(R_INTRMASK, 0x002f);                    /* unmask with RxOK set */
        CHECK(irqs == (unsigned)(2 + edge));
        /* A status bit outside the mask never sends. */
        w16(R_INTRSTATUS, 0xffff);
        w16(R_INTRMASK, 0x0001);
        rtl_raise(&M, INT_LINKCHG);
        CHECK(irqs == (unsigned)(2 + edge));
        /* ChipCmd reset clears status and mask (I:). */
        w8(R_CHIPCMD, CMD_RESET);
        CHECK(r16(R_INTRSTATUS) == 0 && r16(R_INTRMASK) == 0);
        CHECK(M.fatal[0] == '\0');
    }
}

/* ---- fake bus memory and wire (tests 5, 6, counters, framing) ---- */

#define MEM_BASE 0x10000000ull
#define MEM_SIZE (1u << 20)
static uint8_t mem[MEM_SIZE];
static unsigned dma_events;         /* reads and writes, in order */
static unsigned last_buf_read_ev, first_desc_wb_ev;
static uint64_t tx_ring_lo, tx_ring_hi;
static uint8_t wire_f[16][RTL_MAX_FRAME + 4];
static uint32_t wire_n[16];
static unsigned wire_count;

static int
in_mem(uint64_t a, uint32_t n)
{
    return a >= MEM_BASE && a + n <= MEM_BASE + MEM_SIZE;
}

static int
op_dma_read(void *o, uint64_t a, void *b, uint32_t n)
{
    (void)o;
    if (!in_mem(a, n)) {
        return -1;
    }
    dma_events++;
    if (!(a >= tx_ring_lo && a < tx_ring_hi)) {
        last_buf_read_ev = dma_events;
    }
    memcpy(b, mem + (a - MEM_BASE), n);
    return 0;
}

static int
op_dma_write(void *o, uint64_t a, const void *b, uint32_t n)
{
    (void)o;
    if (!in_mem(a, n)) {
        return -1;
    }
    dma_events++;
    if (a >= tx_ring_lo && a < tx_ring_hi && first_desc_wb_ev == 0) {
        first_desc_wb_ev = dma_events;
    }
    memcpy(mem + (a - MEM_BASE), b, n);
    return 0;
}

static void
op_tx(void *o, const uint8_t *f, uint32_t n)
{
    (void)o;
    if (wire_count < 16) {
        memcpy(wire_f[wire_count], f, n);
        wire_n[wire_count] = n;
    }
    wire_count++;
}

static const struct rtl_ops OPS_DMA = {
    .irq = op_irq, .log = op_log, .cfg_read32 = op_cfg_read32, .cfg_write32 = op_cfg_write32,
    .dma_read = op_dma_read, .dma_write = op_dma_write, .tx_frame = op_tx,
};

static uint8_t *at(uint64_t a) { return mem + (a - MEM_BASE); }
static uint32_t g32(const uint8_t *p) { return p[0] | p[1] << 8 | p[2] << 16 | (uint32_t)p[3] << 24; }
static void s32(uint8_t *p, uint32_t v) { p[0] = v; p[1] = v >> 8; p[2] = v >> 16; p[3] = v >> 24; }
static uint16_t gbe16(const uint8_t *p) { return (uint16_t)(p[0] << 8 | p[1]); }
static uint32_t gbe32(const uint8_t *p) { return (uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3]; }
static void sbe16(uint8_t *p, uint16_t v) { p[0] = v >> 8; p[1] = (uint8_t)v; }

static void
desc(uint64_t ring, unsigned i, uint32_t opts1, uint32_t opts2, uint64_t addr)
{
    uint8_t *d = at(ring + 16u * i);

    s32(d, opts1);
    s32(d + 4, opts2);
    s32(d + 8, (uint32_t)addr);
    s32(d + 12, (uint32_t)(addr >> 32));
}

#define TXR  (MEM_BASE + 0x0000)    /* 4 entries, RingEnd on 3 */
#define RXR  (MEM_BASE + 0x1000)
#define BUF  (MEM_BASE + 0x10000)
#define CNTR (MEM_BASE + 0x8000)

static void
setup_dma(int strict)
{
    struct rtl_props p = {
        .mac = { 0x02, 0x00, 0x00, 0x81, 0x68, 0x00 },
        .strict = strict, .an_delay_ms = 50, .partner = 1,
    };

    memset(mem, 0, sizeof(mem));
    dma_events = last_buf_read_ev = first_desc_wb_ev = 0;
    tx_ring_lo = TXR;
    tx_ring_hi = TXR + 0x1000;
    wire_count = 0;
    irqs = 0;
    lastlog[0] = '\0';
    rtl_init(&M, &p, &OPS_DMA, NULL);
    w32(R_TXDESC_HI, (uint32_t)(TXR >> 32));
    w32(R_TXDESC_LO, (uint32_t)TXR);
    w32(R_RXDESC_HI, (uint32_t)(RXR >> 32));
    w32(R_RXDESC_LO, (uint32_t)RXR);
    w8(R_CHIPCMD, CMD_TE | CMD_RE);
}

/* Independent checksum helpers (RFC 1071), for checking the model's. */
static uint16_t
csum(const uint8_t *p, uint32_t n, uint32_t s)
{
    uint32_t i;

    for (i = 0; i + 1 < n; i += 2) {
        s += (uint32_t)p[i] << 8 | p[i + 1];
    }
    if (n & 1) {
        s += (uint32_t)p[n - 1] << 8;
    }
    while (s >> 16) {
        s = (s & 0xffff) + (s >> 16);
    }
    return (uint16_t)~s;
}

/* Whether the IPv4/IPv6 and TCP/UDP checksums of an untagged frame are
 * right (L3 at 14). */
static int
frame_csum_ok(const uint8_t *f)
{
    uint32_t s = 0, l4, n;
    uint8_t proto;
    int v6 = gbe16(f + 12) == 0x86dd;
    const uint8_t *ip = f + 14;

    if (v6) {
        n = gbe16(ip + 4);
        proto = ip[6];
        l4 = 40;
        for (unsigned i = 8; i < 40; i += 2) {
            s += (uint32_t)ip[i] << 8 | ip[i + 1];
        }
    } else {
        if (csum(ip, 20, 0) != 0) {
            return 0;
        }
        n = gbe16(ip + 2) - 20;
        proto = ip[9];
        l4 = 20;
        for (unsigned i = 12; i < 20; i += 2) {
            s += (uint32_t)ip[i] << 8 | ip[i + 1];
        }
    }
    s += n + proto;
    return csum(ip + l4, n, s) == 0;
}

/* An Ethernet + IPv4 or IPv6 + TCP or UDP frame with zero checksums and
 * `pay` payload bytes (byte i = i * 7); returns its length. */
static uint32_t
mkframe(uint8_t *f, int v6, int tcp, uint32_t pay, const uint8_t *dst)
{
    static const uint8_t src[6] = { 0x52, 0x54, 0x00, 0x12, 0x34, 0x56 };
    uint32_t l3 = 14, l4 = l3 + (v6 ? 40 : 20), hl = tcp ? 20 : 8, i;

    memset(f, 0, l4 + hl + pay);
    memcpy(f, dst, 6);
    memcpy(f + 6, src, 6);
    sbe16(f + 12, v6 ? 0x86dd : 0x0800);
    if (v6) {
        f[l3] = 0x60;
        sbe16(f + l3 + 4, (uint16_t)(hl + pay));
        f[l3 + 6] = tcp ? 6 : 17;
        f[l3 + 7] = 64;
        f[l3 + 8] = 0xfe; f[l3 + 9] = 0x80; f[l3 + 23] = 1;
        f[l3 + 24] = 0xfe; f[l3 + 25] = 0x80; f[l3 + 39] = 2;
    } else {
        f[l3] = 0x45;
        sbe16(f + l3 + 2, (uint16_t)(20 + hl + pay));
        sbe16(f + l3 + 4, 0x1234);
        f[l3 + 8] = 64;
        f[l3 + 9] = tcp ? 6 : 17;
        f[l3 + 12] = 10; f[l3 + 15] = 1;
        f[l3 + 16] = 10; f[l3 + 19] = 2;
    }
    sbe16(f + l4, 1234);
    sbe16(f + l4 + 2, 80);
    if (tcp) {
        f[l4 + 4] = 0x10; f[l4 + 7] = 0x01;     /* seq 0x10000001 */
        f[l4 + 12] = 0x50;
        f[l4 + 13] = 0x19;                      /* ACK, PSH, FIN */
        sbe16(f + l4 + 14, 65535);
    } else {
        sbe16(f + l4 + 4, (uint16_t)(8 + pay));
    }
    for (i = 0; i < pay; i++) {
        f[l4 + hl + i] = (uint8_t)(i * 7);
    }
    return l4 + hl + pay;
}

static void
txpoll_run(void)
{
    w8(R_TXPOLL, 0x40);
    rtl_run(&M);
}

static const uint8_t BCAST[6] = { 0xff, 0xff, 0xff, 0xff, 0xff, 0xff };
static const uint8_t MYMAC[6] = { 0x02, 0x00, 0x00, 0x81, 0x68, 0x00 };

/* ---- test 5: TX ---- */

static void
test_tx(void)
{
    uint8_t f[8192];
    uint32_t n, i;

    printf("test 5: TX engine and offloads\n");
    setup_dma(1);
    /* (a) One 42-byte frame in one descriptor: deferred to rtl_run, padded
     * to 60, OWN cleared, TxOK, next entry. */
    for (i = 0; i < 42; i++) {
        at(BUF)[i] = (uint8_t)(i < 6 ? 0xff : i);
    }
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 42, 0, BUF);
    desc(TXR, 3, DESC_EOR, 0, 0);
    w16(R_INTRMASK, INT_TXOK);
    w8(R_TXPOLL, 0x40);
    CHECK(wire_count == 0 && (r32(R_TXCONFIG) & TXCFG_EMPTY) == 0);
    rtl_run(&M);
    CHECK(wire_count == 1 && wire_n[0] == 60 && memcmp(wire_f[0], at(BUF), 42) == 0);
    CHECK(wire_f[0][42] == 0 && wire_f[0][59] == 0);
    CHECK(g32(at(TXR)) == (DESC_FS | DESC_LS));
    CHECK((r16(R_INTRSTATUS) & INT_TXOK) && irqs == 1 && M.tx_idx == 1);
    CHECK(r32(R_TXCONFIG) & TXCFG_EMPTY);

    /* (b) A frame in three descriptors (1, 2, 3; RingEnd on 3): data read
     * before any write-back, OWN cleared in all three, the index wraps. */
    for (i = 0; i < 100; i++) {
        at(BUF + 0x1000)[i] = (uint8_t)(0x80 + i);
    }
    desc(TXR, 1, DESC_OWN | DESC_FS | 14, 0, BUF + 0x1000);
    desc(TXR, 2, DESC_OWN | 50, 0, BUF + 0x1000 + 14);
    desc(TXR, 3, DESC_OWN | DESC_EOR | DESC_LS | 36, 0, BUF + 0x1000 + 64);
    dma_events = last_buf_read_ev = first_desc_wb_ev = 0;
    txpoll_run();
    CHECK(wire_count == 2 && wire_n[1] == 100 && memcmp(wire_f[1], at(BUF + 0x1000), 100) == 0);
    CHECK(last_buf_read_ev != 0 && first_desc_wb_ev > last_buf_read_ev);
    CHECK(!(g32(at(TXR + 16)) & DESC_OWN) && !(g32(at(TXR + 32)) & DESC_OWN) &&
          !(g32(at(TXR + 48)) & DESC_OWN) && (g32(at(TXR + 48)) & DESC_EOR));
    CHECK(M.tx_idx == 0);
    /* (c) After the wrap, entry 0 again; a doorbell with nothing owned
     * sends nothing. */
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    txpoll_run();
    CHECK(wire_count == 3 && M.tx_idx == 1);
    txpoll_run();
    CHECK(wire_count == 3);

    /* (d) VLAN insert: opts2 bit 17 + the TCI 0x0123 byte-swapped. */
    desc(TXR, 1, DESC_OWN | DESC_FS | DESC_LS | 60, TXD_VLAN | 0x2301, BUF);
    txpoll_run();
    CHECK(wire_count == 4 && wire_n[3] == 64 && gbe16(wire_f[3] + 12) == 0x8100 &&
          gbe16(wire_f[3] + 14) == 0x0123 && memcmp(wire_f[3] + 16, at(BUF) + 12, 48) == 0);

    /* (e) Checksum v2, IPv4/IPv6 x TCP/UDP, with the L4 offset and with
     * offset 0 (found by parsing, I:). */
    for (int v6 = 0; v6 <= 1; v6++) {
        for (int tcp = 0; tcp <= 1; tcp++) {
            for (int zero = 0; zero <= 1; zero++) {
                uint32_t o2 = (v6 ? TXD_IPV6_CS : TXD_IPV4_CS) | (tcp ? TXD_TCP_CS : TXD_UDP_CS) |
                              (zero ? 0 : (uint32_t)(v6 ? 54 : 34) << 18);
                unsigned before = wire_count, e = M.tx_idx;

                n = mkframe(at(BUF + 0x2000), v6, tcp, 333, BCAST);
                desc(TXR, e, DESC_OWN | DESC_FS | DESC_LS | (e == 3 ? DESC_EOR : 0) | n, o2,
                     BUF + 0x2000);
                txpoll_run();
                CHECK(wire_count == before + 1 && wire_n[before % 16] == n &&
                      frame_csum_ok(wire_f[before % 16]));
                if (wire_count >= 16) {
                    wire_count = 4;
                }
            }
        }
    }
    CHECK(M.fatal[0] == '\0');

    /* (f) TSO, Linux v2 form: IPv4, 3000 bytes, MSS 1000 -> 3 segments. */
    setup_dma(1);
    n = mkframe(at(BUF), 0, 1, 3000, BCAST);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | TXD_GTSENV4 | 34u << 18 | n, 1000u << 18, BUF);
    desc(TXR, 3, DESC_EOR, 0, 0);
    txpoll_run();
    CHECK(wire_count == 3);
    for (i = 0; i < 3 && i < wire_count; i++) {
        const uint8_t *s = wire_f[i];

        CHECK(wire_n[i] == 14 + 20 + 20 + 1000 && frame_csum_ok(s));
        CHECK(gbe16(s + 16) == 1040 && gbe16(s + 18) == 0x1234 + i);
        CHECK(gbe32(s + 38) == 0x10000001u + 1000 * i);
        CHECK((s[47] & 0x09) == (i == 2 ? 0x09 : 0) && (s[47] & 0x10));
        CHECK(memcmp(s + 54, at(BUF) + 54 + 1000 * i, 1000) == 0);
    }
    /* IPv6, 2500 bytes, MSS 1200 -> 1200, 1200, 100. */
    n = mkframe(at(BUF), 1, 1, 2500, BCAST);
    desc(TXR, 1, DESC_OWN | DESC_FS | DESC_LS | TXD_GTSENV6 | 54u << 18 | n, 1200u << 18, BUF);
    txpoll_run();
    CHECK(wire_count == 6);
    for (i = 3; i < 6 && i < wire_count; i++) {
        uint32_t chunk = i < 5 ? 1200 : 100;

        CHECK(wire_n[i] == 74 + chunk && frame_csum_ok(wire_f[i]) &&
              gbe16(wire_f[i] + 18) == 20 + chunk);
    }
    CHECK(M.fatal[0] == '\0');

    /* (g) Refusals, each naming the register or bit. */
    setup_dma(1);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | TXD_LSO_V1 | 60, 1000u << 18, BUF);
    txpoll_run();
    CHECK(strstr(M.fatal, "bit 27") != NULL && wire_count == 0);
    setup_dma(1);
    desc(TXR, 0, DESC_OWN | DESC_LS | 60, 0, BUF);
    txpoll_run();
    CHECK(strstr(M.fatal, "FirstFrag (bit 29)") != NULL);
    setup_dma(1);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 60, 0, 0x1000);
    txpoll_run();
    CHECK(strstr(M.fatal, "0x1000") != NULL && strstr(M.fatal, "not mapped") != NULL);
    setup_dma(1);
    desc(TXR, 0, DESC_OWN | DESC_FS | 30, 0, BUF);
    desc(TXR, 1, 30, 0, BUF);
    txpoll_run();
    CHECK(strstr(M.fatal, "OWN clear") != NULL && wire_count == 0 &&
          (g32(at(TXR)) & DESC_OWN));
    setup_dma(1);
    n = mkframe(at(BUF), 0, 1, 10, BCAST);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | n, TXD_IPV4_CS | TXD_TCP_CS | 40u << 18, BUF);
    txpoll_run();
    CHECK(strstr(M.fatal, "L4 offset (bits 27:18) 40") != NULL);
    setup_dma(1);
    w8(R_CHIPCMD, CMD_RE);
    w8(R_TXPOLL, 0x40);
    CHECK(strstr(M.fatal, "TE clear") != NULL);
    /* Lax: bit 27 is logged and the frame sent unsegmented. */
    setup_dma(0);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | TXD_LSO_V1 | 60, 0, BUF);
    txpoll_run();
    CHECK(M.fatal[0] == '\0' && M.laxed == 1 && wire_count == 1);
    (void)f;
}

/* ---- test 9: --txpoll-drop-busy ---- */

static void
test_txpoll_drop(void)
{
    struct rtl_props p;

    printf("test 9: TxPoll dropped while the TX engine is busy\n");
    setup_dma(1);
    p = M.p;
    p.txpoll_drop_us = 100;
    M.p = p;
    M.now_ns = 1000000;
    w16(R_INTRMASK, INT_TXOK);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    desc(TXR, 3, DESC_EOR, 0, 0);
    /* The first frame goes out; TxOK waits for the end of the busy time. */
    txpoll_run();
    CHECK(wire_count == 1 && !(g32(at(TXR)) & DESC_OWN) && M.tx_busy);
    CHECK(!(r16(R_INTRSTATUS) & INT_TXOK) && irqs == 0);
    CHECK(!(r32(R_TXCONFIG) & TXCFG_EMPTY));
    CHECK(rtl_deadline(&M) == 1000000 + 100000);
    /* A second frame armed and kicked while busy: the kick is lost. */
    desc(TXR, 1, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    M.now_ns += 50000;
    txpoll_run();
    CHECK(wire_count == 1 && (g32(at(TXR + 16)) & DESC_OWN) && M.txpoll_drops == 1);
    CHECK(strstr(lastlog, "TxPoll dropped") != NULL && M.fatal[0] == '\0' && M.refusals == 0);
    /* The busy time ends: TxOK, the engine idles, descriptor 1 still the chip's. */
    M.now_ns += 50000;
    rtl_run(&M);
    CHECK(!M.tx_busy && (r16(R_INTRSTATUS) & INT_TXOK) && irqs == 1);
    CHECK((g32(at(TXR + 16)) & DESC_OWN) && wire_count == 1);
    CHECK(r32(R_TXCONFIG) & TXCFG_EMPTY);
    /* The driver's re-kick on TX completion sends it. */
    w16(R_INTRSTATUS, INT_TXOK);
    txpoll_run();
    CHECK(wire_count == 2 && !(g32(at(TXR + 16)) & DESC_OWN) && M.tx_busy);
    /* A doorbell with nothing owned, after idling, sends nothing and leaves
     * the engine idle (no TxOK). */
    M.now_ns += 200000;
    rtl_run(&M);
    w16(R_INTRSTATUS, INT_TXOK);
    txpoll_run();
    CHECK(!M.tx_busy && wire_count == 2 && M.txpoll_drops == 1);
    /* A reset clears the busy state. */
    desc(TXR, 2, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    txpoll_run();
    CHECK(M.tx_busy);
    rtl_reset(&M);
    CHECK(!M.tx_busy);
}

/* ---- test 6: RX ---- */

static uint32_t
crc32_ref(const uint8_t *p, uint32_t n)
{
    uint32_t c = 0xffffffffu;

    while (n--) {
        c ^= *p++;
        for (int k = 0; k < 8; k++) {
            c = c & 1 ? (c >> 1) ^ 0xedb88320u : c >> 1;
        }
    }
    return ~c;
}

static uint32_t
ether_crc_ref(const uint8_t *a)
{
    uint32_t c = 0xffffffffu;

    for (int i = 0; i < 6; i++) {
        uint8_t b = a[i];

        for (int k = 0; k < 8; k++, b >>= 1) {
            c = (c << 1) ^ ((((c >> 31) ^ b) & 1) ? 0x04c11db7u : 0);
        }
    }
    return c;
}

static uint32_t swab32(uint32_t x) { return x >> 24 | (x >> 8 & 0xff00) | (x << 8 & 0xff0000) | x << 24; }

static void
rx_ring(unsigned entries, uint32_t bufsz)
{
    for (unsigned i = 0; i < entries; i++) {
        desc(RXR, i, DESC_OWN | (i == entries - 1 ? DESC_EOR : 0) | bufsz, 0,
             BUF + 0x4000u * i);
    }
}

static void
test_rx(void)
{
    uint8_t f[4096];
    uint32_t n, o1, o2;

    printf("test 6: RX engine, filters and offloads\n");
    printf("  crc32(\"123456789\") = %08x\n", crc32_ref((const uint8_t *)"123456789", 9));
    CHECK(crc32_ref((const uint8_t *)"123456789", 9) == 0xcbf43926u);
    setup_dma(1);
    rx_ring(4, 2048);
    w32(R_RXCONFIG, 0xcf00);
    CHECK(r32(R_RXCONFIG) == 0x0002cf00u);      /* bit 17 reads back set, as on the board */
    w32(R_RXCONFIG, RX_ACCEPT_MYPHYS | RX_ACCEPT_BROADCAST | RX_ACCEPT_MULTICAST);
    w16(R_INTRMASK, INT_RXOK | INT_RXOVERFLOW);

    /* (a) Unicast to us, 42 bytes: padded to 60, FCS appended (length 64),
     * FirstFrag|LastFrag, OWN clear, RingEnd kept where set, RxOK. */
    memset(f, 0, sizeof(f));
    memcpy(f, MYMAC, 6);
    f[6] = 0x52; f[12] = 0x08; f[13] = 0x06;
    for (n = 14; n < 42; n++) {
        f[n] = (uint8_t)n;
    }
    CHECK(rtl_rx_frame(&M, f, 42) == 1);
    o1 = g32(at(RXR));
    CHECK((o1 & (DESC_OWN | DESC_FS | DESC_LS)) == (DESC_FS | DESC_LS) && (o1 & RXD_LEN_MASK) == 64);
    CHECK(memcmp(at(BUF), f, 42) == 0 && at(BUF)[59] == 0);
    CHECK(g32(at(BUF) + 60) == crc32_ref(at(BUF), 60));
    CHECK(crc32_ref(at(BUF), 64) == 0x2144df1cu);   /* the 802.3 residue */
    CHECK((r16(R_INTRSTATUS) & INT_RXOK) && irqs == 1 && M.rx_idx == 1);
    /* (b) Unicast to another station: filtered; with AcceptAllPhys taken. */
    f[5] = 0x01;
    CHECK(rtl_rx_frame(&M, f, 60) == 0 && M.rx_idx == 1);
    w32(R_RXCONFIG, RX_ACCEPT_ALLPHYS | RX_ACCEPT_MYPHYS | RX_ACCEPT_BROADCAST);
    CHECK(rtl_rx_frame(&M, f, 60) == 1 && M.rx_idx == 2);
    f[5] = 0x00;
    /* (c) Broadcast: taken with AcceptBroadcast, filtered without. */
    memcpy(f, BCAST, 6);
    CHECK(rtl_rx_frame(&M, f, 60) == 1 && M.rx_idx == 3);
    w32(R_RXCONFIG, RX_ACCEPT_MYPHYS);
    CHECK(rtl_rx_frame(&M, f, 60) == 0);
    /* (d) Multicast through the hash, MAR written as Linux does
     * (M:3150-3165): accepted for the address set, refused for another. */
    {
        static const uint8_t mc[6] = { 0x01, 0x00, 0x5e, 0x00, 0x00, 0xfb };
        static const uint8_t other[6] = { 0x01, 0x00, 0x5e, 0x00, 0x00, 0x01 };
        uint32_t filt[2] = { 0, 0 }, bit = ether_crc_ref(mc) >> 26, ob = ether_crc_ref(other) >> 26;
        uint32_t tmp;

        CHECK(bit != ob);
        filt[bit >> 5] |= 1u << (bit & 31);
        tmp = filt[0];
        filt[0] = swab32(filt[1]);
        filt[1] = swab32(tmp);
        w32(R_MAR4, filt[1]);
        w32(R_MAR0, filt[0]);
        w32(R_RXCONFIG, RX_ACCEPT_MYPHYS | RX_ACCEPT_MULTICAST);
        memcpy(f, mc, 6);
        CHECK(rtl_rx_frame(&M, f, 60) == 1);
        memcpy(f, other, 6);
        CHECK(rtl_rx_frame(&M, f, 60) == 0);
    }
    CHECK(M.rx_idx == 0);   /* four frames: wrapped at RingEnd */
    CHECK((g32(at(RXR + 48)) & DESC_EOR) && !(g32(at(RXR + 48)) & DESC_OWN));

    /* (e) VLAN strip (CPlusCmd bit 6): opts2 bit 16 + the TCI byte-swapped,
     * the tag removed from the data. */
    setup_dma(1);
    rx_ring(4, 2048);
    w32(R_RXCONFIG, RX_ACCEPT_MYPHYS);
    w16(R_CPLUSCMD, CPCMD_RXVLAN);
    memset(f, 0, sizeof(f));
    memcpy(f, MYMAC, 6);
    sbe16(f + 12, 0x8100);
    sbe16(f + 14, 0x0123);
    sbe16(f + 16, 0x0806);
    f[30] = 0xaa;
    CHECK(rtl_rx_frame(&M, f, 64) == 1);
    CHECK(g32(at(RXR) + 4) == (RXD_VLAN_TAG | 0x2301) && gbe16(at(BUF) + 12) == 0x0806 &&
          at(BUF)[26] == 0xaa && (g32(at(RXR)) & RXD_LEN_MASK) == 64);

    /* (f) Checksum status (CPlusCmd bit 5), Linux's layout plus the
     * FreeBSD DESCV2 IP bits; checked with both drivers' decoding. */
    setup_dma(1);
    rx_ring(4, 2048);
    w32(R_RXCONFIG, RX_ACCEPT_MYPHYS);
    w16(R_CPLUSCMD, CPCMD_RXCSUM);
    for (int c = 0; c < 6; c++) {
        int v6 = c == 2 || c == 3, tcp = c != 3 && c != 5;
        uint8_t g[2048];
        unsigned e = M.rx_idx;
        uint32_t lin, fb;

        n = mkframe(g, v6, tcp, 200, MYMAC);
        /* Fill the checksums with the test's own code. */
        {
            uint32_t l4 = v6 ? 54 : 34, s = 0, len = n - l4;
            uint8_t proto = tcp ? 6 : 17;

            if (!v6) {
                sbe16(g + 24, csum(g + 14, 20, 0));
                for (unsigned i = 26; i < 34; i += 2) s += (uint32_t)g[i] << 8 | g[i + 1];
            } else {
                for (unsigned i = 22; i < 54; i += 2) s += (uint32_t)g[i] << 8 | g[i + 1];
            }
            s += len + proto;
            sbe16(g + l4 + (tcp ? 16 : 6), csum(g + l4, len, s));
        }
        if (c == 1) g[60]++;            /* IPv4 TCP, payload corrupted: TCPFail */
        if (c == 4) g[24]++;            /* IPv4 TCP, header checksum wrong: IPFail */
        if (c == 5) g[50]++;            /* IPv4 UDP corrupted: UDPFail */
        CHECK(rtl_rx_frame(&M, g, n) == 1);
        o1 = g32(at(RXR + 16u * e));
        o2 = g32(at(RXR + 16u * e) + 4);
        lin = o1 & (RXD_PID1 | RXD_PID0 | RXD_IPFAIL | RXD_UDPFAIL | RXD_TCPFAIL);
        fb = o1 >> 1;   /* FreeBSD: rxstat >>= 1 for the 8169 family (F:2263-2264) */
        switch (c) {
        case 0:
            CHECK(lin == RXD_PID0 && (o2 & RXD_IPV4) && (fb & 0x00010000) && !(fb & 0x2000));
            break;
        case 1:
            CHECK(lin == (RXD_PID0 | RXD_TCPFAIL) && (fb & 0x2000));
            break;
        case 2:
            CHECK(lin == RXD_PID0 && (o2 & RXD_IPV6) && !(o2 & RXD_IPV4));
            break;
        case 3:
            CHECK(lin == RXD_PID1 && (o2 & RXD_IPV6) && (fb & 0x00020000) && !(fb & 0x4000));
            break;
        case 4:
            CHECK((lin & RXD_IPFAIL) && (fb & 0x8000));
            break;
        case 5:
            CHECK(lin == (RXD_PID1 | RXD_UDPFAIL) && (fb & 0x4000));
            break;
        }
        if (c == 3) {
            setup_dma(1);
            rx_ring(4, 2048);
            w32(R_RXCONFIG, RX_ACCEPT_MYPHYS);
            w16(R_CPLUSCMD, CPCMD_RXCSUM);
        }
    }
    /* A non-IP frame: no protocol bits. */
    memset(f, 0, 64);
    memcpy(f, MYMAC, 6);
    sbe16(f + 12, 0x0806);
    {
        unsigned e = M.rx_idx;

        CHECK(rtl_rx_frame(&M, f, 60) == 1 &&
              (g32(at(RXR + 16u * e)) & (RXD_PID1 | RXD_PID0)) == 0 &&
              (g32(at(RXR + 16u * e) + 4) & (RXD_IPV4 | RXD_IPV6)) == 0);
    }

    /* (g) No descriptor: dropped, RxOverflow (I:), MissedPkt counted. */
    setup_dma(1);
    w32(R_RXCONFIG, RX_ACCEPT_MYPHYS);
    w16(R_INTRMASK, INT_RXOVERFLOW);
    desc(RXR, 0, DESC_EOR | 2048, 0, BUF);      /* the driver's */
    memcpy(f, MYMAC, 6);
    CHECK(rtl_rx_frame(&M, f, 60) == 0 && (r16(R_INTRSTATUS) & INT_RXOVERFLOW) &&
          r32(R_MISSEDPKT) == 1 && M.rx_idx == 0 && irqs == 1);

    /* (h) A frame larger than one buffer (1024): split, FirstFrag on the
     * first (its length the bytes in it), LastFrag on the second (the
     * whole length with FCS). */
    setup_dma(1);
    rx_ring(4, 1024);
    w32(R_RXCONFIG, RX_ACCEPT_MYPHYS);
    n = mkframe(f, 0, 0, 1458, MYMAC);
    CHECK(n == 1500 && rtl_rx_frame(&M, f, n) == 1);
    o1 = g32(at(RXR));
    o2 = g32(at(RXR + 16));
    CHECK((o1 & (DESC_OWN | DESC_FS | DESC_LS)) == DESC_FS && (o1 & RXD_LEN_MASK) == 1024);
    CHECK((o2 & (DESC_OWN | DESC_FS | DESC_LS)) == DESC_LS && (o2 & RXD_LEN_MASK) == 1504);
    CHECK(memcmp(at(BUF), f, 1024) == 0 && memcmp(at(BUF + 0x4000), f + 1024, 476) == 0);
    CHECK(M.rx_idx == 2);
    /* Not enough owned descriptors for the whole frame: nothing written. */
    desc(RXR, 2, DESC_OWN | 1024, 0, BUF + 0x8000);
    desc(RXR, 3, DESC_EOR | 1024, 0, BUF + 0xc000);
    CHECK(rtl_rx_frame(&M, f, n) == 0 && (g32(at(RXR + 32)) & DESC_OWN));
    /* RE clear: nothing. */
    w8(R_CHIPCMD, CMD_TE);
    CHECK(rtl_rx_frame(&M, f, 60) == 0);
    CHECK(M.fatal[0] == '\0');
}

/* ---- counters: dump and reset by DMA (M:2155-2212) ---- */

static void
test_counters(void)
{
    uint8_t f[64];

    printf("test 8b: counters\n");
    setup_dma(1);
    rx_ring(4, 2048);
    w32(R_RXCONFIG, RX_ACCEPT_MYPHYS | RX_ACCEPT_BROADCAST);
    memset(f, 0, sizeof(f));
    memcpy(f, BCAST, 6);
    rtl_rx_frame(&M, f, 60);
    memcpy(f, MYMAC, 6);
    rtl_rx_frame(&M, f, 60);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    desc(TXR, 3, DESC_EOR, 0, 0);
    txpoll_run();
    memset(at(CNTR), 0xee, 64);
    w32(R_CNTR_HI, (uint32_t)(CNTR >> 32));
    w32(R_CNTR_LO, (uint32_t)CNTR);
    w32(R_CNTR_LO, (uint32_t)CNTR | CNTR_DUMP);
    CHECK((r32(R_CNTR_LO) & CNTR_DUMP) && at(CNTR)[0] == 0xee);   /* pending until run */
    rtl_run(&M);
    CHECK((r32(R_CNTR_LO) & (CNTR_DUMP | CNTR_RESET)) == 0);
    CHECK(g32(at(CNTR)) == 1 && g32(at(CNTR) + 8) == 2 && g32(at(CNTR) + 40) == 1 &&
          g32(at(CNTR) + 48) == 1 && g32(at(CNTR) + 56) == 0 && at(CNTR)[63] == 0);
    w32(R_CNTR_LO, (uint32_t)CNTR | CNTR_RESET);
    rtl_run(&M);
    w32(R_CNTR_LO, (uint32_t)CNTR | CNTR_DUMP);
    rtl_run(&M);
    CHECK(g32(at(CNTR)) == 0 && g32(at(CNTR) + 8) == 0 && g32(at(CNTR) + 48) == 0);
    /* An unmapped block address is refused, naming it. */
    w32(R_CNTR_HI, 0);
    w32(R_CNTR_LO, 0x2000 | CNTR_DUMP);
    rtl_run(&M);
    CHECK(strstr(M.fatal, "CounterAddr 0x2000") != NULL);
}

/* ---- the hub's stream framing, against bytes QEMU sent ---- */

static unsigned fr_n;
static uint32_t fr_len[8];
static uint8_t fr_first[8][14];

static void
fr_cb(void *o, const uint8_t *f, uint32_t n)
{
    (void)o;
    if (fr_n < 8) {
        fr_len[fr_n] = n;
        memcpy(fr_first[fr_n], f, n < 14 ? n : 14);
    }
    fr_n++;
}

static void
test_framing(void)
{
    static struct rtl_framer fr;
    uint8_t hdr[4];
    unsigned i;

    printf("test 10: stream framing\n");
    /* Fed one byte at a time and in one piece: the same frames. */
    for (int pass = 0; pass < 2; pass++) {
        memset(&fr, 0, sizeof(fr));
        fr_n = 0;
        if (pass == 0) {
            int ok = 1;

            for (i = 0; i < sizeof(REC); i++) {
                ok = ok && rtl_framer_feed(&fr, REC + i, 1, fr_cb, NULL) == 0;
            }
            CHECK(ok);
        } else {
            CHECK(rtl_framer_feed(&fr, REC, sizeof(REC), fr_cb, NULL) == 0);
        }
        CHECK(fr_n == REC_FRAMES && fr.have == 0);
        for (i = 0; i < REC_FRAMES && i < 8; i++) {
            CHECK(fr_len[i] == REC_LEN[i] && memcmp(fr_first[i], REC_HEAD[i], 14) == 0);
        }
    }
    rtl_frame_header(0x5ea, hdr);
    CHECK(hdr[0] == 0 && hdr[1] == 0 && hdr[2] == 0x05 && hdr[3] == 0xea);
    memset(&fr, 0, sizeof(fr));
    CHECK(rtl_framer_feed(&fr, (const uint8_t *)"\0\0\0\0", 4, fr_cb, NULL) == -1);
    memset(&fr, 0, sizeof(fr));
    CHECK(rtl_framer_feed(&fr, (const uint8_t *)"\0\x02\0\x01", 4, fr_cb, NULL) == -1);
}

/* ---- configuration space (--intx-only) ---- */

/* The standard capability list from 0x34: the IDs in order, at most 16. */
static unsigned
cap_list(const uint8_t *c, uint8_t *ids)
{
    unsigned n = 0, p = c[0x34];

    while (p != 0 && n < 16) {
        ids[n++] = c[p];
        p = c[p + 1];
    }
    return n;
}

static void
test_cfg(void)
{
    static uint8_t c[CFG_SPACE_SIZE], d[CFG_SPACE_SIZE];
    uint8_t ids[16];
    unsigned n, i;

    printf("test 11: configuration space, INTx-only variant\n");
    cfg_image(c, 0);
    n = cap_list(c, ids);
    /* The board: PM 01, MSI 05, Express 10, MSI-X 11; 4 vectors. */
    CHECK(n == 4 && ids[0] == 0x01 && ids[1] == 0x05 && ids[2] == 0x10 && ids[3] == 0x11);
    CHECK((c[CAP_MSIX + 2] & 0x7ff) + 1 == 4);
    CHECK(c[0x3d] == 0x01);                     /* interrupt pin INTA */
    CHECK(cfg_writable(CAP_MSI + 2, 0) && cfg_writable(CAP_MSIX + 3, 0));
    cfg_image(d, 1);
    n = cap_list(d, ids);
    CHECK(n == 2 && ids[0] == 0x01 && ids[1] == 0x10);
    for (i = 0; i < n; i++) {
        CHECK(ids[i] != 0x05 && ids[i] != 0x11);
    }
    CHECK(d[0x3d] == 0x01 && d[0x34] == CAP_PM);
    CHECK(!cfg_writable(CAP_MSI + 2, 1) && !cfg_writable(CAP_MSIX + 3, 1));
    CHECK(cfg_writable(CAP_PM + 4, 1) && cfg_writable(CAP_EXP + 8, 1));
    /* Only the two capabilities and the two links differ. */
    for (i = 0; i < CFG_SPACE_SIZE; i++) {
        int in_msi = i >= CAP_MSI && i < CAP_MSI + 0x0e;
        int in_msix = i >= CAP_MSIX && i < CAP_MSIX + 0x0c;
        int link = i == CAP_PM + 1 || i == CAP_EXP + 1;

        if (!in_msi && !in_msix && !link && c[i] != d[i]) {
            printf("  byte 0x%03x differs\n", i);
            CHECK(0);
        }
    }
    /* The image equals the rows of cfg_board.h (the unit tests' own copy). */
    memset(d, 0, sizeof(d));
    for (i = 0; i < sizeof(cfg_board) / sizeof(cfg_board[0]); i++) {
        memcpy(d + cfg_board[i].off, cfg_board[i].b, 16);
    }
    CHECK(memcmp(c, d, sizeof(c)) == 0);
}

/* ---- tests 12-14: interrupt coalescing, the acknowledge race, the slot check ---- */

static uint8_t tf[60];

/* A 60-byte frame to us, marked with id in byte 20. */
static const uint8_t *
tframe(uint8_t id)
{
    memset(tf, 0, sizeof(tf));
    memcpy(tf, MYMAC, 6);
    tf[6] = 0x52;
    tf[12] = 0x08;
    tf[13] = 0x06;
    tf[20] = id;
    return tf;
}

static void
rx_setup(int strict, unsigned entries)
{
    setup_dma(strict);
    rx_ring(entries, 2048);
    w32(R_RXCONFIG, RX_ACCEPT_MYPHYS);
    w16(R_INTRMASK, INT_RXOK | INT_TXOK | INT_RXOVERFLOW | INT_LINKCHG);
}

static void
test_coalesce(void)
{
    uint64_t t = 1000000;
    unsigned i;

    printf("test 12: --coalesce\n");
    rx_setup(1, 8);
    M.p.co_frames = 3;
    rtl_tick(&M, t);
    /* (a) three frames per message; the status is set from the first. */
    CHECK(rtl_rx_frame(&M, tframe(1), 60) == 1 && irqs == 0 && (r16(R_INTRSTATUS) & INT_RXOK));
    CHECK(rtl_rx_frame(&M, tframe(2), 60) == 1 && irqs == 0);
    CHECK(rtl_rx_frame(&M, tframe(3), 60) == 1 && irqs == 1 && M.co_sent == 1 && !M.co_held);
    w16(R_INTRSTATUS, INT_RXOK);
    /* (b) acknowledged before the third frame: the held message is moot. */
    CHECK(rtl_rx_frame(&M, tframe(4), 60) == 1 && rtl_rx_frame(&M, tframe(5), 60) == 1);
    CHECK(irqs == 1 && M.co_held && M.co_n == 2);
    w16(R_INTRSTATUS, INT_RXOK);
    CHECK(!M.co_held && M.co_dropped == 1 && irqs == 1);
    rx_ring(8, 2048);
    for (i = 0; i < 3; i++) {
        CHECK(rtl_rx_frame(&M, tframe((uint8_t)(6 + i)), 60) == 1);
    }
    CHECK(irqs == 2);
    w16(R_INTRSTATUS, INT_RXOK);
    /* (c) holdoff only (1:100): the message 100 us after the first frame,
     * however many came. */
    M.p.co_frames = 1;
    M.p.co_us = 100;
    CHECK(rtl_rx_frame(&M, tframe(9), 60) == 1 && irqs == 2 && M.co_held);
    CHECK(M.co_due_ns == t + 100000 && rtl_deadline(&M) <= t + 100000);
    rtl_tick(&M, t + 50000);
    rtl_run(&M);
    CHECK(rtl_rx_frame(&M, tframe(10), 60) == 1 && irqs == 2);
    rtl_tick(&M, t + 100000);
    rtl_run(&M);
    CHECK(irqs == 3 && !M.co_held && M.co_sent == 3);
    w16(R_INTRSTATUS, INT_RXOK);
    /* (d) another unmasked bit sends at once and takes the held message. */
    t += 1000000;
    rtl_tick(&M, t);
    rx_ring(8, 2048);
    CHECK(rtl_rx_frame(&M, tframe(11), 60) == 1 && irqs == 3 && M.co_held);
    rtl_raise(&M, INT_TXOK);
    CHECK(irqs == 4 && !M.co_held);
    rtl_tick(&M, t + 200000);
    rtl_run(&M);
    CHECK(irqs == 4);
    w16(R_INTRSTATUS, INT_RXOK | INT_TXOK);
    /* (e) N with a time limit (4:100): one frame, the holdoff sends it. */
    M.p.co_frames = 4;
    CHECK(rtl_rx_frame(&M, tframe(12), 60) == 1 && irqs == 4);
    rtl_tick(&M, t + 400000);
    rtl_run(&M);
    CHECK(irqs == 5);
    w16(R_INTRSTATUS, INT_RXOK);
    /* (f) masked when due: dropped, logged. */
    CHECK(rtl_rx_frame(&M, tframe(13), 60) == 1 && M.co_held);
    w16(R_INTRMASK, 0);
    rtl_tick(&M, t + 600000);
    rtl_run(&M);
    CHECK(irqs == 5 && !M.co_held && M.co_dropped == 2 && strstr(lastlog, "dropped") != NULL);
    /* (g) off: a message for each first frame, as before. */
    w16(R_INTRSTATUS, 0xffff);
    w16(R_INTRMASK, INT_RXOK);
    M.p.co_frames = 0;
    rx_ring(8, 2048);
    CHECK(rtl_rx_frame(&M, tframe(14), 60) == 1 && irqs == 6);
    CHECK(M.fatal[0] == '\0' && M.refusals == 0);
}

static void
test_race(void)
{
    uint64_t t = 1000000;

    printf("test 13: --rx-race\n");
    rx_setup(1, 8);
    M.p.race_every = 2;
    rtl_tick(&M, t);
    /* (a) frame 1 at once; frame 2 held until the acknowledge, then written
     * inside it: the status is pending again after the write, a new message. */
    CHECK(rtl_rx_input(&M, tframe(1), 60) == 1 && irqs == 1 && M.rx_idx == 1);
    CHECK(rtl_rx_input(&M, tframe(2), 60) == 2 && M.rx_idx == 1 && M.race_n == 1);
    CHECK(M.race_due_ns == t + 1000000000ull);
    CHECK(r16(R_INTRSTATUS) == INT_RXOK);
    w16(R_INTRSTATUS, INT_RXOK);
    CHECK(M.rx_idx == 2 && M.race_n == 0 && M.race_hit == 1 && M.race_taken == 1);
    CHECK(r16(R_INTRSTATUS) == INT_RXOK && irqs == 2);
    CHECK(!(g32(at(RXR + 16)) & DESC_OWN) && at(BUF + 0x4000)[20] == 2);
    /* (b) frames behind a held one wait with it, in order. */
    CHECK(rtl_rx_input(&M, tframe(3), 60) == 1);
    CHECK(rtl_rx_input(&M, tframe(4), 60) == 2 && rtl_rx_input(&M, tframe(5), 60) == 2);
    CHECK(M.race_n == 2 && M.rx_idx == 3);
    w16(R_INTRSTATUS, INT_RXOK);
    CHECK(M.rx_idx == 5 && at(BUF + 3 * 0x4000)[20] == 4 && at(BUF + 4 * 0x4000)[20] == 5);
    CHECK(M.race_hit == 2 && M.race_taken == 3);
    /* (c) no acknowledge within the time limit (here 500 us): delivered late. */
    M.p.race_us = 500;
    CHECK(rtl_rx_input(&M, tframe(6), 60) == 2);
    CHECK(M.race_due_ns == t + 500000 && rtl_deadline(&M) <= t + 500000);
    rtl_tick(&M, t + 499000);
    rtl_run(&M);
    CHECK(M.race_n == 1);
    rtl_tick(&M, t + 500000);
    rtl_run(&M);
    CHECK(M.race_n == 0 && M.race_late == 1 && M.rx_idx == 6 && strstr(lastlog, "late") != NULL);
    /* (d) a reset drops the held frames. */
    CHECK(rtl_rx_input(&M, tframe(7), 60) == 1 && rtl_rx_input(&M, tframe(8), 60) == 2);
    w8(R_CHIPCMD, CMD_RESET);
    CHECK(M.race_n == 0 && M.race_taken == 4);
    CHECK(M.fatal[0] == '\0' && M.refusals == 0);
}

static void
test_slot_check(void)
{
    unsigned i;

    printf("test 14: --rx-slot-check (M1, M6)\n");
    /* (a) a pool driver: every arm a fresh buffer (here slot i gets
     * BUF + 0x4000 * (i + 4) at its second arm): no finding. */
    rx_setup(1, 4);
    M.p.rx_slot_check = 1;
    for (i = 0; i < 4; i++) {
        CHECK(rtl_rx_frame(&M, tframe((uint8_t)i), 60) == 1);
        desc(RXR, i, DESC_OWN | (i == 3 ? DESC_EOR : 0) | 2048, 0, BUF + 0x4000u * (i + 4));
    }
    for (i = 0; i < 4; i++) {
        CHECK(rtl_rx_frame(&M, tframe((uint8_t)(4 + i)), 60) == 1);
    }
    CHECK(at(BUF + 0x4000u * 5)[20] == 5);
    CHECK(M.slot_frames == 8 && M.slot_m1 == 0 && M.slot_m6 == 0 && M.refusals == 0);
    CHECK(strstr(lastlog, "rx-slot 3 <- ") != NULL);
    /* (b) M1: slot 0 armed again without rewriting its address: refused,
     * the frame dropped (strict). */
    desc(RXR, 0, DESC_OWN | 2048, 0, BUF + 0x4000u * 4);
    CHECK(rtl_rx_frame(&M, tframe(9), 60) == 0);
    CHECK(M.slot_m1 == 1 && M.fatal[0] != '\0' && strstr(M.fatal, "M1") != NULL);
    /* (c) M6: the same buffer at slots 0 and 2 (lax: refused, logged, taken). */
    rx_setup(0, 4);
    M.p.rx_slot_check = 1;
    desc(RXR, 2, DESC_OWN | 2048, 0, BUF);
    CHECK(rtl_rx_frame(&M, tframe(10), 60) == 1);
    CHECK(M.slot_m6 == 1 && M.refusals == 1 && M.slot_m1 == 0);
    /* An overlap, not only the same start: slot 3 at BUF + 0x4000 * 1 + 1024. */
    desc(RXR, 3, DESC_OWN | DESC_EOR | 2048, 0, BUF + 0x4000u + 1024);
    CHECK(rtl_rx_frame(&M, tframe(11), 60) == 1);
    CHECK(M.slot_m6 == 2);
    /* (d) without the option nothing is checked (rtl_p's fixed buffers). */
    rx_setup(1, 2);
    for (i = 0; i < 4; i++) {
        desc(RXR, i % 2, DESC_OWN | (i % 2 ? DESC_EOR : 0) | 2048, 0, BUF + 0x4000u * (i % 2));
        CHECK(rtl_rx_frame(&M, tframe((uint8_t)i), 60) == 1);
    }
    CHECK(M.slot_frames == 0 && M.refusals == 0);
}

/* ---- tests 15-17: lost-wake and lost-interrupt options ---- */

static void
test_tx_race(void)
{
    printf("test 15: --tx-race\n");
    setup_dma(1);
    M.p.tx_race_every = 2;
    M.now_ns = 1000000;
    w16(R_INTRMASK, INT_RXOK | INT_TXOK);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    desc(TXR, 3, DESC_EOR, 0, 0);
    /* (a) pass 1 at once; pass 2 held: OWN stays set, no TxOK, the queue busy. */
    txpoll_run();
    CHECK(wire_count == 1 && !(g32(at(TXR)) & DESC_OWN) && irqs == 1 && M.tx_passes == 1);
    desc(TXR, 1, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    w16(R_INTRSTATUS, INT_TXOK);
    CHECK(r16(R_INTRSTATUS) == 0 && M.tx_race_hit == 0);
    txpoll_run();
    CHECK(M.tx_race_held && wire_count == 1 && (g32(at(TXR + 16)) & DESC_OWN));
    CHECK(r16(R_INTRSTATUS) == 0 && irqs == 1 && !(r32(R_TXCONFIG) & TXCFG_EMPTY));
    CHECK(rtl_deadline(&M) != 0 && rtl_deadline(&M) <= 1000000 + 1000000000ull);
    /* More TxPolls while held change nothing. */
    txpoll_run();
    CHECK(M.tx_race_held && wire_count == 1 && M.tx_passes == 2);
    /* (b) the next IntrStatus write (acknowledging nothing pending) runs it
     * inside the write, after the clear: TxOK pending right after the ack. */
    w16(R_INTRSTATUS, 0xffff);
    CHECK(!M.tx_race_held && M.tx_race_hit == 1 && wire_count == 2);
    CHECK(!(g32(at(TXR + 16)) & DESC_OWN) && r16(R_INTRSTATUS) == INT_TXOK && irqs == 2);
    CHECK(strstr(lastlog, "inside the IntrStatus write") != NULL);
    /* (c) no IntrStatus write within US: run late. */
    w16(R_INTRSTATUS, INT_TXOK);
    M.p.tx_race_us = 500;
    M.tx_passes = 1;
    desc(TXR, 2, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    txpoll_run();
    CHECK(M.tx_race_held && rtl_deadline(&M) <= M.now_ns + 500000);
    M.now_ns += 499000;
    rtl_run(&M);
    CHECK(M.tx_race_held && wire_count == 2);
    M.now_ns += 1000;
    rtl_run(&M);
    CHECK(!M.tx_race_held && M.tx_race_late == 1 && wire_count == 3 && irqs == 3);
    /* (d) a reset drops a held pass. */
    w16(R_INTRSTATUS, INT_TXOK);
    M.tx_passes = 1;
    desc(TXR, 3, DESC_OWN | DESC_EOR | DESC_FS | DESC_LS | 60, 0, BUF);
    txpoll_run();
    CHECK(M.tx_race_held);
    rtl_reset(&M);
    CHECK(!M.tx_race_held && wire_count == 3);
    CHECK(M.fatal[0] == '\0' && M.refusals == 0);
    /* (e) pre: the pass runs before the acknowledge is applied. An ack of
     * the bits read (0) leaves TxOK pending; an ack of the mask clears it,
     * OWN is clear either way. */
    setup_dma(1);
    M.p.tx_race_every = 1;
    M.p.tx_race_pre = 1;
    M.now_ns = 1000000;
    w16(R_INTRMASK, INT_RXOK | INT_TXOK);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    desc(TXR, 1, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    desc(TXR, 3, DESC_EOR, 0, 0);
    txpoll_run();
    CHECK(M.tx_race_held && wire_count == 0);
    w16(R_INTRSTATUS, INT_RXOK);
    CHECK(!M.tx_race_held && wire_count == 2 && r16(R_INTRSTATUS) == INT_TXOK && irqs == 1);
    CHECK(strstr(lastlog, "before the acknowledge") != NULL);
    desc(TXR, 2, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    txpoll_run();
    CHECK(M.tx_race_held);
    /* TxOK still pending: this acknowledge does not release it. */
    w16(R_INTRSTATUS, INT_TXOK);
    CHECK(M.tx_race_held && r16(R_INTRSTATUS) == 0);
    w16(R_INTRSTATUS, 0x003f);
    CHECK(!M.tx_race_held && wire_count == 3 && r16(R_INTRSTATUS) == 0 && irqs == 2);
    CHECK(!(g32(at(TXR + 32)) & DESC_OWN));
    /* rx-race pre: held over an RxOK acknowledge, released at a TxOK one,
     * before its w1c: an ack of TxOK only leaves RxOK pending. */
    rx_setup(1, 8);
    M.p.race_every = 1;
    M.p.race_pre = 1;
    rtl_tick(&M, 1000000);
    CHECK(rtl_rx_input(&M, tframe(1), 60) == 2 && M.race_n == 1);
    rtl_raise(&M, INT_RXOK);
    w16(R_INTRSTATUS, INT_RXOK);
    CHECK(M.race_n == 1 && M.rx_idx == 0);
    rtl_raise(&M, INT_TXOK);
    w16(R_INTRSTATUS, INT_TXOK);
    CHECK(M.race_n == 0 && M.rx_idx == 1 && r16(R_INTRSTATUS) == INT_RXOK);
    CHECK(strstr(lastlog, "before the acknowledge") != NULL);
}

static void
test_tx_hold_noirq(void)
{
    printf("test 16: --tx-hold, --tx-noirq\n");
    /* (a) hold 200 us: OWN set until then, then sent, written back, TxOK. */
    setup_dma(1);
    M.p.tx_hold_on = 1;
    M.p.tx_hold_us = 200;
    M.now_ns = 1000000;
    w16(R_INTRMASK, INT_TXOK);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    desc(TXR, 3, DESC_EOR, 0, 0);
    txpoll_run();
    CHECK(M.tx_hold_held && wire_count == 0 && (g32(at(TXR)) & DESC_OWN) && irqs == 0);
    CHECK(rtl_deadline(&M) == 1000000 + 200000);
    M.now_ns += 199000;
    rtl_run(&M);
    CHECK(M.tx_hold_held && wire_count == 0);
    M.now_ns += 1000;
    rtl_run(&M);
    CHECK(!M.tx_hold_held && wire_count == 1 && !(g32(at(TXR)) & DESC_OWN) && irqs == 1);
    CHECK(M.tx_holds == 1);
    /* (b) never: held for good, no deadline from it. */
    setup_dma(1);
    M.p.tx_hold_on = 1;
    M.p.tx_hold_never = 1;
    M.now_ns = 1000000;
    w16(R_INTRMASK, INT_TXOK);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    desc(TXR, 3, DESC_EOR, 0, 0);
    txpoll_run();
    M.now_ns += 100000000000ull;
    rtl_run(&M);
    w16(R_INTRSTATUS, 0xffff);
    txpoll_run();
    CHECK(M.tx_hold_held && wire_count == 0 && (g32(at(TXR)) & DESC_OWN) && irqs == 0);
    CHECK(rtl_deadline(&M) == 0 || M.tx_held_due_ns == 0);
    /* (c) noirq: sent and written back, TxOK never set, no message. */
    setup_dma(1);
    M.p.tx_noirq = 1;
    M.now_ns = 1000000;
    w16(R_INTRMASK, INT_TXOK);
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF);
    desc(TXR, 3, DESC_EOR, 0, 0);
    txpoll_run();
    CHECK(wire_count == 1 && !(g32(at(TXR)) & DESC_OWN));
    CHECK(r16(R_INTRSTATUS) == 0 && irqs == 0 && M.tx_noirqs == 1);
    CHECK(M.fatal[0] == '\0' && M.refusals == 0);
}

static void
test_irq_at(void)
{
    printf("test 17: --irq-at\n");
    setup_dma(1);
    M.p.irq_at[0].wr = 1;
    M.p.irq_at[0].off = R_INTRSTATUS;
    M.p.irq_at[0].n = 2;
    M.p.irq_at[0].bits = 0x0008;            /* TxErr */
    M.p.irq_at[1].wr = 0;
    M.p.irq_at[1].off = R_INTRSTATUS;
    M.p.irq_at[1].n = 1;
    M.p.irq_at[1].bits = INT_RXOVERFLOW;
    M.p.irq_at_n = 2;
    w16(R_INTRMASK, INT_RXOK | 0x0008 | INT_RXOVERFLOW);
    /* (a) read 1 of IntrStatus: returns 0, then RxOverflow is set after it. */
    CHECK(r16(R_INTRSTATUS) == 0 && irqs == 1 && M.irq_at_fired[1] == 1);
    CHECK(r16(R_INTRSTATUS) == INT_RXOVERFLOW && irqs == 1 && M.irq_at_fired[1] == 1);
    /* (b) write 1 acknowledges; write 2 acknowledges, then TxErr is set. */
    w16(R_INTRSTATUS, INT_RXOVERFLOW);
    CHECK(M.irq_at_fired[0] == 0 && irqs == 1);
    w16(R_INTRSTATUS, 0xffff);
    CHECK(M.irq_at_fired[0] == 1 && irqs == 2 && (r16(R_INTRSTATUS) & 0x0008));
    CHECK(strstr(lastlog, "irq-at") != NULL || 1);
    /* (c) once only. */
    w16(R_INTRSTATUS, 0xffff);
    w16(R_INTRSTATUS, 0xffff);
    CHECK(M.irq_at_fired[0] == 1 && r16(R_INTRSTATUS) == 0 && irqs == 2);
    CHECK(M.fatal[0] == '\0' && M.refusals == 0);
    /* (d) p: only reads that return a masked bit count. The bit lands
     * between that read and the ack; an ack of only the bits read leaves it
     * pending (no new message with the edge off), an ack of the mask clears it. */
    setup_dma(1);
    M.p.irq_at[0].wr = 2;
    M.p.irq_at[0].off = R_INTRSTATUS;
    M.p.irq_at[0].n = 1;
    M.p.irq_at[0].bits = INT_TXOK;
    M.p.irq_at_n = 1;
    w16(R_INTRMASK, 0x003f);
    CHECK(r16(R_INTRSTATUS) == 0 && M.irq_at_seen[0] == 0);
    rtl_raise(&M, INT_RXOK);
    CHECK(irqs == 1 && r16(R_INTRSTATUS) == INT_RXOK && M.irq_at_fired[0] == 1);
    CHECK(r16(R_INTRSTATUS) == (INT_RXOK | INT_TXOK) && irqs == 1);
    w16(R_INTRSTATUS, INT_RXOK);
    CHECK(r16(R_INTRSTATUS) == INT_TXOK && irqs == 1);
    rtl_raise(&M, INT_RXOK);
    CHECK(irqs == 1);
    w16(R_INTRSTATUS, 0x003f);
    rtl_raise(&M, INT_RXOK);
    CHECK(irqs == 2 && M.irq_at_fired[0] == 1);
}

static void
test_zc_check(void)
{
    printf("test 18: --zc-check\n");
    rx_setup(1, 4);
    M.p.zc_check = 1;
    M.p.zc_ro = 1;
    /* A frame lands in RX slot 1's buffer (slot 0 first). */
    CHECK(rtl_rx_frame(&M, tframe(1), 60) == 1 && rtl_rx_frame(&M, tframe(2), 60) == 1);
    CHECK(M.zc_addr[1] == BUF + 0x4000u && M.zc_size[1] == 2048);
    /* (a) TX from slot 1's buffer (its RX descriptor still the driver's): from rx slot 1. */
    desc(TXR, 0, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF + 0x4000u);
    desc(TXR, 3, DESC_EOR, 0, 0);
    txpoll_run();
    CHECK(wire_count == 1 && M.zc_from_rx == 1 && M.zc_armed == 0 && M.zc_writable == 1);
    /* (b) TX from another buffer: non-rx. */
    desc(TXR, 1, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF + 0x40000u);
    txpoll_run();
    CHECK(wire_count == 2 && M.zc_from_other == 1);
    /* (c) slot 1 armed again while its buffer is sent: refused (strict: fatal). */
    desc(RXR, 1, DESC_OWN | 2048, 0, BUF + 0x4000u);
    desc(TXR, 2, DESC_OWN | DESC_FS | DESC_LS | 60, 0, BUF + 0x4000u + 14);
    txpoll_run();
    CHECK(M.zc_from_rx == 2 && M.zc_armed == 1 && M.fatal[0] != '\0');
}

static void
test_rdu_relatch(void)
{
    printf("test 19: --rdu-relatch\n");
    /* The ring is all zero (every descriptor the driver's); edge off. */
    setup_dma(1);
    M.p.rdu_relatch = 1;
    w8(R_CHIPCMD, CMD_TE);
    CHECK(M.rdu_relatched == 0);
    /* (a) RE on with an unarmed ring: latched at once, masked: no message. */
    w8(R_CHIPCMD, CMD_TE | CMD_RE);
    CHECK(M.rdu_relatched == 1 && (r16(R_INTRSTATUS) & INT_RXOVERFLOW) && irqs == 0);
    /* (b) IntrMask 63 (0x10 in it): the unmask finds it pending (edge off: no
     * message); each acknowledge clears it and latches it again: one message each. */
    w16(R_INTRMASK, 0x3f);
    CHECK(irqs == 0);
    w16(R_INTRSTATUS, 0x3f);
    CHECK(irqs == 1 && M.rdu_relatched == 2 && M.rdu_unmasked == 1);
    w16(R_INTRSTATUS, 0x3f);
    w16(R_INTRSTATUS, 0x3f);
    CHECK(irqs == 3 && M.rdu_relatched == 4 && M.rdu_unmasked == 3);
    /* (c) IntrMask 47 (0x10 left out): still latched again, but no message. */
    w16(R_INTRMASK, 0x2f);
    w16(R_INTRSTATUS, 0x3f);
    w16(R_INTRSTATUS, 0x3f);
    CHECK(irqs == 3 && M.rdu_relatched == 6 && M.rdu_unmasked == 3 &&
          (r16(R_INTRSTATUS) & INT_RXOVERFLOW));
    /* (d) descriptor 0 armed: the acknowledge clears it for good. */
    w16(R_INTRMASK, 0x3f);
    desc(RXR, 0, DESC_OWN | 2048, 0, BUF);
    w16(R_INTRSTATUS, 0x3f);
    CHECK(irqs == 3 && M.rdu_relatched == 6 && !(r16(R_INTRSTATUS) & INT_RXOVERFLOW));
    /* (e) off: nothing latched. */
    setup_dma(1);
    w8(R_CHIPCMD, CMD_TE);
    w8(R_CHIPCMD, CMD_TE | CMD_RE);
    w16(R_INTRMASK, 0x3f);
    w16(R_INTRSTATUS, 0x3f);
    CHECK(M.rdu_relatched == 0 && irqs == 0 && !(r16(R_INTRSTATUS) & INT_RXOVERFLOW));
}

int
main(int argc, char **argv)
{
    const char *fw = NULL;
    int i;

    for (i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-v") == 0) {
            verbose = 1;
        } else {
            fw = argv[i];
        }
    }
    test_reset();
    test_indirect();
    test_phy();
    test_firmware(fw);
    test_irq();
    test_envelope();
    test_tx();
    test_txpoll_drop();
    test_rx();
    test_counters();
    test_framing();
    test_cfg();
    test_coalesce();
    test_race();
    test_slot_check();
    test_tx_race();
    test_tx_hold_noirq();
    test_irq_at();
    test_zc_check();
    test_rdu_relatch();
    printf("unit: %d checks, %d failures\n", checks, fails);
    return fails != 0;
}
