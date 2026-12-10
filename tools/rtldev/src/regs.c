/*
 * rtldev: the BAR2 register window, its reset values, the driver envelope
 * table (version 1), the Cfg9346 lock and the interrupt rule.
 *
 * Citations: "M:n" = Linux 7.4-rc4 drivers/net/ethernet/realtek/
 * r8169_main.c line n; "F:n"/"FH:n" = FreeBSD sys/dev/re/if_re.c and
 * sys/dev/rl/if_rlreg.h. "I:" marks an inference.
 */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>

#include "rtl.h"

void
rtl_log(struct rtl *m, const char *fmt, ...)
{
    char line[512];
    va_list ap;

    va_start(ap, fmt);
    vsnprintf(line, sizeof(line), fmt, ap);
    va_end(ap);
    if (m->ops != NULL && m->ops->log != NULL) {
        m->ops->log(m->opaque, line);
    }
}

void
rtl_refuse(struct rtl *m, const char *fmt, ...)
{
    char line[256];
    va_list ap;

    va_start(ap, fmt);
    vsnprintf(line, sizeof(line), fmt, ap);
    va_end(ap);
    m->refusals++;
    if (m->p.strict) {
        if (m->fatal[0] == '\0') {
            snprintf(m->fatal, sizeof(m->fatal), "%s", line);
        }
        rtl_log(m, "REFUSED: %s", line);
    } else {
        m->laxed++;
        rtl_log(m, "outside the envelope (lax, kept): %s", line);
    }
}

/* ---- envelope table, version 1 ----
 *
 * One row per (offset, width) either driver uses for VER_46 / 8168H. Reads
 * of a row are allowed; writes need E_W and may change only the bits of
 * wmask (the rest must be written back as read: read-modify-write is
 * fine, setting a bit neither driver sets is not).
 */
#define E_R     1
#define E_W     2
#define E_W1C   4       /* write one to clear */
#define E_LOCK  8       /* write needs Cfg9346 unlocked (protocol break) */
#define E_CFGL  16      /* write dropped while locked, logged (I: Config0-5) */

struct env_row {
    uint8_t off, size, flags;
    uint32_t wmask;
    const char *cite;
};

static const struct env_row ENV[] = {
    /* MAC0-5: read 8 bit (M:1011-1017, F:1577-1584); written as two 32-bit
     * stores under unlock (M:2756-2770, F:3240-3247). */
    { 0x00, 1, E_R, 0, "M:1011" }, { 0x01, 1, E_R, 0, "M:1011" },
    { 0x02, 1, E_R, 0, "M:1011" }, { 0x03, 1, E_R, 0, "M:1011" },
    { 0x04, 1, E_R, 0, "M:1011" }, { 0x05, 1, E_R, 0, "M:1011" },
    { 0x00, 4, E_R | E_W | E_LOCK, 0xffffffff, "M:2763,F:3244" },
    { 0x04, 4, E_R | E_W | E_LOCK, 0x0000ffff, "M:2760,F:3245" },
    /* MAR0-7 (M:3164-3165, F:729-730). */
    { 0x08, 4, E_R | E_W, 0xffffffff, "M:3164,F:729" },
    { 0x0c, 4, E_R | E_W, 0xffffffff, "M:3165,F:730" },
    /* CounterAddrLow/High: address | bit3 dump | bit0 reset (M:2155-2212). */
    { 0x10, 4, E_R | E_W, 0xffffffc9, "M:2155-2212" },
    { 0x14, 4, E_R | E_W, 0xffffffff, "M:2155-2212" },
    { 0x18, 2, E_R | E_W, 0xffff, "M:1065-1081" },          /* LED_CTRL */
    { 0x1b, 1, E_R | E_W, 0x07, "M:5679-5690" },            /* EEE_LED */
    { 0x20, 4, E_R | E_W, 0xffffff00, "M:3079-3088,F:3256" }, /* TX ring: 256-byte aligned */
    { 0x24, 4, E_R | E_W, 0xffffffff, "M:3079-3088,F:3256" },
    { 0x37, 1, E_R | E_W, CMD_RESET | CMD_RE | CMD_TE, "M:525-529,F:735-752" },
    { 0x38, 1, E_W, 0x40, "M:5069-5075,F:3044-3053" },     /* TxPoll NPQ */
    /* IntrMask: Linux 0x002f (M:6079-6091); FreeBSD RL_INTRS_CPLUS (FH:267-276). */
    { 0x3c, 2, E_R | E_W, 0xc07f, "M:6079-6091,FH:267-276" },
    { 0x3e, 2, E_R | E_W | E_W1C, 0xffff, "M:1850-1868,F:2579-2664" },
    /* TxConfig: Linux 0x03000780 (M:3010-3019), FreeBSD IFG|MAXDMA (FH:584). */
    { 0x40, 4, E_R | E_W, 0x03000780, "M:3010-3019,FH:584" },
    /* RxConfig: Linux 0xc000|0x0800|0x0700 + accept (M:2786-2812, M:3131-3174);
     * FreeBSD 0xe000|0x1800|0x0800|0x0700 + accept (F:675-731, FH:298-301). */
    { 0x44, 4, E_R | E_W, 0x0000ff3f, "M:2786-2812,F:675-731" },
    { 0x4c, 4, E_R | E_W, 0xffffffff, "F:3330" },           /* MissedPkt */
    { 0x50, 1, E_R | E_W, 0xc0, "M:536-538,FH:382-387" },  /* Cfg9346 */
    { 0x51, 1, E_R | E_W | E_CFGL, 0x00, "-" },             /* Config0: read only */
    { 0x52, 1, E_R | E_W | E_CFGL, 0x21, "F:1570,F:3394,F:4039" },  /* PME, DRVLOAD */
    { 0x53, 1, E_R | E_W | E_CFGL, 0xa0, "M:556-587,F:1329" },      /* ClkReqEn, MSI */
    { 0x54, 1, E_R | E_W | E_CFGL, 0x36, "M:556-587,F:3084,F:4045" }, /* WoL, Rdy_to_L23, jumbo */
    { 0x55, 1, E_R | E_W | E_CFGL, 0x02, "F:3094" },        /* Config4 jumbo */
    { 0x56, 1, E_R | E_W | E_CFGL, 0x73, "M:556-587,F:1573,F:4051" },
    { 0x60, 4, E_R | E_W, 0xffffffff, "F:451-519" },        /* PHYAR */
    { 0x64, 4, E_R | E_W, 0xffffffff, "M:3176-3209" },      /* CSIDR */
    { 0x68, 4, E_R | E_W, 0xffffffff, "M:3176-3209" },      /* CSIAR */
    { 0x6c, 1, E_R, 0, "M:5498-5503,FH:545-552" },          /* PHYstatus */
    { 0x6f, 1, E_R | E_W, 0xc0, "M:1813-1829,F:1632" },     /* PMCH */
    { 0x70, 4, E_R | E_W, 0xffffffff, "M:1166-1230" },      /* ERIDR */
    { 0x74, 4, E_R | E_W, 0xffffffff, "M:1166-1230" },      /* ERIAR */
    { 0x80, 4, E_R | E_W, 0xffffffff, "M:1592-1613" },      /* EPHYAR */
    { 0xb0, 4, E_R | E_W, 0xffffffff, "M:1263-1312" },      /* OCPDR */
    { 0xb6, 1, E_R | E_W, 0x01, "M:3414-3415" },            /* COMBO_LTR_EXTEND */
    { 0xb8, 4, E_R | E_W, 0xffffffff, "M:1237-1261" },      /* GPHY_OCP */
    { 0xd0, 1, E_R | E_W, 0xc0, "M:3899-3902" },            /* DLLPR */
    { 0xd3, 1, E_R | E_W, MCU_NOW_IS_OOB, "M:407-414,M:6174-6182,F:3753-3758" },
    { 0xda, 2, E_R | E_W, 0xffff, "M:3021-3025,F:3073-3124" }, /* RxMaxSize */
    /* CPlusCmd: Linux CPCMD_MASK (M:605-606) and PCIDAC is never set by
     * either; FreeBSD's bits 7 and 0 are deferred (decision 22). */
    { 0xe0, 2, E_R | E_W, 0x2063, "M:589-606,M:6888" },
    { 0xe2, 2, E_R | E_W, 0xffff, "M:4455-4466,F:3298" },   /* IntrMitigate */
    { 0xe4, 4, E_R | E_W, 0xffffff00, "M:3090-3092,F:3252" }, /* RX ring */
    { 0xe8, 4, E_R | E_W, 0xffffffff, "M:3090-3092,F:3252" },
    { 0xec, 1, E_R | E_W, 0x3f, "M:4457-4458,F:3288" },     /* MaxTxPacketSize */
    { 0xf0, 4, E_R | E_W, 0x00080000, "M:2976-2986,F:3262-3266" }, /* MISC RXDV gate */
    { 0xf2, 1, E_R | E_W, 0x40, "M:3900" },                 /* MISC_1 */
};

static const struct env_row *
env_find(uint32_t off, unsigned size)
{
    size_t i;

    for (i = 0; i < sizeof(ENV) / sizeof(ENV[0]); i++) {
        if (ENV[i].off == off && ENV[i].size == size) {
            return &ENV[i];
        }
    }
    return NULL;
}

/* ---- stored bytes ---- */

static uint32_t
st_get(const struct rtl *m, uint32_t off, unsigned size)
{
    uint32_t v = 0;
    unsigned i;

    for (i = 0; i < size; i++) {
        v |= (uint32_t)m->win[off + i] << (8 * i);
    }
    return v;
}

static void
st_put(struct rtl *m, uint32_t off, unsigned size, uint32_t v)
{
    unsigned i;

    for (i = 0; i < size; i++) {
        m->win[off + i] = (uint8_t)(v >> (8 * i));
    }
}

static int
unlocked(const struct rtl *m)
{
    return (m->win[R_CFG9346] & 0xc0) == 0xc0;
}

/* ---- interrupts (design 1.7, decision 20) ---- */

static uint16_t
pending(const struct rtl *m)
{
    return (uint16_t)(st_get(m, R_INTRSTATUS, 2) & st_get(m, R_INTRMASK, 2));
}

static void
send_irq(struct rtl *m, const char *why)
{
    m->irqs++;
    if (m->p.verbose) {
        rtl_log(m, "interrupt (%s): status %04x mask %04x", why,
                st_get(m, R_INTRSTATUS, 2), st_get(m, R_INTRMASK, 2));
    }
    if (m->ops != NULL && m->ops->irq != NULL) {
        m->ops->irq(m->opaque);
    }
}

/* --coalesce: the held message goes out now (why: "frames" or "holdoff"),
 * unless the driver has cleared its status meanwhile. */
static void
co_fire(struct rtl *m, const char *why)
{
    unsigned n = m->co_n;

    m->co_held = 0;
    m->co_n = 0;
    m->co_due_ns = 0;
    if (pending(m) == 0) {
        m->co_dropped++;
        rtl_log(m, "coalesce: message for %u frame(s) dropped at its %s: status no longer pending",
                n, why);
        return;
    }
    m->co_sent++;
    if (m->p.verbose) {
        rtl_log(m, "coalesce: message for %u frame(s) (%s)", n, why);
    }
    send_irq(m, why);
}

/* The held message whose holdoff has passed (rtl_run). */
void
rtl_co_run(struct rtl *m)
{
    if (m->co_held && m->co_due_ns != 0 && m->now_ns >= m->co_due_ns) {
        co_fire(m, "holdoff");
    }
}

/* A message is sent when (IntrStatus & IntrMask) goes from zero to non-zero
 * because a status bit is set. With --coalesce, RxOK's message is held (see
 * struct rtl_props). */
void
rtl_raise(struct rtl *m, uint16_t bits)
{
    uint16_t before = pending(m);

    st_put(m, R_INTRSTATUS, 2, st_get(m, R_INTRSTATUS, 2) | bits);
    if (m->p.co_frames != 0 && bits == INT_RXOK) {
        if (m->co_held) {
            m->co_n++;
        } else if (before == 0 && pending(m) != 0) {
            m->co_held = 1;
            m->co_n = 1;
            m->co_due_ns = m->p.co_us ? m->now_ns + 1000ull * m->p.co_us : 0;
        } else {
            return;
        }
        if (m->co_n >= m->p.co_frames && (m->p.co_frames > 1 || m->p.co_us == 0)) {
            co_fire(m, "frames");
        }
        return;
    }
    if (m->co_held && (bits & st_get(m, R_INTRMASK, 2)) != 0) {
        /* Another unmasked bit: one message now, the held one with it. */
        m->co_held = 0;
        m->co_n = 0;
        m->co_due_ns = 0;
        send_irq(m, "status, with the held RxOK");
        return;
    }
    if (before == 0 && pending(m) != 0) {
        send_irq(m, "status");
    }
}

/* ---- reset ---- */

/* ChipCmd reset (M:2870-2880): I: stops TX/RX and clears the interrupt
 * registers; the other registers keep their values. Completes at once. */
static void
chip_reset(struct rtl *m)
{
    m->win[R_CHIPCMD] &= (uint8_t)~(CMD_RE | CMD_TE | CMD_RESET);
    st_put(m, R_INTRMASK, 2, 0);
    st_put(m, R_INTRSTATUS, 2, 0);
    m->co_held = 0;
    m->co_n = 0;
    m->co_due_ns = 0;
    ring_reset(m);
}

void
rtl_reset(struct rtl *m)
{
    memset(m->win, 0, sizeof(m->win));
    memcpy(m->win + R_MAC0, m->p.mac, 6);
    /* TxConfig: XID 0x541 (M:177-178, M:6844-6848; FH:204), queue empty
     * (M:2956-2960). I: IFG and DMA fields 0 until written. */
    st_put(m, R_TXCONFIG, 4, TXCFG_XID | TXCFG_EMPTY);
    /* RxConfig: bit 17 as the board reads it (outside wmask: it stays). */
    st_put(m, R_RXCONFIG, 4, RXCFG_B17);
    /* I: the PCIe core's reset state: OOB owned by firmware (Linux clears
     * NOW_IS_OOB, M:6176), FIFOs empty, link list ready (M:6174-6182). */
    m->win[R_MCU] = MCU_NOW_IS_OOB | MCU_RXTX_EMPTY | MCU_LL_RDY;
    /* I: CPlusCmd 0 (Linux keeps CPCMD_MASK bits of what it reads, M:6888). */
    m->busy_eri = m->busy_gphy = m->busy_ephy = m->busy_csi = m->busy_phyar = 0;
    ind_reset(m);
    phy_reset(m);
    ring_reset(m);
    memset(&m->cnt, 0, sizeof(m->cnt));
}

void
rtl_init(struct rtl *m, const struct rtl_props *p, const struct rtl_ops *ops,
         void *opaque)
{
    memset(m, 0, sizeof(*m));
    m->p = *p;
    m->ops = ops;
    m->opaque = opaque;
    rtl_reset(m);
}

/* ---- accesses ---- */

static int
is_indirect(uint32_t off)
{
    return off == R_PHYAR || off == R_CSIDR || off == R_CSIAR ||
           off == R_ERIDR || off == R_ERIAR || off == R_EPHYAR ||
           off == R_OCPDR || off == R_GPHY_OCP;
}

/* --irq-at: counts an access and fires the entries it completes. */
static void
irq_at_check(struct rtl *m, int wr, uint32_t off, uint32_t v)
{
    unsigned i;

    for (i = 0; i < m->p.irq_at_n; i++) {
        int k = m->p.irq_at[i].wr;

        if (m->p.irq_at[i].off != off || (k == 1) != (wr == 1) ||
            (k == 2 && (v & st_get(m, R_INTRMASK, 2)) == 0)) {
            continue;
        }
        if (++m->irq_at_seen[i] == m->p.irq_at[i].n) {
            m->irq_at_fired[i]++;
            rtl_log(m, "irq-at: %s 0x%02x #%lu: IntrStatus |= %04x",
                    k == 1 ? "write" : k == 2 ? "pending read" : "read", off,
                    m->irq_at_seen[i], m->p.irq_at[i].bits);
            rtl_raise(m, m->p.irq_at[i].bits);
        }
    }
}

static uint32_t read_reg(struct rtl *m, uint32_t off, unsigned size);
static void write_reg(struct rtl *m, uint32_t off, unsigned size, uint32_t val);

uint32_t
rtl_read(struct rtl *m, uint32_t off, unsigned size)
{
    uint32_t v = read_reg(m, off, size);

    irq_at_check(m, 0, off, v);
    return v;
}

void
rtl_write(struct rtl *m, uint32_t off, unsigned size, uint32_t val)
{
    write_reg(m, off, size, val);
    irq_at_check(m, 1, off, val);
}

static uint32_t
read_reg(struct rtl *m, uint32_t off, unsigned size)
{
    const struct env_row *e;
    uint32_t v;

    if (off >= 256 || off + size > 256) {
        rtl_refuse(m, "read off=0x%x size=%u: outside the 256-byte window", off, size);
        return 0xffffffffu >> (32 - 8 * size);
    }
    e = env_find(off, size);
    if (e == NULL || !(e->flags & E_R)) {
        rtl_refuse(m, "read off=0x%02x size=%u: not in the envelope", off, size);
        return st_get(m, off, size);
    }
    if (is_indirect(off)) {
        return ind_read(m, off);
    }
    switch (off) {
    case R_PHYSTATUS:
        v = phy_status_byte(m);
        break;
    case R_MCU:
        /* I: the FIFOs read empty unless a TxPoll waits to be processed
         * (frames are moved at once, so the FIFOs never hold one between
         * accesses); the link list is always ready. */
        v = (m->win[R_MCU] & ~MCU_RXTX_EMPTY) | MCU_LL_RDY |
            (ring_tx_busy(m) ? 0 : MCU_RXTX_EMPTY);
        break;
    case R_TXCONFIG:
        /* Queue empty (bit 11) the same way (FreeBSD waits for it, F:3700-3800). */
        v = (st_get(m, off, 4) & ~TXCFG_EMPTY) | (ring_tx_busy(m) ? 0 : TXCFG_EMPTY);
        break;
    default:
        v = st_get(m, off, size);
        break;
    }
    return v;
}

static void
write_reg(struct rtl *m, uint32_t off, unsigned size, uint32_t val)
{
    const struct env_row *e;
    uint32_t old, mask;

    if (off >= 256 || off + size > 256) {
        rtl_refuse(m, "write off=0x%x size=%u val=0x%x: outside the window", off, size, val);
        return;
    }
    e = env_find(off, size);
    if (e == NULL || !(e->flags & E_W)) {
        rtl_refuse(m, "write off=0x%02x size=%u val=0x%x: not in the envelope", off, size, val);
        if (e == NULL) {
            st_put(m, off, size, val);      /* lax: stored */
        }
        return;
    }
    if ((e->flags & E_LOCK) && !unlocked(m)) {
        rtl_refuse(m, "write off=0x%02x val=0x%08x while Cfg9346 is locked", off, val);
        return;
    }
    if ((e->flags & E_CFGL) && !unlocked(m)) {
        /* I: the chip ignores Config writes while locked; FreeBSD sets
         * Config1 DRVLOAD after locking (F:3246, F:3394). */
        rtl_log(m, "Config%u write 0x%02x while Cfg9346 is locked: dropped", off - R_CONFIG0, val);
        return;
    }
    if (is_indirect(off)) {
        ind_write(m, off, val);
        return;
    }
    if (e->flags & E_W1C) {
        /* pre: only at an acknowledge whose status lacks the work's own bit (the
         * driver woke for another event), so an acknowledge of the bits read
         * cannot clear it by chance. */
        if (off == R_INTRSTATUS && m->race_n != 0 && m->p.race_pre &&
            !(st_get(m, off, 2) & INT_RXOK)) {
            rx_race_release(m, 2);
        }
        if (off == R_INTRSTATUS && m->tx_race_held && m->p.tx_race_pre &&
            !(st_get(m, off, 2) & INT_TXOK)) {
            tx_race_release(m, 2);
        }
        st_put(m, off, size, st_get(m, off, size) & ~val);
        if (off == R_INTRSTATUS && m->co_held && pending(m) == 0) {
            /* Acknowledged before the held message was due: it is moot. */
            m->co_dropped++;
            rtl_log(m, "coalesce: message for %u frame(s) dropped: status acknowledged first",
                    m->co_n);
            m->co_held = 0;
            m->co_n = 0;
            m->co_due_ns = 0;
        }
        if (off == R_INTRSTATUS && m->race_n != 0 && !m->p.race_pre) {
            /* --rx-race: the held frames land right after the acknowledge. */
            rx_race_release(m, 1);
        }
        if (off == R_INTRSTATUS && m->tx_race_held && !m->p.tx_race_pre) {
            /* --tx-race: the held TX pass completes right after the acknowledge. */
            tx_race_release(m, 1);
        }
        if (off == R_INTRSTATUS) {
            rtl_rdu_relatch(m, "after the acknowledge");
        }
        return;
    }
    old = st_get(m, off, size);
    mask = e->wmask;
    /* Bits outside wmask keep their value; writing them as 0 is fine
     * (absolute stores such as TxConfig), setting one that reads 0 is not. */
    if (val & ~mask & ~old) {
        rtl_refuse(m, "write off=0x%02x size=%u val=0x%x sets bits 0x%x (allowed 0x%x, %s)",
                   off, size, val, val & ~mask & ~old, mask, e->cite);
        if (m->p.strict) {
            return;
        }
        mask = 0xffffffffu;
    }
    if (off == R_CFG9346 && val != 0xc0 && val != 0x00) {
        rtl_refuse(m, "Cfg9346 = 0x%02x (drivers write 0xc0 and 0x00)", val);
        if (m->p.strict) {
            return;
        }
    }
    if (off == R_TXPOLL) {
        if (!(m->win[R_CHIPCMD] & CMD_TE)) {
            rtl_refuse(m, "TxPoll 0x%02x with TE clear", val);
        } else {
            ring_txpoll(m);
        }
        return;
    }
    if ((off == R_TXDESC_LO || off == R_TXDESC_HI || off == R_RXDESC_LO ||
         off == R_RXDESC_HI) && (m->win[R_CHIPCMD] & (CMD_TE | CMD_RE)) && val != old) {
        rtl_refuse(m, "ring base 0x%02x = 0x%08x while TE/RE are set", off, val);
        if (m->p.strict) {
            return;
        }
    }
    if (off == R_INTRMASK) {
        uint16_t before = pending(m);

        st_put(m, off, 2, (old & ~mask) | (val & mask));
        if (m->p.irq_unmask_edge && before == 0 && pending(m) != 0) {
            send_irq(m, "unmask");
        } else if (before == 0 && pending(m) != 0) {
            /* Edge off: a status bit latched before the unmask raises no message;
             * the driver must acknowledge (or read) it before it waits. */
            m->unmask_latched++;
            rtl_log(m, "unmask with status %04x already pending: no message (edge off) (%lu)",
                    pending(m), m->unmask_latched);
        }
        return;
    }
    st_put(m, off, size, (old & ~mask) | (val & mask));
    if (off == R_CHIPCMD && (val & CMD_RESET)) {
        chip_reset(m);
    }
    if (off == R_CHIPCMD && (val & CMD_RE) && !(old & CMD_RE)) {
        rtl_rdu_relatch(m, "RE turned on");
    }
    if (off == R_CNTR_LO && (val & (CNTR_RESET | CNTR_DUMP))) {
        /* Done by rtl_run(), outside the MMIO access (it needs DMA); the
         * bits read 1 until then (the drivers poll them, M:2150-2164). */
        m->cntr_cmd = (int)(val & (CNTR_RESET | CNTR_DUMP));
        if (m->p.tx_sync) {
            rtl_run(m);
        }
    }
    if (off == R_TXDESC_LO || off == R_TXDESC_HI) {
        /* I: a new ring base restarts the engine at entry 0, as after a
         * reset; both drivers write the base only with TE/RE clear, after
         * a reset (M:3079-3092, F:3250-3256). */
        m->tx_idx = 0;
    }
    if (off == R_RXDESC_LO || off == R_RXDESC_HI) {
        m->rx_idx = 0;
    }
}

void
rtl_tick(struct rtl *m, uint64_t now_ns)
{
    m->now_ns = now_ns;
    phy_tick(m);
}

uint64_t
rtl_deadline(const struct rtl *m)
{
    uint64_t a = m->phy.an_pending ? m->phy.an_done_ns : 0;

    /* --rx-rewrite: wake every 50 us while one is pending (rx_rewrite_run). */
    if (m->rw_n != 0 && (a == 0 || m->now_ns + 50000 < a)) {
        a = m->now_ns + 50000;
    }
    /* --coalesce holdoff, --rx-race time limit. */
    if (m->co_held && m->co_due_ns != 0 && (a == 0 || m->co_due_ns < a)) {
        a = m->co_due_ns;
    }
    if (m->race_n != 0 && (a == 0 || m->race_due_ns < a)) {
        a = m->race_due_ns;
    }
    /* --tx-race time limit, --tx-hold end. */
    if ((m->tx_race_held || m->tx_hold_held) && m->tx_held_due_ns != 0 &&
        (a == 0 || m->tx_held_due_ns < a)) {
        a = m->tx_held_due_ns;
    }
    /* --txpoll-drop-busy: the end of the busy time (TxOK). */
    if (m->tx_busy && (a == 0 || m->tx_busy_ns < a)) {
        a = m->tx_busy_ns;
    }
    return a;
}

void
rtl_set_partner(struct rtl *m, int present)
{
    m->p.partner = present != 0;
    phy_link_update(m);
}
