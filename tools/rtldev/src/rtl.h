/*
 * rtldev model: the RTL8168h (10ec:8168 rev 0x15, XID 0x541, Linux
 * RTL_GIGA_MAC_VER_46, FreeBSD RL_HWREV_8168H) as its two public drivers
 * use it. Host-independent: no vfio-user here, so test/unit.c drives it
 * directly. See README.md for what is modelled, stored only, stubbed,
 * deferred and refused.
 */
#ifndef RTLDEV_RTL_H
#define RTLDEV_RTL_H

#include <stdint.h>

#define RTL_STRICT_EXIT 3

/* Register window (BAR2 offsets; widths as the drivers use them). */
#define R_MAC0          0x00
#define R_MAC4          0x04
#define R_MAR0          0x08
#define R_MAR4          0x0c
#define R_CNTR_LO       0x10
#define R_CNTR_HI       0x14
#define R_LED_CTRL      0x18
#define R_EEE_LED       0x1b
#define R_TXDESC_LO     0x20
#define R_TXDESC_HI     0x24
#define R_CHIPCMD       0x37
#define R_TXPOLL        0x38
#define R_INTRMASK      0x3c
#define R_INTRSTATUS    0x3e
#define R_TXCONFIG      0x40
#define R_RXCONFIG      0x44
#define R_MISSEDPKT     0x4c
#define R_CFG9346       0x50
#define R_CONFIG0       0x51
#define R_CONFIG5       0x56
#define R_PHYAR         0x60
#define R_CSIDR         0x64
#define R_CSIAR         0x68
#define R_PHYSTATUS     0x6c
#define R_PMCH          0x6f
#define R_ERIDR         0x70
#define R_ERIAR         0x74
#define R_EPHYAR        0x80
#define R_OCPDR         0xb0
#define R_COMBO_LTR     0xb6
#define R_GPHY_OCP      0xb8
#define R_DLLPR         0xd0
#define R_MCU           0xd3
#define R_RXMAXSIZE     0xda
#define R_CPLUSCMD      0xe0
#define R_INTRMITIGATE  0xe2
#define R_RXDESC_LO     0xe4
#define R_RXDESC_HI     0xe8
#define R_MAXTXPKT      0xec
#define R_MISC          0xf0
#define R_MISC_1        0xf2

/* IntrStatus / IntrMask bits (Linux r8169_main.c:503-513). */
#define INT_RXOK        0x0001
#define INT_TXOK        0x0004
#define INT_RXOVERFLOW  0x0010
#define INT_LINKCHG     0x0020

/* RxConfig accept bits (r8169_main.c:541-547). */
#define RX_ACCEPT_ALLPHYS   0x01
#define RX_ACCEPT_MYPHYS    0x02
#define RX_ACCEPT_MULTICAST 0x04
#define RX_ACCEPT_BROADCAST 0x08

/* CPlusCmd bits (r8169_main.c:601-602). */
#define CPCMD_RXVLAN    0x0040
#define CPCMD_RXCSUM    0x0020

/* Counter command bits in CounterAddrLow (r8169_main.c:619-622). */
#define CNTR_RESET      0x1
#define CNTR_DUMP       0x8

/* ChipCmd bits (r8169_main.c:525-529). */
#define CMD_RESET       0x10
#define CMD_RE          0x08
#define CMD_TE          0x04

/* MCU bits (r8169_main.c:407-414). */
#define MCU_NOW_IS_OOB  0x80
#define MCU_RXTX_EMPTY  0x30
#define MCU_LL_RDY      0x02

#define TXCFG_EMPTY     0x00000800u     /* TX queue empty (FreeBSD QUEUE_EMPTY) */
#define TXCFG_XID       0x54100000u     /* XID 0x541 in bits 31:20 */
/* RxConfig bit 17: read back set on the board (0x0002cf00 after a write of 0xcf00);
 * Linux defines no RxConfig bit 17 and keeps it in its read-modify-writes. */
#define RXCFG_B17       0x00020000u

/* PHYstatus bits (r8169_main.c:609-616). */
#define PHYS_TXFLOW     0x40
#define PHYS_RXFLOW     0x20
#define PHYS_1000F      0x10
#define PHYS_LINK       0x02
#define PHYS_FULLDUP    0x01

#define PHY_OCP_WORDS   0x8000          /* 64 KiB of OCP space, 16-bit words */
#define MAC_OCP_WORDS   0x8000
#define PHY_PARAM_WORDS 0x10000         /* parameter addresses are 16-bit, odd ones too */
#define PHY_PATCH_WORDS 1024

struct rtl;

/* Descriptor words (16 bytes: opts1, opts2, 64-bit address; M:719-747).
 * Common opts1 bits (M:645-651). */
#define DESC_OWN        (1u << 31)
#define DESC_EOR        (1u << 30)  /* RingEnd */
#define DESC_FS         (1u << 29)  /* FirstFrag */
#define DESC_LS         (1u << 28)  /* LastFrag */
/* TX opts1 (M:657-683): the v1 large-send bit (FreeBSD LGSEND), the v2
 * giant-send bits and the TCP header offset. */
#define TXD_LSO_V1      (1u << 27)
#define TXD_GTSENV4     (1u << 26)
#define TXD_GTSENV6     (1u << 25)
/* TX opts2 (M:660, M:675-687). */
#define TXD_VLAN        (1u << 17)
#define TXD_IPV6_CS     (1u << 28)
#define TXD_IPV4_CS     (1u << 29)
#define TXD_TCP_CS      (1u << 30)
#define TXD_UDP_CS      (1u << 31)
/* RX opts1 status (M:516-519, M:690-707) and opts2 (M:711; FreeBSD
 * if_rlreg.h:730-731 for the IP version bits). */
#define RXD_PID1        (1u << 18)  /* UDP */
#define RXD_PID0        (1u << 17)  /* TCP */
#define RXD_IPFAIL      (1u << 16)
#define RXD_UDPFAIL     (1u << 15)
#define RXD_TCPFAIL     (1u << 14)
#define RXD_LEN_MASK    0x3fffu
#define RXD_VLAN_TAG    (1u << 16)  /* opts2 */
#define RXD_IPV4        (1u << 30)  /* opts2 */
#define RXD_IPV6        (1u << 31)  /* opts2 */

/* Frames: the longest TX frame the engine assembles (TSO input, M:716-717
 * caps it at 64000) and the 64-byte counter block (M:754-767). */
#define RTL_MAX_FRAME   65536
#define RTL_COUNTERS    64

struct rtl_ops {
    /* An interrupt message: (IntrStatus & IntrMask) became non-zero. */
    void (*irq)(void *opaque);
    void (*log)(void *opaque, const char *line);
    /* CSI: the function's own configuration space, dword aligned. */
    uint32_t (*cfg_read32)(void *opaque, uint32_t off);
    void (*cfg_write32)(void *opaque, uint32_t off, uint32_t val, uint32_t byte_en);
    /* Bus-master accesses at a bus address (an IOVA behind an IOMMU);
     * 0 on success, -1 if the address is not mapped. */
    int (*dma_read)(void *opaque, uint64_t addr, void *buf, uint32_t len);
    int (*dma_write)(void *opaque, uint64_t addr, const void *buf, uint32_t len);
    /* A frame leaves on the wire (no FCS). */
    void (*tx_frame)(void *opaque, const uint8_t *frame, uint32_t len);
};

struct rtl_props {
    uint8_t mac[6];
    int strict;             /* refuse (exit 3) instead of logging */
    int irq_unmask_edge;    /* an IntrMask write that unmasks a set bit sends a message */
    unsigned flag_busy_reads; /* indirect flag stays busy for this many reads */
    unsigned an_delay_ms;   /* auto-negotiation time after restart */
    int partner;            /* link partner present (the stream socket) */
    int tx_sync;            /* run TX inside the TxPoll write, not in rtl_run() */
    /* Test of the driver's single fetch (--rx-rewrite), when rx_rw_on: after a
     * received frame's write-back (opts1 with OWN clear), byte rx_rw_off of the
     * frame is rewritten with rx_rw_val, rx_rw_us microseconds later, or (rx_rw_arm)
     * as soon as the driver has armed the descriptor again (its copy is then
     * complete). This breaks the RX write window on purpose. */
    int rx_rw_on, rx_rw_arm;
    unsigned rx_rw_off;
    uint8_t rx_rw_val;
    unsigned rx_rw_us;
    /* --txpoll-drop-busy US, when txpoll_drop_us != 0 (see
     * M:5261-5265 "TxPoll requests are lost when the Tx packets are too close"): a
     * TX pass that sends a frame keeps the engine busy for txpoll_drop_us
     * microseconds and raises TxOK only when that time ends; a TxPoll that arrives
     * meanwhile is dropped (logged, not a refusal). A driver must kick again on TX
     * completion while descriptors it armed are still owned by the chip. */
    unsigned txpoll_drop_us;
    int verbose;
};

/* PHY state (phy.c). */
struct rtl_phy {
    uint16_t ocp[PHY_OCP_WORDS];        /* indexed by OCP address / 2 */
    uint16_t param[PHY_PARAM_WORDS];    /* 0xa436/0xa438 parameter space, by address */
    uint16_t param_addr;                /* 0xa436 latch */
    uint16_t patch[PHY_PATCH_WORDS];    /* patch RAM behind parameter 0xa014 */
    uint16_t patch_ptr;                 /* set by parameter 0xa012 */
    uint16_t phyar_page;                /* PHYAR register 0x1f latch (0 = standard) */
    int link;                           /* link up as reported */
    int an_pending;                     /* negotiation running */
    uint64_t an_done_ns;                /* when it completes */
};

struct rtl {
    struct rtl_props p;
    const struct rtl_ops *ops;
    void *opaque;

    uint8_t win[256];       /* register window, stored bytes */
    uint8_t eri[4096];      /* ERI EXGMAC space (byte addressed) */
    uint16_t mac_ocp[MAC_OCP_WORDS];
    uint16_t ephy[32];
    struct rtl_phy phy;

    /* Indirect flag state: reads left before the flag flips, per family. */
    unsigned busy_eri, busy_gphy, busy_ephy, busy_csi, busy_phyar;
    uint16_t mac_ocp_addr;  /* OCPDR read latch */

    uint64_t now_ns;        /* time as last told by rtl_tick() */

    /* TX/RX engines (ring.c). */
    unsigned tx_idx, rx_idx;    /* next descriptor of each ring */
    int tx_kick;                /* a TxPoll not yet processed */
    int tx_busy;                /* --txpoll-drop-busy: engine busy, TxOK due at tx_busy_ns */
    uint64_t tx_busy_ns;
    unsigned long txpoll_drops; /* TxPolls dropped while busy */
    int cntr_cmd;               /* a counter command not yet processed */
    struct {
        uint64_t tx_packets, rx_packets, tx_errors;
        uint32_t rx_errors;
        uint16_t rx_missed;
        uint64_t rx_unicast, rx_broadcast;
        uint32_t rx_multicast;
    } cnt;
    uint8_t txbuf[RTL_MAX_FRAME];

    /* Counters for the summary line and tests. */
    unsigned long irqs, refusals, laxed;
    char fatal[256];        /* strict violation text; non-empty stops the host */

    /* Pending --rx-rewrites: the byte's bus address, its descriptor's, when. */
    struct { uint64_t addr, desc, due_ns, t0_ns; } rw[8];
    unsigned rw_n, rw_count;
};

void rtl_init(struct rtl *m, const struct rtl_props *p, const struct rtl_ops *ops,
              void *opaque);
/* Power-on / PCI reset: every register to its reset value. */
void rtl_reset(struct rtl *m);
/* BAR2 access, size 1/2/4 (8 is split by the host). */
uint32_t rtl_read(struct rtl *m, uint32_t off, unsigned size);
void rtl_write(struct rtl *m, uint32_t off, unsigned size, uint32_t val);
/* Time passes: completes negotiation and the like. */
void rtl_tick(struct rtl *m, uint64_t now_ns);
/* Nanoseconds of the next deadline, 0 if none. */
uint64_t rtl_deadline(const struct rtl *m);
/* Link partner appears or goes away (socket connect/close). */
void rtl_set_partner(struct rtl *m, int present);
/* Work the register writes left for later because it needs DMA: the TX
 * ring after a TxPoll, a counter command. Call it outside any MMIO access. */
void rtl_run(struct rtl *m);
/* The due --rx-rewrites, done now (ring.c). */
void rx_rewrite_run(struct rtl *m);
/* A frame from the wire (no FCS). Returns 1 if it was written to the RX
 * ring, 0 if it was filtered or dropped. */
int rtl_rx_frame(struct rtl *m, const uint8_t *frame, uint32_t len);

/* The hub's stream framing (net.c): QEMU's -netdev stream sends each frame
 * as a 4-byte big-endian length and the frame (net/stream_data.c:34-41;
 * the hub harness's injection port, qemu_hub.py:115). */
struct rtl_framer {
    uint8_t buf[4 + RTL_MAX_FRAME];
    uint32_t have;
};
/* Feeds n bytes read from the socket; calls frame() for each whole frame.
 * Returns -1 (and stops) on a length of 0 or above RTL_MAX_FRAME. */
int rtl_framer_feed(struct rtl_framer *f, const uint8_t *b, uint32_t n,
                    void (*frame)(void *opaque, const uint8_t *frame, uint32_t len),
                    void *opaque);
/* The 4-byte header for a frame of len bytes. */
void rtl_frame_header(uint32_t len, uint8_t hdr[4]);

/* Internal (regs.c, indirect.c, phy.c). */
void rtl_log(struct rtl *m, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
/* An access outside the driver envelope: refuse (strict) or log (lax). */
void rtl_refuse(struct rtl *m, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
void rtl_raise(struct rtl *m, uint16_t bits);

uint32_t ind_read(struct rtl *m, uint32_t off);
void ind_write(struct rtl *m, uint32_t off, uint32_t val);
void ind_reset(struct rtl *m);

void phy_reset(struct rtl *m);
int phy_ocp_read(struct rtl *m, uint32_t addr, uint16_t *val);
int phy_ocp_write(struct rtl *m, uint32_t addr, uint16_t val);
/* PHYAR view: register reg (0-31) through the page latch. */
uint16_t phy_mii_read(struct rtl *m, unsigned reg);
void phy_mii_write(struct rtl *m, unsigned reg, uint16_t val);
void phy_tick(struct rtl *m);
void phy_link_update(struct rtl *m);
uint8_t phy_status_byte(const struct rtl *m);

void ring_reset(struct rtl *m);
void ring_txpoll(struct rtl *m);
int ring_tx_busy(const struct rtl *m);

#endif
