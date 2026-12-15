/*
 * Kraken EFI stub: the start hand-over of scc's raw ABI. What the kernel
 * gives a raw unit when it enters it: the start block, and the function
 * package that describes one PCI function inside the start block's words,
 * in one of three layouts: windows onto the function's BARs and
 * configuration space (SccFnPkg, start version 1), or register handles
 * carved out of a virtio-net function's registers (SccVirtioNetPkg, start
 * version 2, provisional) or out of a Realtek RTL8168 function's registers
 * (SccRtl8168Pkg, start version 3, provisional).
 *
 * The x64 image (runtime_x64.cc, stub_x64.cc) and the a64 image
 * (stub_a64.cc) include this header, so its layouts and offset checks are
 * compiled with each image. The x64 image gives every unit it runs a start
 * block (stub_x64.cc), with the carved virtio-net or RTL8168 package when
 * the image is built for such a unit (build.sh, RAW_UNIT_START=virtio-net or
 * rtl8168), or with a window package in a version 5 block (RAW_UNIT_START=fnpkg; version 1 is
 * not filled in by anything). A unit without a start argument,
 * such as hello1, ignores the second argument register. The layouts here
 * are the ones the compiler's device start reads.
 *
 * Not in this file, because they are not settled: the layout of a device
 * object (a device handle is its address, and only that is fixed), the way a
 * unit names the PCI functions it wants, and interrupt lines. Device memory
 * is not part of the start either: a unit creates and maps it through
 * kernel routines (x64: devmem_x64.h, slots 14-16), and it is ordinary
 * shared memory in the lower half (see "Placement").
 *
 * Little-endian, 8-byte words. The layouts are the same on x86-64 and
 * AArch64; only the entry registers differ.
 */
#ifndef KRAKEN_EFI_START_H_
#define KRAKEN_EFI_START_H_

#include <stddef.h>  // clang's own header: offsetof
#include <stdint.h>  // clang's own header

/* ----------------------------------------------------------------------
 * Entry
 *
 * The kernel calls the unit's entry (scc_rt_main, the ELF entry point) like
 * an ordinary function that never returns:
 *
 *   x86-64 (System V): %rdi = the thread's TCB, %rsi = the start block;
 *     %rsp = 8 (mod 16) at the first instruction, %rbp = 0, the %fs base =
 *     the TCB.
 *   AArch64: x0 = the TCB, x1 = the start block.
 *
 * Rules for the kernel:
 * - Every unit gets a valid start block, also a unit that has no start
 *   argument: then n_words is 0. The register never holds garbage.
 * - The block stays mapped, readable and unchanged from entry until the
 *   program exits. Compiled code reads the words in place and never writes
 *   the block; the kernel may map it read-only.
 *
 * What a unit with a start argument does with the block: it stops if the
 * pointer is null, magic is not kSccStartMagic, version is not the version
 * of the layout it was compiled for, or n_words differs from the word count
 * of its compiled start type. It reads nothing else of the header. It stops
 * by calling scc_rt_abort (kernel routine slot 5, kSccRtAbort) with status
 * 6, not with a trap instruction, so the kernel fills the unit's routine
 * table before the unit runs (on x64, LoadRawUnit does).
 *
 * A unit's setup routine receives the start words and passes at most 6
 * words on (scc's maxRets), so a unit's main never sees a whole package,
 * only what setup passes on.
 * -------------------------------------------------------------------- */

struct SccTcb;  // runtime_x64.h

// The convention raw units use. On x86-64 the stub is built for a target
// whose default is the Microsoft convention (runtime_x64.h).
#ifndef KRAKEN_SCC_ABI
#if defined(__x86_64__)
#define KRAKEN_SCC_ABI __attribute__((sysv_abi))
#else
#define KRAKEN_SCC_ABI
#endif
#endif

struct SccStartBlock;
typedef void (KRAKEN_SCC_ABI *SccRtMainFn)(SccTcb* self, const SccStartBlock* start);

/* ----------------------------------------------------------------------
 * Placement (x86-64)
 *
 * Heap references carry a colour in bits 46:44. The kernel keeps the lower
 * half of the address space (bit 47 clear) mirrored with period 2^44
 * (x64_mmu.h, MirrorLowerHalf): the 8 colourings a | c << 44 of a
 * lower-half address a < 2^44 are the same memory. The upper half (bit 47
 * set, 0xFFFF800000000000 and up) is not mirrored and never carries colour.
 * What the kernel puts where:
 * - Lower half, below 2^44: ordinary shared memory only. The unit's image
 *   (its code, its writable segment, the routine table), the heap
 *   (scc_rt_alloc's slab), this start block, and device memory (at its
 *   identity addresses, below 2^39, so that its address is its bus word). A coloured reference to
 *   any of it reaches the same bytes.
 * - Upper half: thread-private memory, that is each thread's slot (its TCB
 *   and its stack, so the %fs base, %rdi at entry and every stack address),
 *   and every device mapping handed to a unit: the register handles of a
 *   function package point into an upper-half mapping of the BAR. Colour
 *   bits there would make a non-canonical address, so such an address can
 *   only be used colour-free, and a device access never goes through a
 *   colour alias.
 * Kernel-internal memory the unit is never given an address of (the ISR
 * stacks, descriptor tables, local APIC windows, the kernel's own mapping
 * of ECAM and BARs) may lie in the lower half.
 * -------------------------------------------------------------------- */

/* ----------------------------------------------------------------------
 * The start block
 *
 * A 64-byte header, then the start argument's words. The words follow the
 * start type's layout: a product left to right, the function packages in
 * the order of the start type, each package's words in its layout's order
 * (SccFnPkg's, SccVirtioNetPkg's or SccRtl8168Pkg's), which the version
 * names.
 *
 * Compiled code relies on magic, version, n_words and on the words starting
 * at byte 64, and on nothing else. A change to any of these, or to the order
 * of the words, needs a new version number. The other header fields are the
 * kernel's own and may change without one.
 * -------------------------------------------------------------------- */

constexpr uint64_t kSccStartMagic = 0x3154525453434353ull;  // "SCCSTRT1"
constexpr uint64_t kSccStartVersion = 1;            // windows: SccFnPkg
constexpr uint64_t kSccStartVersionVirtioNet = 2;  // carved: SccVirtioNetPkg
constexpr uint64_t kSccStartVersionRtl8168 = 3;    // carved: SccRtl8168Pkg
// SccRtl8168Pkg's words, then the lines: L, then per line its slot (the
// address of the runtime's slot record, line_x64.h, which the unit only
// passes on) and its line word. n_words = kSccRtl8168PkgWords + 1 + 2L.
constexpr uint64_t kSccStartVersionRtl8168Lines = 4;
// A window start (WeakCore's TermStartLP.BoardOKLP, windows and lines; the
// x64 stub with RAW_UNIT_START=fnpkg): one SccFnPkg (the non-PCI part l is
// empty: no rate word, a unit reads time through a kernel routine), then the
// lines as in version 4: L, then (slot, line) per line, with the count word
// even when L = 0. n_words = kSccFnPkgWords + 1 + 2L.
constexpr uint64_t kSccStartVersionFnPkgLines = 5;
// PROVISIONAL (no compiler reads it yet): a window start
// of TWO functions (x64 stub, RAW_UNIT_START=fnpkg2): SccFnPkg of the first
// function, SccFnPkg of the second, then the lines as in version 5: L, then
// (slot, line) per line: the first function's line, the second's (with
// RAW_UNIT_LINES=1), then the timer line. n_words = 2 * kSccFnPkgWords + 1 +
// 2L. devobj_lo/devobj_hi span both device objects (adjacent). The layout
// may change before the language side (a WeakCore window start of two
// packages) exists.
constexpr uint64_t kSccStartVersionFnPkg2Lines = 6;
constexpr uint64_t kSccStartHeaderBytes = 64;

struct SccStartBlock {
  alignas(64) uint64_t magic;  // kSccStartMagic
  uint64_t version;            // kSccStartVersion
  uint64_t n_words;            // the length of words[]; 0 without a start argument
  uint64_t devobj_lo;          // the kernel's device objects lie in [devobj_lo,
  uint64_t devobj_hi;          //   devobj_hi); compiled code does not read these
  uint64_t reserved[3];        // 0
  uint64_t words[];            // the start argument's words
};
static_assert(offsetof(SccStartBlock, magic) == 0);
static_assert(offsetof(SccStartBlock, version) == 8);
static_assert(offsetof(SccStartBlock, n_words) == 16);
static_assert(offsetof(SccStartBlock, devobj_lo) == 24);
static_assert(offsetof(SccStartBlock, devobj_hi) == 32);
static_assert(offsetof(SccStartBlock, reserved) == 40);
static_assert(offsetof(SccStartBlock, words) == kSccStartHeaderBytes);
static_assert(alignof(SccStartBlock) == 64);

/* ----------------------------------------------------------------------
 * A function package: one PCI function, as words of the start argument
 *
 * The word order below is agreed with the language side: it is WeakCore's
 * TermStartP.fnPkgTy, in its windows release. Interrupt lines follow cfg
 * (start version 5), and the 57 words here keep their places.
 *
 * What the kernel fills in, and vouches for (nothing checks it):
 * - dev: the address of the kernel's device object for this function.
 *   Non-zero. Device objects never move.
 * - bar[i][k]: piece k of memory BAR i. A piece is a window onto the BAR
 *   outside the MSI-X table and pending-bit array, which the kernel cuts
 *   out by exact byte ranges, so a BAR has at most three pieces. bar_off is
 *   the piece's offset within its BAR. A piece's base is a multiple of 8.
 * - A 64-bit BAR sits in the slot of its lower number. Its upper slot,
 *   absent BARs, port I/O BARs and unused pieces are {0, 0, 0}: an empty
 *   window with base 0.
 * - cfg: the function's 4096 bytes of configuration space (its ECAM page),
 *   read-only for the program. Its base is a multiple of 4096.
 * - For every window, base + len is less than 2^64. All windows of a start
 *   are pairwise disjoint, and windows of different devices do not overlap.
 * - Mappings: BAR pieces uncached, non-executable, readable and writable,
 *   prefetchable BARs included (never write-combining or write-back); the
 *   configuration window uncached, non-executable, read-only. One
 *   exception: the kernel maps whole 4 KiB pages, and a page that holds any
 *   byte of the MSI-X table or PBA is not mapped at all, so the bytes of a
 *   piece that share such a page (the piece's length is cut by exact bytes)
 *   fault when accessed. By PCIe no other register of the function may
 *   share a naturally aligned 4 KiB range with an MSI-X structure (PCIe 6.0,
 *   MSI-X Table and PBA Structures), so a program that touches only the
 *   function's registers never meets them.
 * -------------------------------------------------------------------- */

typedef uint64_t SccDevHandle;  // the address of a device object

struct SccWindow {
  uint64_t base;  // virtual address of the first byte
  uint64_t len;   // length in bytes; 0 for an empty window
};

struct SccBarPiece {
  SccWindow w;
  uint64_t bar_off;  // offset of w.base within its BAR
};

constexpr uint64_t kSccPciBars = 6;
constexpr uint64_t kSccPiecesPerBar = 3;
constexpr uint64_t kSccCfgWindowBytes = 4096;
constexpr uint64_t kSccBarPieceAlign = 8;
constexpr uint64_t kSccCfgWindowAlign = 4096;

struct SccFnPkg {
  SccDevHandle dev;
  SccBarPiece bar[kSccPciBars][kSccPiecesPerBar];
  SccWindow cfg;
};
constexpr uint64_t kSccFnPkgWords = 57;
static_assert(sizeof(SccWindow) == 16);
static_assert(sizeof(SccBarPiece) == 24);
static_assert(offsetof(SccFnPkg, bar) == 8);
static_assert(offsetof(SccFnPkg, cfg) == 8 * (1 + 6 * 3 * 3));
static_assert(sizeof(SccFnPkg) == 8 * kSccFnPkgWords);
static_assert(alignof(SccFnPkg) == 8);

/* ----------------------------------------------------------------------
 * The carved virtio-net package: one modern virtio-net function as 9
 * register handles (start version 2)
 *
 * PROVISIONAL until WeakCore answers whether its device-start check accepts
 * a package of carved register handles (open question W3); the layout or
 * its version may change with the answer.
 *
 * The start type, in the language's notation, with the words in order:
 *
 *   exists d. Dev[d]
 *     * Blk[d, 4, 32, rw, 4]    features:   common + 0x00
 *     * Blk[d, 2, 16, rw, 2]    msix_num:   common + 0x10
 *     * Blk[d, 2,  8, rw, 1]    status_gen: common + 0x14
 *     * Blk[d, 5, 16, rw, 2]    queue:      common + 0x16
 *     * Blk[d, 6, 32, rw, 4]    queue_addr: common + 0x20
 *     * Reg[d, 8, ro]           isr:        the ISR status byte
 *     * Blk[d, 6,  8, ro, 1]    mac:        device configuration + 0
 *     * Blk[d, 2, 16, wo, 4]    notify:     the notification structure
 *
 * "common" is the function's common configuration structure (virtio 1.2,
 * 4.1.4.3); the blocks cut it at its fields: device_feature_select,
 * device_feature, driver_feature_select, driver_feature; msix_config,
 * num_queues; device_status, config_generation; queue_select, queue_size,
 * queue_msix_vector, queue_enable, queue_notify_off; queue_desc,
 * queue_driver, queue_device as low and high halves. The MAC address is
 * the first 6 bytes of device configuration (5.1.4). Queue k's notify
 * register is at notify + k * 4, which is where the device puts it only if
 * its queue_notify_off for queue k is k (the driver checks that) and its
 * notify_off_multiplier is kSccVirtioNetNotifyStride (the kernel refuses
 * the function otherwise, and starts no unit).
 *
 * What a handle word is, as scc's raw ABI reads it (Scc/Lower/Term.lean,
 * the device register operations mmioRD, mmioWD and regAtD):
 * - Dev[d]: compiled code never reads it. The kernel puts the address of
 *   its device object for the function there (SccDevHandle; non-zero, never
 *   moves, inside [devobj_lo, devobj_hi) of the start block).
 * - Reg[d, w, acc]: the virtual address of the register. An access is one
 *   load or store of w bits at that address, nothing else.
 * - Blk[d, n, w, acc, stride]: the virtual address of register 0 of the
 *   block; register k (k < n) is at word + k * stride.
 *
 * What the kernel fills in, and vouches for (nothing checks it): every
 * register address lies in the function's memory BAR, mapped uncached,
 * non-executable (on x64 not yet: the mapping functions have no NX bit),
 * readable and writable, at the register's natural alignment; the blocks
 * do not overlap one another; the device decodes memory accesses. The
 * device may master the bus, but only through the IOMMU, whose domain for
 * it maps nothing but the device memory the unit maps (devmem_x64.h).
 * -------------------------------------------------------------------- */

constexpr uint64_t kSccVirtioNetNotifyStride = 4;

struct SccVirtioNetPkg {
  SccDevHandle dev;
  uint64_t features;    // 4 x 32 bits, stride 4
  uint64_t msix_num;    // 2 x 16 bits, stride 2
  uint64_t status_gen;  // 2 x 8 bits, stride 1
  uint64_t queue;       // 5 x 16 bits, stride 2
  uint64_t queue_addr;  // 6 x 32 bits, stride 4
  uint64_t isr;         // 8 bits, read-only (a read clears it)
  uint64_t mac;         // 6 x 8 bits, stride 1, read-only
  uint64_t notify;      // 2 x 16 bits, stride kSccVirtioNetNotifyStride,
                        // write-only
};
constexpr uint64_t kSccVirtioNetPkgWords = 9;
static_assert(sizeof(SccVirtioNetPkg) == 8 * kSccVirtioNetPkgWords);
static_assert(offsetof(SccVirtioNetPkg, isr) == 8 * 6);
static_assert(offsetof(SccVirtioNetPkg, notify) == 8 * 8);

// The fields' offsets within common configuration (virtio 1.2, 4.1.4.3).
constexpr uint64_t kVirtioCommonFeatures = 0x00;
constexpr uint64_t kVirtioCommonMsixNum = 0x10;
constexpr uint64_t kVirtioCommonStatusGen = 0x14;
constexpr uint64_t kVirtioCommonQueue = 0x16;
constexpr uint64_t kVirtioCommonQueueAddr = 0x20;

/* ----------------------------------------------------------------------
 * The carved RTL8168 package: one Realtek RTL8168 function (10ec:8168) as
 * 17 register handles and the time-stamp counter's rate (start version 3)
 *
 * PROVISIONAL, as the virtio-net package (W3), and also until the windows
 * layout replaces both; the layout or its version may change.
 *
 * The start type, in the language's notation, with the words in order
 * (offsets within the function's register BAR, BAR 2):
 *
 *   exists d. Dev[d]
 *     * Blk[d, 6, 32, rw, 4]    mac_mar:       0x00  MAC0, MAC4, MAR0, MAR4,
 *                                                     CounterAddr low, high
 *     * Blk[d, 2, 32, rw, 4]    tx_desc:       0x20  TxDescStartAddr low, high
 *     * Blk[d, 2,  8, rw, 1]    chip_cmd:      0x37  ChipCmd, TxPoll
 *     * Blk[d, 2, 16, rw, 2]    intr:          0x3c  IntrMask, IntrStatus
 *     * Blk[d, 2, 32, rw, 4]    tx_rx_config:  0x40  TxConfig, RxConfig
 *     * Reg[d,  8, rw]          cfg9346:       0x50
 *     * Reg[d,  8, ro]          phy_status:    0x6c
 *     * Blk[d, 2, 32, rw, 4]    eri:           0x70  ERIDR, ERIAR
 *     * Reg[d, 32, rw]          ephyar:        0x80
 *     * Reg[d, 32, rw]          ocpdr:         0xb0  MAC OCP data
 *     * Reg[d, 32, rw]          gphy_ocp:      0xb8  PHY OCP
 *     * Reg[d, 16, rw]          rx_max_size:   0xda
 *     * Blk[d, 2, 16, rw, 2]    cplus_cmd:     0xe0  CPlusCmd, IntrMitigate
 *     * Blk[d, 2, 32, rw, 4]    rx_desc:       0xe4  RxDescAddr low, high
 *     * Reg[d,  8, rw]          max_tx_packet: 0xec  MaxTxPacketSize
 *     * Reg[d, 32, rw]          misc:          0xf0  MISC
 *     * Int                     ticks_per_second
 *
 * The handle words are as in the virtio-net package (above), and so is
 * what the kernel vouches for, with BAR 2 as the memory BAR; the blocks are
 * disjoint and name every register once. ticks_per_second is an ordinary
 * integer: the rate of the time-stamp counter (x64: rdtsc) in ticks per
 * second, as the kernel measured it at boot; non-zero. The kernel writes no
 * device register before the unit runs (no reset, no ERI, EPHY or OCP
 * access); the unit initialises the chip.
 * -------------------------------------------------------------------- */

struct SccRtl8168Pkg {
  SccDevHandle dev;
  uint64_t mac_mar;           // 6 x 32 bits, stride 4
  uint64_t tx_desc;           // 2 x 32 bits, stride 4
  uint64_t chip_cmd;          // 2 x 8 bits, stride 1
  uint64_t intr;              // 2 x 16 bits, stride 2
  uint64_t tx_rx_config;      // 2 x 32 bits, stride 4
  uint64_t cfg9346;           // 8 bits
  uint64_t phy_status;        // 8 bits, read-only
  uint64_t eri;               // 2 x 32 bits, stride 4
  uint64_t ephyar;            // 32 bits
  uint64_t ocpdr;             // 32 bits
  uint64_t gphy_ocp;          // 32 bits
  uint64_t rx_max_size;       // 16 bits
  uint64_t cplus_cmd;         // 2 x 16 bits, stride 2
  uint64_t rx_desc;           // 2 x 32 bits, stride 4
  uint64_t max_tx_packet;     // 8 bits
  uint64_t misc;              // 32 bits
  uint64_t ticks_per_second;  // an integer, not a handle
};
constexpr uint64_t kSccRtl8168PkgWords = 18;
static_assert(sizeof(SccRtl8168Pkg) == 8 * kSccRtl8168PkgWords);
static_assert(offsetof(SccRtl8168Pkg, dev) == 8 * 0);
static_assert(offsetof(SccRtl8168Pkg, mac_mar) == 8 * 1);
static_assert(offsetof(SccRtl8168Pkg, tx_desc) == 8 * 2);
static_assert(offsetof(SccRtl8168Pkg, chip_cmd) == 8 * 3);
static_assert(offsetof(SccRtl8168Pkg, intr) == 8 * 4);
static_assert(offsetof(SccRtl8168Pkg, tx_rx_config) == 8 * 5);
static_assert(offsetof(SccRtl8168Pkg, cfg9346) == 8 * 6);
static_assert(offsetof(SccRtl8168Pkg, phy_status) == 8 * 7);
static_assert(offsetof(SccRtl8168Pkg, eri) == 8 * 8);
static_assert(offsetof(SccRtl8168Pkg, ephyar) == 8 * 9);
static_assert(offsetof(SccRtl8168Pkg, ocpdr) == 8 * 10);
static_assert(offsetof(SccRtl8168Pkg, gphy_ocp) == 8 * 11);
static_assert(offsetof(SccRtl8168Pkg, rx_max_size) == 8 * 12);
static_assert(offsetof(SccRtl8168Pkg, cplus_cmd) == 8 * 13);
static_assert(offsetof(SccRtl8168Pkg, rx_desc) == 8 * 14);
static_assert(offsetof(SccRtl8168Pkg, max_tx_packet) == 8 * 15);
static_assert(offsetof(SccRtl8168Pkg, misc) == 8 * 16);
static_assert(offsetof(SccRtl8168Pkg, ticks_per_second) == 8 * 17);

// The registers' offsets within BAR 2, in the package's order.
//
// RTL_CHIP=8125 (build.sh): the same package, the same start type and
// version, filled for an RTL8125 (10ec:8125), whose interrupt registers
// are 32 bits wide at other offsets and whose transmit doorbell moved
// (Linux drivers/net/ethernet/realtek/r8169_main.c, enum rtl8125_registers:
// IntrMask_8125 0x38, IntrStatus_8125 0x3c, TxPoll_8125 0x90; rtl_irq_disable,
// rtl_get_events, rtl_ack_events and rtl8169_doorbell access them as 32, 32,
// 32 and 16 bits). Three blocks are placed differently, every block still
// disjoint, and each register is reached at its own width:
//   chip_cmd  0x36: word 1 is ChipCmd 0x37; word 0 (0x36) is not used;
//   intr      0x90: word 0 is TxPoll_8125, 16 bits; word 1 (0x92) is not used;
//   eri       0x38: IntrMask_8125 and IntrStatus_8125, 32 bits each.
// A unit for it (Scc/Test/rtl/rtl_p8125.u) knows this; a unit written for
// the RTL8168 does not, and must not be given this package.
constexpr uint64_t kRtl8168RegMacMar = 0x00;
constexpr uint64_t kRtl8168RegTxDesc = 0x20;
#if defined(KRAKEN_RTL_CHIP) && KRAKEN_RTL_CHIP == 0x8125
constexpr uint64_t kRtl8168RegChipCmd = 0x36;
constexpr uint64_t kRtl8168RegIntr = 0x90;
#else
constexpr uint64_t kRtl8168RegChipCmd = 0x37;
constexpr uint64_t kRtl8168RegIntr = 0x3c;
#endif
constexpr uint64_t kRtl8168RegTxRxConfig = 0x40;
constexpr uint64_t kRtl8168RegCfg9346 = 0x50;
constexpr uint64_t kRtl8168RegPhyStatus = 0x6c;
#if defined(KRAKEN_RTL_CHIP) && KRAKEN_RTL_CHIP == 0x8125
constexpr uint64_t kRtl8168RegEri = 0x38;
#else
constexpr uint64_t kRtl8168RegEri = 0x70;
#endif
constexpr uint64_t kRtl8168RegEphyar = 0x80;
constexpr uint64_t kRtl8168RegOcpdr = 0xb0;
constexpr uint64_t kRtl8168RegGphyOcp = 0xb8;
constexpr uint64_t kRtl8168RegRxMaxSize = 0xda;
constexpr uint64_t kRtl8168RegCplusCmd = 0xe0;
constexpr uint64_t kRtl8168RegRxDesc = 0xe4;
constexpr uint64_t kRtl8168RegMaxTxPacket = 0xec;
constexpr uint64_t kRtl8168RegMisc = 0xf0;

#endif  // KRAKEN_EFI_START_H_
