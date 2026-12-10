# rtldev: QEMU model of the board's RTL8168h NIC (vfio-user)

Out-of-process model of the board's Realtek RTL8168h (10ec:8168 rev 0x15,
XID 0x541; Linux `RTL_GIGA_MAC_VER_46`, FreeBSD `RL_HWREV_8168H`) for QEMU's
`vfio-user-pci`, built like `tools/gfxdev`. Untrusted tooling: nothing here is
under `tools/trusted_check.sh`'s filter.

Stages S0-S3: PCI function, register window, indirect register families,
PHY, link and the link-change interrupt; the TX and RX engines with their
offloads, the counter block and DMA through vfio-user; the link to the
QEMU hub; the review option `--txpoll-drop-busy` (S4b) and the single-fetch
test `--rx-rewrite`. Not yet: our own guest and its tests (S4), the Linux
check (S5).

## Build and test

    make -C tools/rtldev -j4        # build/rtldev, build/unit
    make -C tools/rtldev test       # host unit tests (no QEMU)
    KRAKEN_QEMU_DIR=DIR tools/rtldev/board_check.sh [BOARD_TREE]

Needs gcc and, for `board_check.sh`, a QEMU 11.0.5 build from the public
sources with `vfio-user-pci` and the board check's build tools (see
`runtime/efi/build.sh`). libvfio-user (public 0b28d205, unmodified) and
json-mini are compiled from `tools/gfxdev/third_party`; nothing is copied.
`make test` runs the firmware test against
`/lib/firmware/rtl_nic/rtl8168h-2.fw` (`FW=` to change; skipped if absent).

## Run

    build/rtldev --socket /tmp/r.sock [--strict] [--mac 02:..] \
        -- qemu-system-x86_64 -M q35,memory-backend=m0 -m 256M \
           -object memory-backend-memfd,id=m0,size=256M,share=on \
           -device pcie-root-port,id=rp1,chassis=1,slot=1 \
           -device '{"driver":"vfio-user-pci","bus":"rp1","socket":{"type":"unix","path":"/tmp/r.sock"}}' ...

rtldev starts the command after its socket listens and exits with the
command's status, or 3 on a strict-mode violation (after terminating the
command).

| Option | Meaning |
|---|---|
| `--strict` | exit 3 on any access outside the driver envelope (below); default: log it and go on |
| `--mac` | MAC0-5 at reset; default `02:00:00:81:68:00`, a locally administered address (decision D3; the board's addresses are not in this tree) |
| `--irq-unmask-edge on\|off` | whether an IntrMask write that unmasks an already-set status bit sends a message (default `off`, decision 20) |
| `--an-delay-ms N` | time from negotiation start to link up (default 50) |
| `--flag-busy-reads N` | the indirect families' flag reads "not done" N times before it flips (default 0) |
| `--no-partner` | no link partner: the link stays down |
| `--net PATH` | connect to QEMU's `-netdev stream,server=on,addr.type=unix,addr.path=PATH` (peered with a hubport); retried every 100 ms; the connection is the link partner (the link goes down when it closes) |
| `--tx-sync` | process a TxPoll or counter command inside the MMIO write instead of after it (DMA then needs `memory-backend-memfd,share=on`) |
| `--no-io-bar` | do not declare BAR0 |
| `--txpoll-drop-busy US` | a TX pass that sends a frame keeps the engine busy for US microseconds (TxConfig and MCU then read "not empty") and raises TxOK at its end; a TxPoll meanwhile is dropped and logged, not refused (M:5261-5265, "TxPoll requests are lost when the Tx packets are too close"). A driver must kick again on TX completion while it has descriptors the chip still owns. The summary adds the number dropped |
| `--intx-only` | the function without its MSI and MSI-X capabilities (PM links to PCIe, PCIe ends the list; `src/cfg.c`): INTx only, so a driver that needs a message interrupt must refuse it. The "listening" line says `irq=intx-only` |
| `--coalesce N[:US]` | interrupt coalescing as a test (D11 a; IntrMitigate 0xE2 stays a stored register): RxOK's message is held until N frames have set it since the status went pending, or US microseconds after the first (N 1 with US: a pure holdoff; N > 1 without US waits for N frames however long). IntrStatus is set at once. Another unmasked bit sends at once and takes the held message with it; a held message whose status was acknowledged first, or is masked when due, is dropped and logged. The summary adds sent/dropped (unit test 12) |
| `--rx-race N[:US]` | the acknowledge race (D11 b): every N-th frame from the wire is held and written to the ring inside the driver's next IntrStatus write, after its write-one-to-clear, so RxOK is pending again (and a message goes out) before the driver's next read; frames behind a held one wait with it, in order; without such a write within US microseconds (default 1000000) they are delivered then, logged "late". The DMA happens inside the MMIO write (needs `memory-backend-memfd,share=on`, as `--tx-sync`). The summary adds hits/late (unit test 13) |
| `--rx-slot-check` | mutant hooks M1 and M6 for a receive pool: each received frame's descriptors are checked against the slot table (logged "rx-slot E <- ADDR"); a slot armed again with the address of its last frame (the address words not rewritten, M1) or a buffer overlapping one armed (OWN set) at another slot (M6) is a refusal. Only for drivers that give every arm a fresh buffer: a fixed buffer per slot (rtl_p) is M1 at the first wrap. The summary adds the counts (unit test 14) |
| `--tx-race N[:US]` | the acknowledge race for send completion (TxOK twin of `--rx-race`): every N-th TX pass is held (its descriptors keep OWN, TxConfig/MCU report the queue busy) and runs (wire, write-back, TxOK) inside the driver's next IntrStatus write, after its write-one-to-clear, so TxOK is pending right after the acknowledge; without such a write within US microseconds (default 1000000) it runs then, logged "late". DMA inside the MMIO write, as `--rx-race`. The summary adds passes/hits/late (unit test 15) |
| `--rx-race N[:US]:pre`, `--tx-race N[:US]:pre` | the acknowledge-value hazard: the held work runs inside an IntrStatus write BEFORE its write-one-to-clear is applied, and only at a write while the work's own bit (RxOK, TxOK) is clear, i.e. the driver woke for another event; else at the time limit ("late"). An acknowledge of the whole mask clears the new bit (the scan must find the work by its descriptor); an acknowledge of only the bits read leaves it pending, so with `--irq-unmask-edge off` no later event sends a message and the driver sleeps (unit test 15e) |
| `--zc-check[=ro]` | zero-copy evidence (DEC4 (c)): every RX delivery records the slot's buffer by its host address (memfd-shared guest memory, so one buffer under two IOVAs, as lend and devMapO may map it, is one key; the bus address when the host cannot tell); every TX frame's first buffer is looked up: "zc: tx desc J from rx slot K" or "from non-rx buffer"; sending from a slot whose descriptor is armed again (OWN set) is a refusal. `ro`: the device's write access to each TX buffer is probed by writing its first byte back unchanged, through the DMA region permissions QEMU registered from the IOMMU mapping: "read-only" or "writable". The summary adds the counts (unit test 18) |
| `--tx-hold US\|never` | every TX pass waits US microseconds after its TxPoll (OWN stays set meanwhile; frames arriving then go to the RX ring as usual: "receive during a pending send"); `never`: no TX pass ever runs, a send that never completes (unit test 16) |
| `--rdu-relatch` | RxDescUnavail re-latching: while RE is on and the descriptor at the receive index has OWN clear, RxOverflow (0x10) is latched again when RE is turned on and after every IntrStatus acknowledge, so a driver that unmasks 0x10 and turns RE on before it arms its ring gets one message per acknowledge (the board's 8168h did this). Without it the model raises 0x10 only for a frame that finds no descriptor. The summary says how many re-latches there were and how many found 0x10 in IntrMask (`rdu-relatch: N re-latch(es), M with RxOverflow in IntrMask`) |
| `--tx-noirq` | a lost send-complete interrupt: TX passes run and write back, but TxOK is never set and no message is sent for it. An interrupt-driven driver with no timer must then not report success (unit test 16) |
| `--irq-at {r\|w\|p}OFF:N:BITS` | deterministic wake injection, up to 4, each once: right after the N-th read (`r`) or write (`w`) at window offset OFF, BITS are set in IntrStatus as by the chip (a message if that makes IntrStatus & IntrMask non-zero). `p` counts only reads that returned a bit set in IntrMask: with OFF 0x3e that is the driver's wake read, so BITS land between its read and its acknowledge (an acknowledge of only the bits read leaves them pending, and with `--irq-unmask-edge off` no later event sends a message). Use for error-bit wakes (RxErr 0x02, TxErr 0x08, RxDescUnavail 0x10) and spurious wakes. The summary adds matches/fired (unit test 17) |
| `--rx-rewrite OFF:VAL[:US\|:arm]` | test of the driver's single fetch: US microseconds (default 0) after each received frame's write-back, or once the driver has armed its descriptor again (`arm`), byte OFF of the frame := VAL; each rewrite is logged with opts1 as it then reads. This breaks the RX write window on purpose |
| `--verbose` | log every register and configuration write |

## The function

Configuration space is the board's (`lspci -xxxx` of 01:00.0) made into a
reset image (`src/cfg_board.h`, which lists each change): memory decoding
off, DevCtl 0x2010 and Link Control 0x0140 (Common Clock, Clock PM, ASPM
off) as the board firmware leaves them, MSI-X disabled, the serial number
zeroed, the Linux-written LTR/L1SS values back to 0. Capabilities PM, MSI (1 vector),
PCIe, MSI-X (4 vectors, table BAR4+0, PBA BAR4+0x800), AER, VC, DSN, LTR,
L1SS; the vendor bytes at 0x700-0xfff are kept and stored as written.
BAR0 is I/O 256 bytes, BAR2 memory 4 KiB (the register window), BAR4 memory
16 KiB (MSI-X; QEMU emulates the table, the PBA reads 0). Interrupts go to
whichever of MSI-X vector 0, MSI or INTx the guest enabled; INTx is sent as
an edge (libvfio-user has no deassert). With `--intx-only` the MSI and MSI-X
capabilities are left out of the list and their bytes read 0 (unit test 11).

## The hub link

With `--net PATH`, QEMU runs

    -netdev stream,id=rtl0,server=on,addr.type=unix,addr.path=PATH
    -netdev hubport,id=p0,hubid=0,netdev=rtl0

(the shape of the hub harness's injection port) and rtldev is the NIC behind that hubport. Frames on the
socket are a 4-byte big-endian length and the frame, without FCS: QEMU
sends `htonl(size)` then the bytes (QEMU 11.0.5 `net/stream_data.c:34-41`)
and the harness sends `len(frame).to_bytes(4, "big") + frame`
(`qemu_hub.py:115`). `src/net.c` parses this; unit test 10 feeds it the
bytes QEMU sent in a recording (`test/stream_rec.h`, made by
`test/record_stream.py`, which injects three frames into one stream port
of a hub and records what QEMU writes to another).

## What is modelled

- **Window** (`src/regs.c`): MAC0-5 (written only with Cfg9346 unlocked),
  MAR, ChipCmd with the reset command, IntrMask/IntrStatus (write one to
  clear), TxConfig with XID 0x541 and the queue-empty bit, RxConfig (bit 17
  reads back set, as the board's chip returns 0x0002cf00 for 0xcf00), the MCU
  status bits the drivers poll, PHYstatus from the PHY, and the stored-only
  registers of the design's table.
- **Interrupt rule**: a message when (IntrStatus & IntrMask) goes from zero
  to non-zero because a status bit is set; on an unmasking IntrMask write
  only with `--irq-unmask-edge=on`.
- **Indirect families** (`src/indirect.c`): ERI (EXGMAC type, byte masks;
  0xe0/0xe4 mirror MAC0-5), MAC OCP (no flag), PHY OCP, EPHY, CSI (to this
  function's configuration space) and PHYAR, with the flag protocol (a write
  command sets bit 31 until done, a read command sets it when ready).
- **PHY** (`src/phy.c`): one OCP word store reached through GPHY_OCP and
  through PHYAR (page 0 only, below). ID 0x001c/0xc800, no 2.5G ability,
  BMCR reset (self-clearing, restores defaults), power-down, restart, forced
  speed; the parameter port 0xa436/0xa438; the firmware patch handshake
  (0xb820 bit 4 makes 0xb800 bit 6 read 1).
- **Link**: up `--an-delay-ms` after reset, restart or power-up while a
  partner is present; the partner advertises 10/100/1000 full/half and
  symmetric pause. Link changes update BMSR, ANLPAR, STAT1000, PHYSR and
  PHYstatus and raise LinkChg.

- **TX** (`src/ring.c`): a TxPoll write (TE set) leaves the ring for after
  the access (`--tx-sync`: inside it). The engine walks from its index to
  the first descriptor the driver owns; a frame is FirstFrag .. LastFrag,
  every descriptor of it owned by the chip. All its data is read before any
  write-back; then OWN and the length (bits 15:0) are cleared in each of
  its descriptors (the other bits as written), and RingEnd wraps the index
  to 0. The length is cleared as the board's RTL8168h does: a descriptor
  armed as 0xb000002a came back as 0x30000000 (board run of the R-b unit,
  "err 30000000"; Linux reads only OWN). Offloads, all on the
  first descriptor's words: checksum v2 (opts2 IPv4 29, IPv6 28, TCP 30,
  UDP 31, L4 offset in 27:18), TCP segmentation in the Linux v2 form only
  (decision D2: opts1 GTSENV4 26 / GTSENV6 25, TCP offset 24:18, MSS in
  opts2 28:18), VLAN insertion (opts2 bit 17, TCI byte-swapped in 15:0),
  padding to 60 bytes. TxOK once per run that sent a frame. TxConfig bit
  11 and MCU bits 5:4 read "empty" unless a TxPoll waits.
- **RX**: with RE set, a frame from the hub passes the filter (RxConfig
  accept bits; multicast through MAR, hash bit b = top 6 bits of
  ether_crc in MAR byte 7 - (b >> 3), bit b & 7, the image both drivers
  write); VLAN stripping (CPlusCmd bit 6: opts2 bit 16 + byte-swapped TCI);
  checksum status (CPlusCmd bit 5, below); the FCS appended; written into
  as many owned descriptors as it needs (FirstFrag on the first, LastFrag,
  the status and the whole length with FCS on the last, the bytes it holds
  in each other one); RingEnd kept; RxOK.
- **RX checksum status** (decision D1, one layout): opts1 PID1 bit 18 =
  UDP, PID0 bit 17 = TCP, both = other IP, IPFail 16, UDPFail 15, TCPFail
  14 (Linux r8169_main.c:690-707), plus opts2 bit 30 IPv4 / bit 31 IPv6,
  which FreeBSD's DESCV2 path reads (if_re.c:2370-2378). This corrects the
  design's 1.12 item 1: the two drivers do not conflict. FreeBSD shifts the
  status word right by one for the 8169 family before testing it
  (if_re.c:2263-2264), so its PROTOID 17:16 and fail bits 15/14/13
  (if_rlreg.h:715-720) are Linux's bits 18:17 and 16/15/14 on the device;
  unit test 6 decodes every case both ways.
- **Counters**: a dump (CounterAddrLow bit 3) writes the 64-byte block
  (tx/rx packets, rx missed, rx unicast/broadcast/multicast; the rest 0) to
  CounterAddr by DMA, a reset (bit 0) zeroes the counts; the bits read 1
  until done, which is after the access.
- **DMA**: through libvfio-user's address-to-SGL calls at the guest's bus
  addresses (IOVAs behind intel-iommu), as gfxdev does. An address that is
  not mapped is a refusal naming the descriptor and address.
  QEMU with intel-iommu hands the device one DMA region per mapping the guest
  makes, and libvfio-user's controller takes 16 (`MAX_DMA_REGIONS`): a
  driver that maps every receive buffer on its own (Scc/Test/rtl/RxPool.u,
  32 buffers besides the rings and the counter block) passes that, and the
  regions after the 16th were refused ("failed to add DMA region"), so their
  addresses read as not mapped. `src/dmaregs.c` replaces the controller,
  still empty before the context is realized, with one for 1024 regions
  (`RTL_DMA_REGIONS`); it is compiled with the library's flags for its
  private headers, and the library itself stays unmodified.

Stubbed: MAC OCP 0xc0b2 reads 0 (the board said "can't disable ASPM"),
0xdd00 reads 0; PHY 0xc426 and 0xbcdc read 0.

## The driver envelope

The model carries one table row per register offset and width either
driver uses for this chip, with the bits a write may change and a citation;
the indirect families carry lists of the addresses the drivers use. Strict
mode refuses anything else: other offsets and widths, setting bits neither
driver sets, indirect addresses outside the lists, ERI types other than
EXGMAC, malformed OCP commands, and the protocol breaks (a new indirect
command while the previous one is busy, MAC0-5 written while locked, a ring
base changed while TE/RE are set, TxPoll with TE clear). Config0-5 written
while locked are dropped and logged, not refused (I: FreeBSD sets Config1
DRVLOAD after locking, if_re.c:3394).

Deferred (decision 22), refused by strict: the BAR0 I/O mirror, PHYAR
registers 16-30 on a page other than 0, CPlusCmd bits 0 and 7.

TX and RX refusals name the descriptor and the bits: opts1 bit 27 (large
send v1, FreeBSD LGSEND / Linux TD_LSO: decision D2 keeps only the v2 form;
lax mode logs it and sends the frame unsegmented), opts1 bits 17:16 (v0
checksum bits), a frame without FirstFrag or with FirstFrag inside it, a
frame running into a descriptor the driver owns, checksum or TSO bits that
do not match the frame's headers or each other, an L4 or TCP offset other
than the headers', a TCP offset or MSS without the bit that uses it, a
zero RX buffer size, a ring with no RingEnd in 1024 entries, and any DMA to
an address that is not mapped (counter block included).

## Fidelity notes (I: inferences, to be replaced by board facts)

- PHY and MAC OCP reset words, ERI words and the MCU/Config reset bytes are
  chosen, not read from the board.
- The parameter port does not auto-increment; parameter 0xa014 is a data
  port into patch RAM whose pointer parameter 0xa012 sets. The firmware
  script writes nine words to 0xa014 after one 0xa436 write, and then writes
  0xa01a; an auto-incrementing port would overwrite 0xa01a with the fifth
  word, so a data port is the reading that fits.
- Parameters and PHY OCP words are separate spaces (the firmware writes
  parameter 0xb820 and later reads OCP 0xb820; their relation is unknown).
- ChipCmd reset clears TE/RE, IntrMask and IntrStatus and keeps the rest;
  it and a write of a ring base restart that ring at entry 0 (the drivers
  write the bases only after a reset with TE/RE clear, r8169_main.c:3079-3092,
  if_re.c:3252-3258).
- TX: an L4 offset of 0 with a checksum bit (FreeBSD sets none,
  if_re.c:2905-2913) makes the model find L4 from the IP header; how the
  silicon finds it is not documented. IPv6 extension headers are not
  walked. Padding is applied after the VLAN tag is inserted. The
  per-segment TSO rules (IP length, IPv4 id + n, sequence + n * MSS, FIN and
  PSH on the last segment only, CWR on the first only) are the usual TSO
  contract (Linux's software GSO does the same), not documented for the
  chip. Frames above the programmed MTU are sent (MaxTxPacketSize is
  stored only). The TX status bits FreeBSD reads (if_rlreg.h:686-692) stay
  0.
- RX: a frame with no owned descriptor (or too few for all of it) is
  dropped, MissedPkt and the rx-missed count go up and RxOverflow is
  raised; neither driver's source says what the silicon raises. Frames
  shorter than 60 bytes from QEMU are padded to 60 before the FCS, as a
  sender on a wire would have. A frame longer than RxMaxSize (when
  non-zero) or than the 14-bit length field is dropped and counted as an
  RX error. An IPv4 fragment is reported as "IP", with no L4 check. No RX
  error bits (RxRES, CRC, runt) are ever set.
- Frames move at once: no FIFO, no interrupt mitigation, no wire time.

## The board check under QEMU

`board_check.sh` builds the runtime's board IOMMU check
(`BOARD_IOMMU_CHECK=1 BOARD_COUNTDOWN_S=2`, default device 10ec:8168) and
runs it with rtldev (`--strict`) on the three machines of
`qemu_smoke.py --board-check`, rtldev in place of virtio-net: the shared
unit (I6 refusal, DMA test not run) and the separate unit in both caching
modes (I18 PASS, C10 PASS, and C14 PASS: the xHCI through the runtime's
device memory, then blocked after the unmap). It also checks A1-A7 against
what rtldev holds, and accepts the counts in hex (older runtimes) or
decimal (newer ones). Run it against a runtime tree with the device-memory
check (BOARD_TREE).

- QEMU's firmware turns on I/O and memory decoding for the function (A1
  command 0003), unlike the board's, so A2-A5 show the model's registers
  instead of "memory decoding off: skipped".
- With `caching-mode=off`, QEMU cannot map DMA for any VFIO device behind
  intel-iommu: when the check turns translation on, QEMU stops with
  "device ... requires caching mode" (QEMU 11.0.5
  hw/i386/intel_iommu.c:4107-4112). The script reports that run as
  QEMU-LIMIT when everything before it is right. The board itself has
  caching mode 0.
