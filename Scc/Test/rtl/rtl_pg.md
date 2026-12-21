# rtl_pg: outgoing ping from the board's RTL8168 (untrusted test, stage R-pg)

`rtl_pg.u` is `rtl_p.u` (stage R-p) plus echo requests sent by the unit: after the peer's ARP
reply, 8 ICMP echo requests (identifier 0x4b50, 56 data bytes) to `peerIp()`, then the line
`ping: sent NNNN replies NNNN` (hex counts) and exit status 0.  A plain rtl8168 image: no gfx.

## Board image without scc (the committed unit)

    RAW_UNIT=$PWD/Scc/Test/rtl/board/rtl_pg RAW_UNIT_START=rtl8168 RTL_FUNCTION=02:00.0 \
      bash runtime/efi/build.sh x64          # -> .lake/efi/x64/esp.img

`board/rtl_pg` is the linked unit of `board/rtl_pg_x64.s` (scc output of rtl_pg.u with its own
constants; `as`, then `ld` as below).  Not through `make -C Scc/Test/rtl board`: its rawcheck
step expects 17 kabi slots (below).

## Build (x64, from the tree root; scc with 24 kabi slots)

    cd Scc/Test/rtl
    $SCC --host raw --start rtl8168 --arch x64 -I ../ping -I . -o /tmp/rtl_pg.s rtl_pg.u
    as -o /tmp/rtl_pg.o /tmp/rtl_pg.s
    ld -static -T board/raw.ld -z max-page-size=65536 -z noexecstack -o /tmp/rtl_pg /tmp/rtl_pg.o
    cd ../../.. && RAW_UNIT=/tmp/rtl_pg RAW_UNIT_START=rtl8168 RTL_FUNCTION=02:00.0 \
      bash runtime/efi/build.sh x64          # -> .lake/efi/x64/esp.img

`board/rawcheck.py` at this revision expects 17 slots and reports 4 FAIL lines for a 24-slot
unit (slot count and the slot-order symbol checks); the kernel accepts 24 (runtime_x64.h).

QEMU (TCG has no invariant TSC): the same with `TSC_CHECK_TEST=1` instead of `RTL_FUNCTION`,
and the round counts set lower (servePolls 200000, waitPolls 1000, pingGap 300, pingWait 6000).
`ping_qemu.py RTLDEV QEMU_DIR EFI_DIR ESP_IMG SMOKE_PY WORK CASE` runs the image behind
the rtldev model with a peer on QEMU's hub; CASE answer | silent | nopeer | dup (see its header).

## Board operator setup

- Peer laptop wired directly (or via a plain switch) to the board's RTL8168 port (02:00.0).
- Laptop interface: static 10.0.2.2/24, no other address on that link; e.g.
  `sudo ip addr add 10.0.2.2/24 dev <if> && sudo ip link set <if> up`.
- Allow ICMP echo requests in and replies out on that interface (most hosts do by default;
  check `sysctl net.ipv4.icmp_echo_ignore_all` = 0 and the firewall).
- Optional: `sudo tcpdump -ni <if> 'icmp or arp'` to watch 8 requests and 8 replies.
- PASS: `rx peer <laptop MAC>`, 8 `tx ping`/`rx pong` pairs, `ping: sent 0008 replies 0008`,
  status 0, `dmar: faults at the unit's end: 0`.  Peer silent: `replies 0000`, status 0.
