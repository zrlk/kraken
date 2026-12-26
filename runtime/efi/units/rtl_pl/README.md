# rtl_pl: the packet-load unit (untrusted test unit)

A raw unit (`scc --host raw --start rtl8168`) for the DTIME_NICWAKE images: a driver thread woken by its
NIC's line while compute threads run on the same CPUs.

- **main is the driver.** It is the compiler repository's interrupt-driven RTL8168 ping `rtl_pi`
  (the rtl_pi unit of its test tree's interrupt-driven RTL8168 directory): main binds the restricted handler `wakeH`, which only
  unparks main, to the RTL8168's line with `rebind`; serve acknowledges IntrStatus (the whole mask)
  before it scans the rings, and parks whenever a round makes no progress (park keeps one permit,
  so no wake is lost). It answers ARP requests and ICMP echo requests for 10.0.2.15.
- **The compute threads:** before the device chain, main spawns `nThr()` threads that alternate
  between the dtime unit's two kinds (../dtime): warm, rounds of `warmIn` (one straight-line block
  of 64 adds), and cold, rounds of `coldSum` (a non-tail recursion `coldDepth()` deep). They run
  until main, after serve and the second counter dump, stores the stop word; each then stores its
  done word and unparks main, which parks until every done word is set. No compute thread unparks
  main while serve runs: the driver's wakes in that window are the line's only.
- **The RX ring** has `rxRing() + 1` descriptors.
- Exit status 0 after `tx done` (rtl_pi's output lines).

## Texts
`rtl_pl.w.in` is the `scc --emit-w` text of rtl_pi's source with the compute threads added (the
checked program, self-contained). `mk.sh` writes the texts below from `rtl_pl.w.in`; only the constants differ (and
`qnoack`'s one edit, and the quiet texts' four):

| text | nThr | maxReplies | servePolls | rxRing + 1 | quiet | use |
|---|---|---|---|---|---|---|
| `rtl_pl_q` | 4 | 10001 | 1000000 | 16 | no | QEMU, an injected load (the ARP reply and 10000 echo replies) |
| `rtl_pl_q4` | 4 | 4 | 240 | 16 | no | QEMU, the rtl_piw harness's ping (the ARP reply and three echoes) |
| `rtl_pl_qnoack` | 4 | 4 | 240 | 16 | no | negative control: serve never acknowledges IntrStatus, so after the first event no further interrupt comes and the parked driver is never woken again (must stall) |
| `rtl_pl_b` | 4 | 10001 | 1000000 | 256 | no | the board: `rtl_pl_q` with the 256-descriptor ring, that constant only |
| `rtl_pl_qq` | 4 | 10001 | 1000000 | 16 | yes | `rtl_pl_q`, quiet: QEMU, and the board's loaded rows on 16 descriptors |
| `rtl_pl_bq` | 4 | 10001 | 1000000 | 256 | yes | the board's loaded rows: `rtl_pl_b`, quiet |
| `rtl_pl_b1kq` | 4 | 10001 | 1000000 | 1024 | yes | the board's 1024-descriptor probe: `rtl_pl_bq` with that ring |

warmIters 20000 and coldDepth 60000 in all.

**Quiet:** serve prints no line per frame. Its five per-frame lines ("rx skip", "rx drop", "rx peer",
"tx arp", "tx echo") are four calls in scc's text (serve2: two `pLine`, one `kindLine`; serveTx: one
`kindLine`), each replaced by the unit value; "count", the tally dumps and the end lines stay. Each
print is a serial frame and screen glyphs (scc_rt_print), which at a loaded rate costs more than a
frame's service, so the loaded rows use the quiet texts and the printing texts are their control.
`rtl_pl_q` and `rtl_pl_qq` differ in those four lines only; `rtl_pl_qq`, `rtl_pl_bq` and `rtl_pl_b1kq`
in the ring constant only. 1024 descriptors is RxSlice's bound (n below 1024, a stated limit, not a
check); its 2 MiB of buffers come from the device memory pool (DEVMEM_POOL_MB, default 4).

**Limit: the 256-descriptor ring does not run under QEMU.** QEMU's vfio-user device (the compiler
repository's tools/rtldev, built on the vendored libvfio-user, whose private header sets
`MAX_DMA_REGIONS 16`) cannot map the ring's 128 buffer pages behind the IOMMU: rtldev logs "hit max
regions 16" and refuses the first DMA to an unmapped page. The QEMU texts use 16 descriptors, as
rtl_pi; their rows are function rows only (no time, and no ring-fill claim, comes from them).
`rtl_pl_b` is first booted on the board.

## Compiler
scc-x64 with sha256 `1d2b43d5a5f56b0b270b04f20e61a170bfb4216aed4fda416c2c2b545c0b5913`, built from
the compiler repository at the raw-lvb-lift tip.

```
SCC=<that scc-x64> runtime/efi/units/rtl_pl/mk.sh           # writes rtl_pl_{q,q4,qnoack,b,qq,bq,b1kq}.w, .s and the linked files
runtime/efi/units/rtl_pl/mk.sh --check                      # relinks the committed .s and compares; no compiler
SCC=<that scc-x64> runtime/efi/units/rtl_pl/mk.sh --check   # also recompiles and compares the .s
```
Linking is `as`, then `ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack`.

sha256: `rtl_pl_q` 48aa45a1917ced731c2f710d9e5769a84959b114df32918e4f4c9c8f02857bcf,
`rtl_pl_q4` 0a3217d3a6ae680ed7e406049324b2b1eb96fa6b2ccefadf1108365924345420,
`rtl_pl_qnoack` 7d7bddfdad0e29869cab98fa6e04e260e087251a8e728caa395579748341b196,
`rtl_pl_b` d5aea4a6ecc4a0d795f424c915fa60c347d9c72ad8f11117aa10eb0c75403c76,
`rtl_pl_qq` ac3cc186c40683f814cd2206f0813eaeed1226ffa8748322a2187d49ff12863b,
`rtl_pl_bq` d0e4fcc53246d4698e479098ebba5a7292b50fb37463b03a58c489c655ede7d4,
`rtl_pl_b1kq` 691d8df96a31d46af372c88d9cbc3bf877a9a2c68a65367fed21c21745b10424.

## Images
`RAW_UNIT=runtime/efi/units/rtl_pl/rtl_pl_q4 RAW_UNIT_START=rtl8168 RAW_UNIT_LINES=1` with a
`DRIVE_POLICY`; the version-4 start block with one line (15 words).
