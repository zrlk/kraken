# rtl_pl: the packet-load unit (untrusted test unit)

A product raw unit (`scc --host raw --gc lvb --start rtl8168`: the collector is on) for the DTIME_NICWAKE
images: a driver thread woken by its NIC's line while compute threads run on the same CPUs. Its magic is
SCCKABV2 (its line handler reads the CPU's mask word), so only a kernel that keeps that word runs it
(runtime_x64.h, kSccUnitKabiMagicProductGs); every other kernel refuses it at the magic.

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
`qnoack`'s one edit, the quiet texts' four, and the gc texts' two):

| text | nThr | maxReplies | servePolls | rxRing + 1 | quiet | gc | use |
|---|---|---|---|---|---|---|---|
| `rtl_pl_q` | 4 | 10001 | 1000000 | 16 | no | no | a loaded run: the ARP reply and up to 10000 echo replies to an outside peer (QEMU's peer sends RTL_PINGS, 3 by default) |
| `rtl_pl_q4` | 4 | 4 | 240 | 16 | no | no | QEMU, the rtl_piw harness's ping (the ARP reply and three echoes) |
| `rtl_pl_qnoack` | 4 | 4 | 240 | 16 | no | no | negative control: serve never acknowledges IntrStatus, so after the first event no further interrupt comes and the parked driver is never woken again (must stall) |
| `rtl_pl_b` | 4 | 10001 | 1000000 | 256 | no | no | the board: `rtl_pl_q` with the 256-descriptor ring, that constant only |
| `rtl_pl_qq` | 4 | 10001 | 1000000 | 16 | yes | no | `rtl_pl_q`, quiet: QEMU, and the board's loaded rows on 16 descriptors |
| `rtl_pl_bq` | 4 | 10001 | 1000000 | 256 | yes | no | the board's loaded rows: `rtl_pl_b`, quiet |
| `rtl_pl_b1kq` | 4 | 10001 | 1000000 | 1024 | yes | no | the board's 1024-descriptor probe: `rtl_pl_bq` with that ring |
| `rtl_pl_q4g` | 4 | 4 | 240 | 16 | no | yes | QEMU: `rtl_pl_q4` with allocating warm threads, so the collector cycles while serve runs |
| `rtl_pl_q1000g` | 4 | 1001 | 1000000 | 16 | no | yes | QEMU: `rtl_pl_q4g` for the peer at RTL_PINGS=1000, the ARP reply and 1000 echo replies, so the traffic spans several cycles |

warmIters 20000 and coldDepth 60000 in all.

**Quiet:** serve prints no line per frame. Its five per-frame lines ("rx skip", "rx drop", "rx peer",
"tx arp", "tx echo") are four calls in scc's text (serve2: two `pLine`, one `kindLine`; serveTx: one
`kindLine`), each replaced by the unit value; "count", the tally dumps and the end lines stay. Each
print is a serial frame and screen glyphs (scc_rt_print), which at a loaded rate costs more than a
frame's service, so the loaded rows use the quiet texts and the printing texts are their control.
`rtl_pl_q` and `rtl_pl_qq` differ in those four lines only; `rtl_pl_qq`, `rtl_pl_bq` and `rtl_pl_b1kq`
in the ring constant only. 1024 descriptors is RxSlice's bound (n below 1024, a stated limit, not a
check); its 2 MiB of buffers come from the device memory pool (DEVMEM_POOL_MB, default 4).

**Gc:** serve allocates a few KiB over a whole `rtl_pl_q4` run, so the heap's pace never asks for a
collection while it runs. In `rtl_pl_q4g` and `rtl_pl_q1000g` the warm threads' round is `warmGc`,
warmIn's signature, which drops four new cells per iteration, and spin's warm arm calls it instead of
`warmIn` (two edits); the cold threads and serve are `rtl_pl_q4`'s. The collector then cycles under the
driver in the default heap, with no collector knob.

**Limit: the 256-descriptor ring does not run under QEMU.** QEMU's vfio-user device (the compiler
repository's tools/rtldev, built on the vendored libvfio-user, whose private header sets
`MAX_DMA_REGIONS 16`) cannot map the ring's 128 buffer pages behind the IOMMU: rtldev logs "hit max
regions 16" and refuses the first DMA to an unmapped page. The QEMU texts use 16 descriptors, as
rtl_pi; their rows are function rows only (no time, and no ring-fill claim, comes from them).
`rtl_pl_b` is first booted on the board.

## Compiler
scc-x64 with sha256 `643b94107774bc2cf3703f702b5386eb8b7f2f89aa1c9aa89264808104fed8c7`, built from
the compiler repository at "Cert: shifts keep the flags' tag; a narrow read takes its extension".

```
SCC=<that scc-x64> runtime/efi/units/rtl_pl/mk.sh           # writes rtl_pl_{q,q4,qnoack,b,qq,bq,b1kq,q4g,q1000g}.w, .s and the linked files
runtime/efi/units/rtl_pl/mk.sh --check                      # relinks the committed .s and compares; no compiler
SCC=<that scc-x64> runtime/efi/units/rtl_pl/mk.sh --check   # also recompiles and compares the .s
```
Linking is `as`, then `ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack`.

sha256: `rtl_pl_q` e029fbf88d0057439fdf974d66ba508990050154e8fda98d43898f8e42dd0559,
`rtl_pl_q4` ec719e7aca451e2da2f5dad040e4d8379a7603fcd6fa6618ffdf49236ffaca8a,
`rtl_pl_qnoack` f2acca688ae090443946821487417026ccd9e2edcbcc75e361d66eab35854e5c,
`rtl_pl_b` fe5b499b3467bf0c2e439ab32dc127da05ef65e96f99cb87c6ef8cd9fa8d3e1c,
`rtl_pl_qq` 553a18493391a8b28274bab5bbf45d0dcb8a2bb78325f0e8c1f8eee5320cf731,
`rtl_pl_bq` 627e07b0051befe3033159e8635cf65b1b61cbf740ce2e1cb79878d54dfcc000,
`rtl_pl_b1kq` b1310c8073afcf7d25252d9f25af4d736ff5105e7cd75a6e5531d49bea7ffe03,
`rtl_pl_q4g` 0a81856be5320cf83e38b4a5600f2e7472a8a61fc1d3815e835e2e286cca735d,
`rtl_pl_q1000g` b1aeb3e8217e3c4aca089ec25b99e575cb3c23b2712c84f1fb63d6f872f91eb2.

## Images
`RAW_UNIT=runtime/efi/units/rtl_pl/rtl_pl_q4 RAW_UNIT_START=rtl8168 RAW_UNIT_LINES=1` with a
`DRIVE_POLICY`; the version-4 start block with one line (15 words).
