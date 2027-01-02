# tline: a handler on the timer line, across collections (untrusted test unit)

A raw product unit (`scc --host raw --gc lvb --start rtl8168`, magic SCCKABV2: it has a handler
function) for the collecting image with the timer line. It binds a restricted handler to the
timer line and keeps it bound across collector cycles, first with one env and then across
rebinds, so the line env's colour, the slot word and the handler's barrier are exercised while
the collector runs.

- **The image:** the collecting image, its class knobs named (`GC_MARKER=1 GC_RECLAIM=1
  COLOURS=1 PHASE_HS=1 DRIVE_POLICY=always DOMAINS=1`), with `RAW_UNIT=runtime/efi/units/tline/tline
  RAW_UNIT_START=rtl8168 RAW_UNIT_LINES=1 TIMER_LINE_US=1000` (and `FLIP_LINES=1`, below; under
  QEMU also `TSC_CHECK_TEST=1`). The start block has two lines:
  the RTL8168's and the timer line, which is the last (slot, line) pair. `main` binds only the
  timer line; the RTL8168's line stays unbound and the device is not driven.
- **The handler** `h` gets a published cell holding a reference to the counter cell. Its first
  load is a traced load, so its barrier reads the CPU's mask (`%gs:992`); it adds one to the
  counter per run.
- **Phase 1:** after the bind, no rebind while `main` allocates (cells dropped at once) until
  the counter has moved by `p1()` runs (4000, about 4 s at 1000 us).
- **Phase 2:** `r2()` rebinds (2). Each passes a new env cell naming the same counter; the
  package the rebind returns has its env kept in a published cell; then `main` allocates until
  the counter has moved by `p2()` runs (2000). `main` holds the slot word until the last rebind.
- **Lines:** `tline: bound`, `tline: phase 2`, `tline: rebind` after each rebind, then
  `tline: done` (exit status 0). A timer line that never runs leaves `main` allocating in
  phase 1, with no `tline: phase 2` line.
- **Counting collections per phase:** the unit cannot read the collector's generation. With
  `FLIP_LINES=1` the image prints `marker: flip to generation G` at each flip on the same serial
  as the unit's lines, so a phase's collections are the flip lines between its two markers
  (phase 1: `tline: bound` .. `tline: phase 2`; each rebind: `tline: rebind` .. the next
  marker). `FLIP_LINES` is not a collector-class knob; it changes nothing else in the image.
  `p1()` and `p2()` were set from a dry boot so that each phase shows several flips.

## Texts
`tline.w` is the source. `mk.sh` compiles it to `tline.s` and links `tline`, and writes
`tline_gsneg.s` from `tline.s`: the handler's two loads of the CPU's mask, `movq %gs:992, %r11`,
become loads of the thread's, `movq %fs:48, %r11`, checked by count (both in `wc_h`, no other
`%gs:` load in the text). No compiler option emits that text, so it never passes the gate; it is
the negative control of the handler's barrier form.

| text | use |
|---|---|
| `tline` | the handler across collections (phases 1 and 2) |
| `tline_gsneg` | `tline` with the handler reading the thread's mask: the barrier form's negative control |

```
SCC=<that scc-x64> runtime/efi/units/tline/mk.sh      # writes tline.s, tline_gsneg.s and the linked files
runtime/efi/units/tline/mk.sh --check                 # no compiler: rewrite and relink, compare
```
The committed texts were compiled by the scc-x64 built at compiler commit 8f35a10e9, sha256 `643b94107774bc2cf3703f702b5386eb8b7f2f89aa1c9aa89264808104fed8c7`.
The linked files' sha256:
- `tline` `d37dbaf9ab1e2a85ad19e71d010312717ed68115e455e9989f6a9604850ff3d4`
- `tline_gsneg` `de0ebfdff78ea0b5c29130cbbfb3d3b417c0233e49d0558aa0b0a15544f09920`
