# Zero-copy RTL8168 units (rtl_pz, rtl_pi, rtl_pzi, rtl_pzq)

The board build compiles the committed `.w` files in this directory
(`rtl_pz.w`, `rtl_pi.w`, `rtl_pzi.w`, `rtl_pzq.w`). Each `.w` is the checked program. The
`board/<unit>_x64.s` text next to it must equal what scc produces from that
`.w`. The committed `.w` and text carry the default addresses (MY_IP 10.0.2.15,
PEER_IP 10.0.2.2) and the board's other constants.

`make board UNIT=<unit> MY_IP=a.b.c.d PEER_IP=e.f.g.h` sets the addresses, as
for rtl_p:

- Without `SCC`, `setaddr.py` rewrites the two constant lines of the committed
  text, checking the text it produces against the original.
- With `SCC`, the `.w` is compiled with exactly the bodies of `myIp` and
  `peerIp` replaced, and the result must equal `setaddr.py`'s text.

## Sources

| unit | readable source | committed program |
|---|---|---|
| rtl_pz  | `rtl_pz/rtl_pz.u`, `rtl_pz/RtlZcCore.u`, `rtl_pz/RtlWait.u` (polled wait) | `rtl_pz.w` (elaboration output, no edits) |
| rtl_pi  | `rtl_pi/rtl_pi.u` | `rtl_pi/rtl_pi_elab.w` → `rtl_pi.w` |
| rtl_pzi | `rtl_pzi/rtl_pzi.u`, `rtl_pzi/RtlZcCore.u`, `rtl_pzi/RtlWait.u` (parked wait) | `rtl_pzi/rtl_pzi_elab.w` → `rtl_pzi.w` |
| rtl_pzq | `rtl_pzq/rtl_pzq.u`, `rtl_pzq/RtlZcCore.u`, `rtl_pzq/RtlWait.u` (parked wait) | `rtl_pzq/rtl_pzq_elab.w` → `rtl_pzq.w` |

The `.u` files were produced from `rtl_p.u` by scripted edits. They are the
readable source of record; each header says so.

The `*_board_vs_qemu*.diff` files show the only differences between the board
and QEMU builds of a unit at the same addresses: the serve budget, the reply
limit and the wait polls.

rtl_pzq is rtl_pzi made quiet, for the per-packet cost measurement with the
runtime's recorder (`GAP_REC=1`): `quiet()` (1) stops the line each sent reply
prints ("tx arp", "tx echo"), and `maxReplies()` is 65535. Nothing else
differs; `rtl_pzq/rtl_pzq_vs_pzi.u.diff` shows the source difference, and
`rtl_pzq.w` differs from `rtl_pzi.w` only in the first line, `maxReplies`,
`quiet`, `kindLineQ` and its one call.

## Rebind stand-in (rtl_pi, rtl_pzi, rtl_pzq)

The `.u` elaboration does not yet know the routines of the binding start. So
the interrupt units call a stand-in, `rebindU`, a pure re-pairing that is
defined in the `.u`. `gen/gen_bind.py` turns the elaboration output into the
committed `.w`. It:

- deletes the one stand-in definition, which must match byte for byte;
- renames exactly the expected number of `rebindU{` calls to `rebind{`;
- fails if any other line differs.

The result is recorded in `*_elab_to_w.diff`. The generator runs outside the
board build and is not trusted. The `.w` is what gets checked and compiled.

`gen/check_bind_unit.py` checks the committed `.w` and the board text:

- `wakeH` is restricted;
- there is exactly one unpark and exactly one `rebind`, and no `rebindU` is left;
- `wc_wakeH` calls only `scc_rt_unpark`, jumps only to local labels, has no
  indirect transfers, and ends in `ret`.

## Regenerating

These commands need an scc with `-I`, `--emit-w`, `--check-only` and `--start` (not yet on
this branch: its `Scc/Cli.lean` does not have them). The board build needs them only when `SCC` is set: without `SCC`
it assembles the committed texts.

Run these from a scratch directory laid out like `Scc/Test/rtl` (units next to
`../ping`):

    scc --host raw --start rtl8168 --arch x64 -I ../ping -I . \
        --emit-w rtl_pi_elab.w --check-only rtl_pi.u
    python3 gen/gen_bind.py rtl_pi_elab.w rtl_pi.w 1

For rtl_pzi (rtl_pzq), add `-I` for `rtl_pzi/` (`rtl_pzq/`: RtlZcCore.u), its `RtlWait.u` and
`Scc/Test/rtl`. For rtl_pz, use `rtl_pz/` and the polled `RtlWait.u`. rtl_pz
has no stand-in, so its `--emit-w` output is `rtl_pz.w` directly. The
regenerated elaboration output and `.w` must be byte-identical to the committed
files.

## Closing test (removes the stand-in)

Once the `.u` elaboration learns the binding start's routines:

1. Remove the `rebindU` definition from `rtl_pi.u` and `rtl_pzi/rtl_pzi.u`, and
   call `rebind` directly.
2. Regenerate with `--emit-w` and no generator step.
3. The output must be byte-identical to the committed `rtl_pi.w` and
   `rtl_pzi.w`.
4. If it is, delete `gen/gen_bind.py`, the `*_elab.w` files and the
   `*_elab_to_w.diff` files. If it is not, the difference is a finding:
   investigate it before changing either file.

## Building board images

From the repo root:

    make -C Scc/Test/rtl board UNIT=rtl_pz  RTL_IRQ=msix
    make -C Scc/Test/rtl board UNIT=rtl_pz  RTL_IRQ=msix LEND_MODE=vouched
    make -C Scc/Test/rtl board UNIT=rtl_pi  RTL_IRQ=msix RAW_UNIT_LINES=1
    make -C Scc/Test/rtl board UNIT=rtl_pzi RTL_IRQ=msix RAW_UNIT_LINES=1
    make -C Scc/Test/rtl board UNIT=rtl_pzi RTL_IRQ=msix RAW_UNIT_LINES=1 LEND_MODE=vouched
    make -C Scc/Test/rtl board UNIT=rtl_pzq RTL_IRQ=msix RAW_UNIT_LINES=1 LEND_MODE=vouched GAP_REC=1
    make -C Scc/Test/rtl board UNIT=rtl_pzq RTL_IRQ=msix RAW_UNIT_LINES=1 LEND_MODE=vouched GAP_REC=1 RIG_NET=1

`RIG_NET=1` gives the rig's addresses (MY_IP 192.168.50.1, PEER_IP 192.168.50.2
unless set; both must be in 192.168.50.1-254). Addresses other than the
defaults 10.0.2.15/10.0.2.2 add `-a<last octet>p<last octet>` to the image
name: `RIG_NET=1` alone gives `-a1p2`.

Images are copied to `.lake/board-rtl/img/<name>/`. Builds are reproducible. A
QEMU twin (`TSC_CHECK_TEST=1`) differs from the board image only in
`stub_x64.obj`.
