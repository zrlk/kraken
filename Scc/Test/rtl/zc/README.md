# Interrupt-driven RTL8168 units on the binding start (rtl_pi, rtl_pzi)

`rtl_pi/rtl_pi.u` and `rtl_pzi/rtl_pzi.u` (with `rtl_pzi/RtlZcCore.u`, `rtl_pzi/RtlWait.u`) are binding
start roots: `main` binds the restricted handler `wakeH` to the line with `rebind`, the binding
start's routine. They import the interface `Bind` (`../Bind.i`), which declares `rebind` at the
handler budgets 8 4; no `.u` implements it. scc's `.u` front end compiles such a root as the binding
start's program (`Scc/UFront.lean`, `bindRoot?`; `Scc/Cli.lean`), checked with the routines by
`Frontend.ofProg`.

`rtl_pi.w` and `rtl_pzi.w` are the `scc --emit-w` texts of the two roots. `bind_root_test.sh` checks
that, that the text compiled from each `.u` equals the text compiled from its `.w`, and that five
negative controls are refused (a wrong `rebind` type, an extra signature, a call of `mkDefault`, a
user block named `rebind`, no `import Bind`):

    Scc/Test/rtl/zc/bind_root_test.sh .lake/build/bin/scc-x64 OUT_DIR

Flags: `--host raw --start rtl8168 -I Scc/Test/ping -I Scc/Test/rtl`.

## rtl_piw: rtl_pi on the window start

`rtl_piw/rtl_piw.u` is `rtl_pi.u` on the window start (`--start fnpkg`, start block version 5 with one
line): `setup` passes `main` the device and BAR 2's piece 0, and `runW` checks the piece (status 70 when
it does not start at the BAR's offset 0, 71 when it is shorter than 0xf4 bytes) and carves the 24
registers out of it with `winSplit`/`winReg` before running as `rtl_pi` does. `rtl_piw.w` is its
`scc --emit-w` text. `rtl_piw/piw_test.sh` checks that, that the text compiled from the `.u` equals the
text compiled from the `.w`, and that three edits are refused at the edited line: the length guard one
short, the guard without pinning its index, and the last register carved wider than its window.
Statuses 70 and 71 are not reached under QEMU (`tools/rtldev`'s BAR 2 is one 4096-byte piece at
offset 0).

    Scc/Test/rtl/zc/rtl_piw/piw_test.sh .lake/build/bin/scc-x64 OUT_DIR

`rtl_piw/qemu.sh` runs it under QEMU with `tools/rtldev` (both interrupt kinds, `RTL_IRQ`), with the
fixed-start `rtl_pi` as a control (`CONTROL=1`) and three negative runs: the line's handler not bound
(`NOREBIND=1`; scc accepts that text), the handler not waking the driver (`NOWAKE=1`), and two carved
registers swapped (`SWAP=1`). Flags: `--host raw --start fnpkg -I Scc/Test/ping -I Scc/Test/rtl`.
