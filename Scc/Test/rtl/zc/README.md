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
