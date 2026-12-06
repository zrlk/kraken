import WeakCore.TermFreeQW
import WeakCore.TermA4P

/-! # TermFreeQWP: `freeQW` at the `FreeP` pieces (hWbR under A1)

Copies of `valOfR_zero_fill` and
`freeQW_exists` with the piece condition `tb 0 U ∧ ¬ affine U` generalised to `TermA4.FreeP U` (the
key-free branch via `TermA4.VR_VRR_rc_closed`).

`valOfR_zero_fillP` and `freeQW_existsP` now live in `TermFreeQW`; this module
only re-exports them.
-/
