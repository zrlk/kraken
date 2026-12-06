import Scc.Test.ParamRoots
import Scc.Cert.MapsA64
import Scc.Emit.A64
import Scc.Test.Src

/-!
# Every tagged parameter at the prologue's safe points, AArch64 (untrusted)

`Scc.Test.ParamRoots`' checks (i)–(iii) on the test programs.
-/

namespace Scc.Test.ParamRoots
open Scc.Cert Scc.Cert.Maps

/-- AArch64. -/
def a64 : Isa where
  arch := .arm
  nArgs := Scc.Emit.A64.argRegs.length
  regLoc i := Scc.Emit.A64.argRegs[i]?.map (.reg <| Scc.Emit.A64.xregNum ·)
  saveOff i := 8 * (i : Int) - 64
  fnTags p := do MapsA64.fnTagsA64 p (← Scc.Emit.A64.emitItems p)

/-- info: ok: 19 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/arith.w"))

/-- info: ok: 20 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/call1.w"))

/-- info: ok: 27 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/chain5.w"))

/-- info: ok: 20 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/deeprec.w"))

/-- info: ok: 24 functions, 9 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/growmany.w"))

/-- info: ok: 22 functions, 11 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/handoff.w"))

/-- info: ok: 23 functions, 11 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/hello.w"))

/-- info: ok: 20 functions, 4 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/hello1.w"))

/-- info: ok: 21 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/iflt1.w"))

/-- info: ok: 23 functions, 10 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/iflt2.w"))

/-- info: ok: 19 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/ifsub1.w"))

/-- info: ok: 20 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/indexops.w"))

/-- info: ok: 20 functions, 3 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/layout.w"))

/-- info: ok: 19 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/nameint.w"))

/-- info: ok: 21 functions, 4 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/nullp1.w"))

/-- info: ok: 23 functions, 10 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/nullspawn.w"))

/-- info: ok: 19 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/overflow.w"))

/-- info: ok: 26 functions, 12 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/printidx.w"))

/-- info: ok: 19 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/ret0.w"))

/-- info: ok: 22 functions, 11 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/spawni.w"))

/-- info: ok: 23 functions, 8 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/spawnname.w"))

/-- info: ok: 22 functions, 11 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/spill.w"))

/-- info: ok: 20 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/stackcap.w"))

/-- info: ok: 21 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/stackdepth.w"))

/-- info: ok: 20 functions, 8 params, 2 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/stackparams.w"))

/-- info: ok: 20 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/tailloop.w"))

/-- info: ok: 22 functions, 10 params, 1 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/tailwide.w"))

/-- info: ok: 22 functions, 2 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/threadcap.w"))

/-- info: ok: 24 functions, 17 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/thrname.w"))

/-- info: ok: 22 functions, 8 params, 0 stack -/
#guard_msgs in #eval IO.println (report a64 (w_src% "Scc/Test/wake.w"))

end Scc.Test.ParamRoots
