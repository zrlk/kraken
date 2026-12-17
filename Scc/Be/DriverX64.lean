import Scc.Lower.Device
import Scc.Lower.SpecX64
import Scc.Lower.KabiX64
import Scc.Lower.RestrictedX64
import Scc.Cert.MapsCheckX64
import Scc.Cert.DefAssignX64
import Scc.Be.EmitX64

/-!
# scc-be-x64's emission of a lowered program

The steps of `Scc.DriverX64.emitWith` (device rules, restricted functions, the raw unit's routine
table, the tables check, the definite-assignment check, the listing), with the quality emitter
`Scc.Be.EmitX64.emitAll` in place of `Scc.Lower.X64.emitAll`. The GC tables are recomputed from
the new items, and Scc's own checks of them (`Scc.Cert.MapsX64.checkTables`,
`Scc.Cert.DefAssignX64.check`) run on them as for `scc-x64`. At `--be-level 5` the tables are
format version 2 (`Scc.Be.GcTabV2`, register roots and save words), written last, after the raw
unit's rewrite; Scc's checks still run on the items. Untrusted.
-/

namespace Scc.Be.DriverX64

open Scc.Lower.X64 (Emitted)

/-- The emission of a lowered program, restricted functions included (as
`Scc.Lower.X64.Restricted.emitAllR`, with the quality emitter), and the record for the version 2
GC tables. The IR passes run first (`Scc.Be.EmitX64.passesR`, inside `emitAll`), so the boundary
checks (`Restricted.apply`'s second result) are computed on the IR that is emitted, `e.low.ir`:
the post-pass IR, with any function the refusal checker sent back to the lowering's body. Each
caller's check then matches the frame `foldChecks` finds in its prologue. `pass` replaces the
passes of the level (tests). -/
def emitAllR (o : Scc.Be.EmitX64.Opts) (granule : Bool) (l : Scc.Lower.Lowered)
    (pass : Scc.IR.Program → Scc.IR.Program := Scc.Be.EmitX64.passes o.level) :
    Except String (Emitted × Scc.Be.GcTabV2.Info) := do
  let (e, info) ← Scc.Be.EmitX64.emitAll o granule l pass
  let (_, checks) ← Scc.Lower.Restricted.apply .x64 e.low
  pure (← Scc.Lower.X64.Restricted.foldChecks e checks, info)

/-- `scc-be-x64`'s emission of a lowered program (see the module docstring); `granule` is
`--granule`, and `pass` replaces the passes of the level (tests). -/
def emit (o : Scc.Be.EmitX64.Opts) (granule : Bool) (l : Scc.Lower.Lowered)
    (pass : Scc.IR.Program → Scc.IR.Program := Scc.Be.EmitX64.passes o.level) :
    Except String Scc.Lower.Listing := do
  Scc.Lower.Device.check l.ir
  let (e, info) ← emitAllR o granule l pass
  let e ← if l.ir.host == .raw then Scc.Lower.X64.KabiUnit.unitE e else pure e
  let e := if o.refs then Scc.Be.GcTabV2.withTables e info else e
  Scc.Cert.MapsX64.checkTables { arch := .x64 } e.low.ir e.items e.safepoints
  Scc.Cert.DefAssignX64.check e.low.ir e.items
  let lst ← e.listing granule
  let decl := "_start" :: e.low.ir.funcs.map (·.name) ++
    (if e.low.ir.growth.isSome then [Scc.IR.StackMap.morestackSym] else [])
  let labs := (e.prog.getD []).filterMap fun | .label l => some l | _ => none
  let parts := match labs with
    | [] => 0
    | _ :: ls => 1 + (ls.filter decl.contains).length
  pure { lst with parts }

end Scc.Be.DriverX64
