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
GC tables. -/
def emitAllR (o : Scc.Be.EmitX64.Opts) (granule : Bool) (l : Scc.Lower.Lowered) :
    Except String (Emitted × Scc.Be.GcTabV2.Info) := do
  let (l, checks) ← Scc.Lower.Restricted.apply .x64 l
  let (e, info) ← Scc.Be.EmitX64.emitAll o granule l
  pure (← Scc.Lower.X64.Restricted.foldChecks e checks, info)

/-- `scc-be-x64`'s emission of a lowered program (see the module docstring); `granule` is
`--granule`. -/
def emit (o : Scc.Be.EmitX64.Opts) (granule : Bool) (l : Scc.Lower.Lowered) : Except String Scc.Lower.Listing := do
  Scc.Lower.Device.check l.ir
  let (e, info) ← emitAllR o granule l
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
