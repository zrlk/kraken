import Scc.Lower.Device
import Scc.Lower.SpecA64
import Scc.Lower.KabiA64
import Scc.Lower.RestrictedA64
import Scc.Cert.MapsCheckA64
import Scc.Cert.DefAssignA64

/-!
# scc-arm's emission of a lowered program

`emit granule l` is what `scc-arm` (`Scc/MainArm.lean`) does with a lowered program, its
first argument to `Scc.Cli.run`: the device rules, the emission with restricted functions,
the raw unit's routine table, the tables check, the definite-assignment check
(`Scc.Cert.DefAssign`, heap slots) and the listing. The device run test's generator
(`Scc/Test/DevPageGenA64.lean`) calls the same function, so that its text is `scc-arm`'s.
-/

namespace Scc.DriverA64

/-- `scc-arm`'s emission of a lowered program (see the module docstring), with the extra
check `extra` on the IR and the emitted items after the tables' check; `granule` is
`--granule`. -/
def emitWith (extra : Scc.IR.Program → List Scc.Emit.A64.Item → Except String Unit)
    (granule : Bool) (l : Scc.Lower.Lowered) : Except String Scc.Lower.Listing := do
  -- restricted functions: no prologue check in them, the boundary check in their checked
  -- callers' prologues (`Scc.Lower.A64.Restricted`; `emitAll` without restricted functions)
  -- device registers: single definitions, the rules of `Scc.Lower.Device` (the identity
  -- without device registers)
  Scc.Lower.Device.check l.ir
  let e ← Scc.Lower.A64.Restricted.emitAllR l
  -- `--host raw`: the unit holds its own routine table (`Scc.Lower.A64.KabiUnit`)
  let e ← if l.ir.host == .raw then Scc.Lower.A64.KabiUnit.unitE e else pure e
  -- refuse unless the tables put together from the constants and the split are the
  -- text's (`Scc.Cert.MapsA64.checkTables`); the CLI's configuration is always the
  -- default layout (`Scc.Cli.parseArgs` sets only the architecture), and a wrong
  -- configuration here could only cause a refusal
  Scc.Cert.MapsA64.checkTables { arch := .arm } e.low.ir e.items e.safepoints
  -- an extra check on the text (`emit`: `Scc.Cert.DefAssignA64.check`, heap slots only;
  -- the survey drivers: `Scc.Cert.DefAssignA64.checkAll`)
  extra e.low.ir e.items
  let lst ← e.listing granule
  -- the functions the placement check's block table splits the code
  -- into (`Scc.Cert.PlaceOK.A64.Data.splitFns`): one at the first label
  -- and one at each later label of a declared function
  let decl := e.low.ir.funcs.map (·.name) ++
    (if e.low.ir.growth.isSome then [Scc.IR.StackMap.morestackSym] else [])
  let labs := e.prog.filterMap fun | .label l => some l | _ => none
  let parts := match labs with
    | [] => 0
    | _ :: ls => 1 + (ls.filter decl.contains).length
  pure { lst with parts }

/-- `scc-arm`'s emission of a lowered program: `emitWith` with the definite-assignment check
(`Scc.Cert.DefAssignA64.check`), which refuses a program where a root map lists a heap slot
before it is written on every path to the map's safe point. -/
def emit (granule : Bool) (l : Scc.Lower.Lowered) : Except String Scc.Lower.Listing :=
  emitWith Scc.Cert.DefAssignA64.check granule l

end Scc.DriverA64
