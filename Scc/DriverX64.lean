import Scc.Lower.Device
import Scc.Lower.SpecX64
import Scc.Lower.KabiX64
import Scc.Lower.RestrictedX64
import Scc.Cert.MapsCheckX64
import Scc.Cert.DefAssignX64
import Scc.Emit.X64Disp

/-!
# scc-x64's emission of a lowered program

`emit granule l` is what `scc-x64` (`Scc/MainX64.lean`) does with a lowered program, its
first argument to `Scc.Cli.run`: the device rules, the emission with restricted functions,
the raw unit's routine table, the tables check, the definite-assignment check
(`Scc.Cert.DefAssign`, heap slots) and the listing. The device run test's generator
(`Scc/Test/DevPageGenX64.lean`) calls the same function, so that its text is `scc-x64`'s.
-/

namespace Scc.DriverX64

/-- `scc-x64`'s emission of a lowered program (see the module docstring), with the extra
check `extra` on the IR and the emitted items after the tables' check; `granule` is
`--granule`. -/
def emitWith (extra : Scc.IR.Program → List Scc.Emit.X64.Item → Except String Unit)
    (granule : Bool) (l : Scc.Lower.Lowered) : Except String Scc.Lower.Listing := do
  -- restricted functions: no prologue check in them, the boundary check in their checked
  -- callers' prologues (`Scc.Lower.X64.Restricted`; `emitAll` without restricted functions)
  -- device registers: single definitions, the rules of `Scc.Lower.Device` (the identity
  -- without device registers)
  Scc.Lower.Device.check l.ir
  -- every memory address's displacement is a signed 32-bit number (`Scc.Emit.X64.checkDisp32`):
  -- a refusal, never a truncated address
  Scc.Emit.X64.checkDisp32 l.ir
  let e ← Scc.Lower.X64.Restricted.emitAllR l
  -- `--host raw`: the unit holds its own routine table (`Scc.Lower.X64.KabiUnit`)
  let e ← if l.ir.host == .raw then Scc.Lower.X64.KabiUnit.unitE e else pure e
  -- refuse unless the tables put together from the constants and the split are the
  -- text's (`Scc.Cert.MapsX64.checkTables`); the CLI's configuration is always the
  -- default layout (`Scc.Cli.parseArgs` sets only the architecture), and a wrong
  -- configuration here could only cause a refusal
  Scc.Cert.MapsX64.checkTables { arch := .x64 } e.low.ir e.items e.safepoints
  -- an extra check on the text (`emit`: `Scc.Cert.DefAssignX64.check`, heap slots only;
  -- the survey drivers: `Scc.Cert.DefAssignX64.checkAll`)
  extra e.low.ir e.items
  let lst ← e.listing granule
  -- the functions the placement check's block table splits the code
  -- into (`Scc.Cert.PlaceOK.X64.Data.splitFns`): one at the first label
  -- and one at each later label of a declared function
  let decl := "_start" :: e.low.ir.funcs.map (·.name) ++
    (if e.low.ir.growth.isSome then [Scc.IR.StackMap.morestackSym] else [])
  let labs := (e.prog.getD []).filterMap fun | .label l => some l | _ => none
  let parts := match labs with
    | [] => 0
    | _ :: ls => 1 + (ls.filter decl.contains).length
  pure { lst with parts }

/-- `scc-x64`'s emission of a lowered program: `emitWith` with the definite-assignment check
(`Scc.Cert.DefAssignX64.check`), which refuses a program where a root map lists a heap slot
before it is written on every path to the map's safe point. -/
def emit (granule : Bool) (l : Scc.Lower.Lowered) : Except String Scc.Lower.Listing :=
  emitWith Scc.Cert.DefAssignX64.check granule l

end Scc.DriverX64
