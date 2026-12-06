import Scc.DriverA64
import Scc.Cert.DefAssignA64
import Scc.Frontend
import Scc.Lower.Raw

/-!
# scc-arm refuses a heap slot that is not written on every path

`Scc.DriverA64.emit` (what `scc-arm` runs) refuses a program where a root map lists a heap slot
that is not written on every path to the map's safe point (`Scc.Cert.DefAssign.check`).
WeakCore programs never take a slot's address, so the program is built at the IR level:
`call1.w`'s lowering plus `wc_bad`, whose heap register `h` is written only through its
address (`Inst.slotAddr`) and is live across a call; `h`'s slot is in the call's map and the
check does not count the write through the address. The emission without the check accepts the
same program (so the refusal is the definite-assignment check's, not the tables').
`Scc/Test/run.sh` runs `refuse` and compares its standard error and status with
`Scc/Test/defassign_refuse.arm.err` and 2.
-/

namespace Scc.Test.DefAssignRefuse.A64
open Scc.IR

def src : String := "def pick(n : Int) : Int =\n  ret n\n\n\
def main(u : Unit) : Int =\n  let z = 0\n  let r = pick(z)\n  ret r\n"

/-- `wc_bad` and its callee `wc_badleaf` (see the module docstring). -/
def badFuncs : List Func :=
  [{ name := "wc_bad", params := [], heapRegs := ["h"], stackRegs := ["q"], blocks := [
      { label := "entry", insts := [
          .slotAddr "q" "h", .store .plain .w64 ⟨"q", 0⟩ (.imm 0),
          .call [] "wc_badleaf" [],
          .mov "x" (.reg "h")],
        term := .ret [.reg "x"] }] },
   { name := "wc_badleaf", params := [], blocks := [
      { label := "entry", insts := [], term := .ret [] }] }]

/-- `call1.w`'s lowering with `badFuncs` added. -/
def lowered : Except String Lower.Lowered := do
  let c ← (Frontend.run src).mapError fun _ => "frontend error"
  let l ← Lower.lowerChecked {} c
  pure { l with ir := { l.ir with funcs := l.ir.funcs ++ badFuncs } }

/-- `scc-arm`'s verdict: `none` if it accepts, else its message. -/
def verdict (granule : Bool) : Option String :=
  match lowered.bind (DriverA64.emit granule) with
  | .ok _ => none
  | .error m => some m

/-- The verdict of the emission without the check. -/
def verdictNoCheck (granule : Bool) : Option String :=
  match lowered.bind (DriverA64.emitWith (fun _ _ => pure ()) granule) with
  | .ok _ => none
  | .error m => some m

#guard verdictNoCheck false == none
#guard verdictNoCheck true == none
#guard (verdict false).isSome
#guard (verdict true).isSome

/-- Print `scc-arm`'s refusal as `Scc.Cli.run` does (status 2). -/
def refuse (_ : List String) : IO UInt32 := do
  match verdict false with
  | none => IO.println "accepted"; return 0
  | some m => IO.eprintln s!"scc: --arch arm: {m}"; return 2

end Scc.Test.DefAssignRefuse.A64
