import Scc.Cli
import Scc.DriverX64
import Scc.Cert.DefAssignX64

/-!
# scc-da-x64: the definite-assignment survey compiler

`scc-x64`'s command line with one extra check after the tables' check: every slot a root map
lists, heap or stack, is written on every path to its safe point
(`Scc.Cert.DefAssignX64.checkAll`); a failure is a refusal (status 2) that lists the slots.
For surveys: `scc-x64` itself runs the heap-slot form (`Scc.Cert.DefAssignX64.check`, in
`Scc.DriverX64.emit`) and refuses only heap slots; this one lists every failure.
-/

def main (args : List String) : IO UInt32 :=
  Scc.Cli.run .x64 (Scc.DriverX64.emitWith Scc.Cert.DefAssignX64.checkAll) args
