import Scc.Cli
import Scc.DriverA64
import Scc.Cert.DefAssignA64

/-!
# scc-da-arm: the definite-assignment survey compiler

`scc-arm`'s command line with one extra check after the tables' check: every slot a root map
lists, heap or stack, is written on every path to its safe point
(`Scc.Cert.DefAssignA64.checkAll`); a failure is a refusal (status 2) that lists the slots.
For surveys: `scc-arm` itself runs the heap-slot form (`Scc.Cert.DefAssignA64.check`, in
`Scc.DriverA64.emit`) and refuses only heap slots; this one lists every failure.
-/

def main (args : List String) : IO UInt32 :=
  Scc.Cli.run .arm (Scc.DriverA64.emitWith Scc.Cert.DefAssignA64.checkAll) args
