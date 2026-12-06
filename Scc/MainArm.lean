import Scc.Cli
import Scc.DriverA64
import Scc.Cert.Arm
import Scc.Cert.WideCheckA64

/-!
# scc-arm

The AArch64 compiler behind the `scc` driver (`Scc.Cli.dispatch`): the
command line of `scc`, with the AArch64 emitter (`Scc.DriverA64.emit`).
-/

def main (args : List String) : IO UInt32 :=
  Scc.Cli.run .arm Scc.DriverA64.emit args none
    (some Scc.Cert.WideCheckA64.check)
