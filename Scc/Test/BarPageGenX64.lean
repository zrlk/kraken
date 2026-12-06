import Scc.Emit.X64
import Scc.Test.BarPage

/-!
# The x86-64 "BAR page" run test program

`main DIR` writes `DIR/barpage_x64.s`, the x86-64 assembler text of `Scc.Test.BarPage.barProg`
(after `Scc.Lower.Device.check`, as `scc-x64` runs it), and `DIR/barpage.expected`, the standard
output the program must print. Run by `Scc/Test/barpage/barpage.sh`.
-/

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  match Scc.Lower.Device.check Scc.Test.BarPage.barProg *>
      Scc.Emit.X64.emit Scc.Test.BarPage.barProg with
  | .ok s =>
    IO.FS.writeFile s!"{dir}/barpage_x64.s" s
    IO.FS.writeFile s!"{dir}/barpage.expected" Scc.Test.BarPage.expected
    pure 0
  | .error e =>
    IO.eprintln s!"barpage (x64): {e}"
    pure 1
