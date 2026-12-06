import Scc.DriverA64
import Scc.Test.DevPage

/-!
# The device page run test's generator, A64

`main DIR SRC` writes `DIR/devpage_a64.s`: the program `SRC` (`Scc/Test/devpage/devpage.w`)
lowered as `scc` lowers it, with `main` calling its block `drv` on the six handle words of
`scc_board_args` (`Scc.Test.DevPage.lowerProg`), and emitted by `scc-arm`'s own emission
(`Scc.DriverA64.emit`). Run by `Scc/Test/devpage/devpage.sh`.
-/

def main (args : List String) : IO UInt32 := do
  let (dir, src) := match args with
    | [d, s] => (d, s)
    | _ => (".", "Scc/Test/devpage/devpage.w")
  let text ← IO.FS.readFile src
  match Scc.Test.DevPage.lowerProg { arch := .arm } text "drv" 6 >>= Scc.DriverA64.emit false with
  | .ok lst =>
    IO.FS.writeFile s!"{dir}/devpage_a64.s" lst.text
    pure 0
  | .error e =>
    IO.eprintln s!"devpage (arm): {e}"
    pure 1
