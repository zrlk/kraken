import Scc.DriverX64
import Scc.Test.DevPage

/-!
# The device page run test's generator, X64

`main DIR SRC` writes `DIR/devpage_x64.s`: the program `SRC` (`Scc/Test/devpage/devpage.w`)
lowered as `scc` lowers it, with `main` calling its block `drv` on the six handle words of
`scc_board_args` (`Scc.Test.DevPage.lowerProg`), and emitted by `scc-x64`'s own emission
(`Scc.DriverX64.emit`). Run by `Scc/Test/devpage/devpage.sh`.
-/

def main (args : List String) : IO UInt32 := do
  let (dir, src) := match args with
    | [d, s] => (d, s)
    | _ => (".", "Scc/Test/devpage/devpage.w")
  let text ← IO.FS.readFile src
  match Scc.Test.DevPage.lowerProg { arch := .x64 } text "drv" 6 >>= Scc.DriverX64.emit false with
  | .ok lst =>
    IO.FS.writeFile s!"{dir}/devpage_x64.s" lst.text
    pure 0
  | .error e =>
    IO.eprintln s!"devpage (x64): {e}"
    pure 1
