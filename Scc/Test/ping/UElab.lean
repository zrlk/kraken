import WeakCore.SceFront
import WeakCore.SceText

/-!
# UElab: elaborate a `.u` root with sce's front half and print its core text

A test helper for the ping frame code (untrusted). It does
what `scc prog.u` does before scc's frontend (`Scc/UFront.lean`:
`SceFront.elaborate`, then `Front.checked?`), and prints the core text as sce writes it
(`SceText.header`, `Syntax.showProg`), so the existing `scc` compiles the result as a `.w`.

Usage: `lake env lean --run Scc/Test/ping/UElab.lean ROOT.u [-I DIR]...` (from a directory whose
`lean-toolchain` matches the oleans; `run_tests.sh` does this). The `Scc.*` glob of the lakefile includes
this module in the `Scc` library (not a default target); it builds, and nothing imports it. Errors and
warnings go to standard error in sce's rendering; the exit status is 1 on an error.
-/

open SceRun

namespace UElab

/-- The root (the last plain argument) and the `-I` directories, in order. -/
def parseArgs (args : List String) : Option (String × List String) :=
  let rec go : List String → Option String → List String → Option (String × List String)
    | [], r, ds => r.map (·, ds.reverse)
    | "-I" :: d :: rest, r, ds => go rest r (d :: ds)
    | x :: rest, _, ds => go rest (some x) ds
  go args none []

end UElab

def main (args : List String) : IO UInt32 := do
  let some (root, incl) := UElab.parseArgs args
    | IO.eprintln "usage: UElab ROOT.u [-I DIR]..."; return 2
  let cache ← SceFront.loadWith SceFront.readIO root incl
  let fs := SceFront.cacheFS cache
  let f := SceFront.elaborate root incl fs
  for d in f.diags do IO.eprintln (renderS fs d)
  if f.diags.any isErr then return 1
  match f.checked? with
  | none =>
    IO.eprintln "UElab: no diagnostic, but checkProg, the scope check or the round trip fails"
    return 1
  | some c =>
    IO.print (SceText.header root ++ "\n" ++ Syntax.showProg c.prog ++ "\n")
    return 0
