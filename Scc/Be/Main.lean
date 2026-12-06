import Scc.Cli
import Scc.Be.DriverX64

/-!
# scc-be-x64

The untrusted quality back end for x86-64: the command line, front end and checks of `scc-x64`
(`Scc.Cli.run`), with the emission `Scc.Be.DriverX64.emit` instead of the spill-all emitter.
Its output is not certified: the certificate options (`--cert`, `--cert-fails`, `--blocks`,
`--code`, `--check`) are refused. `--be-level N` (0-5, default 4) selects the optimisations
(`Scc.Be.EmitX64.Opts`; 0 writes `scc`'s text). Level 5 keeps references in callee-saved
registers and writes maps format version 2 (`Scc.Be.GcTabV2`); it is refused with `--gc lvb`; `--be-check` runs the refusal checker on every
allocated function and emits the ones it refuses spill-all. `scc`'s default output is unchanged; this is a separate
executable.
-/

/-- The options of `scc` that `scc-be-x64` refuses: every one that makes or checks a
certificate. -/
def Scc.Be.refused : List String := ["--cert", "--cert-fails", "--blocks", "--code", "--check"]

/-- The back end's own options, taken off the command line: the options and the rest. -/
def Scc.Be.parseOpts : List String → Scc.Be.EmitX64.Opts → Except String (Scc.Be.EmitX64.Opts × List String)
  | "--be-level" :: v :: rest, o => match v.toNat? with
    | some n => if n ≤ 5 then Scc.Be.parseOpts rest { o with level := n }
                else .error s!"scc-be-x64: --be-level {v}: 0 to 5"
    | none => .error s!"scc-be-x64: --be-level {v}: 0 to 5"
  | "--be-check" :: rest, o => Scc.Be.parseOpts rest { o with check := true }
  | a :: rest, o => do
    let (o, r) ← Scc.Be.parseOpts rest o
    pure (o, a :: r)
  | [], o => pure (o, [])

/-- Whether the command line selects `--gc lvb`, whose barrier mode level 5 does not support
yet. -/
def Scc.Be.lvb : List String → Bool
  | "--gc" :: "lvb" :: _ => true
  | _ :: rest => Scc.Be.lvb rest
  | [] => false

def main (args : List String) : IO UInt32 := do
  if let some o := args.find? (Scc.Be.refused.contains ·) then
    IO.eprintln s!"scc-be-x64: {o}: not available (the quality back end is not certified; use scc)"
    return 2
  match Scc.Be.parseOpts args {} with
  | .error m => IO.eprintln m; return 2
  | .ok (o, args) =>
    if o.refs && Scc.Be.lvb args then
      IO.eprintln "scc-be-x64: --be-level 5: not with --gc lvb"
      return 2
    Scc.Cli.run .x64 (Scc.Be.DriverX64.emit o) args
