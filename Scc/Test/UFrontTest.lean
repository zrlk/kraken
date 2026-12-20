import Scc.UFront

/-!
# Tests of scc's `.u` front end (`Scc.UFront`)

Elaboration-time checks on an in-memory file system: a root with an import
elaborates and passes scc's frontend, with the core text sce writes; an
elaboration error is rendered by sce's renderer; scc's diagnostics land on the
block's site in the `.u` file the block came from (an import included); the
`--report` lines are placed the same way; and the block lookup in the core text
reads kind prefixes; and `.unit` inputs and `--check-only` on programs that
are not whole. The end-to-end checks (`scc`, `--emit-w`, `--check-only`) are
`Scc/Test/utwins.sh` and `Scc/Test/units.sh`.
-/

namespace Scc.Test.UFront
open Scc.UFront

/-- A file system of literal files. -/
def fsOf (fs : List (String × String)) : SceRun.FS := fun f =>
  match fs.find? (·.1 == f) with
  | some (_, s) => .ok s
  | none => .error "no such file"

/-- What the command line does with an elaborated program (`Scc.Cli.run`): scc's parse of the
core text, `agrees`, then scc's frontend on the parse, its errors placed by `Placer.ofU`. -/
def accept (root : String) (e : Elab) : Except Err Frontend.Checked :=
  match Frontend.parse e.text with
  | .error d => .error (.internal s!"scc's parser refuses the core text: {d.render "(core text)"}")
  | .ok p => match agrees e p with
    | .error x => .error x
    | .ok () => match Frontend.ofProg e.text p with
      | .error ds => .error (.user (ds.map (Placer.ofU e.front root e.text).err))
      | .ok c => .ok c

/-- The `.u` path's verdict on `root`, as text. -/
def verdict (fs : List (String × String)) (root : String) : String :=
  match elaborate root [] (fsOf fs) with
  | .error (.user ms) => "elab: " ++ " | ".intercalate ms
  | .error (.internal m) => "internal: " ++ m
  | .ok e =>
    match accept root e with
    | .error (.user ms) => "accept: " ++ " | ".intercalate ms
    | .error (.internal m) => "internal: " ++ m
    | .ok c => s!"ok {c.prog.map (·.name)}"

-- The agreement check refuses a parse that is not the elaborated program.
#guard (match elaborate "a.u" [] (fsOf [("a.u", "def main(u : Unit) : Int =\n  ret 0\n")]) with
  | .ok e => match Frontend.parse "def main(u : Unit) : Int =\n  ret 1\n", Frontend.parse e.text with
    | .ok q, .ok p => (match agrees e q with | .error (.internal _) => true | _ => false) &&
        (match agrees e p with | .ok () => true | _ => false)
    | _, _ => false
  | .error _ => false)

def libQ : String := "def inc(x : Int) : Int =\n  ret (x + 1)\n"
def rootA : String := "import Q\ndef main(u : Unit) : Int =\n  tail inc(41)\n"

-- An import: both units elaborate, dependencies first, and pass scc's frontend.
#guard verdict [("a.u", rootA), ("Q.u", libQ)] "a.u" == "ok [inc, main]"

-- The core text is sce's: the header, the elaborated blocks (`«%0»` is a temporary of
-- the elaboration), a final newline.
#guard (match elaborate "a.u" [] (fsOf [("a.u", rootA), ("Q.u", libQ)]) with
  | .ok e => e.text
  | .error _ => "") ==
  "-- sce: from a.u\ndef inc(x : Int) : Int =\n  let «%0» = x + 1\n  ret «%0»\n\ndef main(u : Unit) : Int =\n  tail inc(41)\n"

-- A parse error: sce's own rendering, and scc's frontend does not run.
#guard verdict [("a.u", "def main(u : Unit) : Int =\n  ret (\n")] "a.u" ==
  "elab: a.u:3:1: expected an operand, found the end of the input\n3 | \n  | ^"

-- A missing import: sce's diagnostics (the import, then the unknown block).
#guard (verdict [("a.u", rootA)] "a.u").startsWith "elab: a.u:1:1: cannot find import Q (searched: .)"

-- A diagnostic of scc's frontend with no position stays without one, on the root.
#guard verdict [("a.u", "def f(x : Int) : Int =\n  ret x\n")] "a.u" == "accept: a.u: error: no block named 'main'"

-- A diagnostic of scc's frontend is placed at its block's name in the `.u`.
#guard verdict [("a.u", "def f(x : Int) : Int =\n  ret x\n\ndef main(u : Unit) : Int[3] =\n  ret 3\n")] "a.u" ==
  "accept: a.u:4:5: error: 'main' must return Int (the exit status) or Unit"

-- … also when the block comes from an import: the position is in the imported file.
#guard verdict [("a.u", rootA),
    ("Q.u", libQ ++ "\ndef h(x : Int * Int + Int) : Int =\n  ret 0\n")] "a.u" ==
  "accept: Q.u:4:5: error: a boxed sum (an arm of more than one word) is not in the accepted fragment (in the signature of 'h')"

-- `--report`'s lines are placed at the block's site too (`Placer.ofU`'s `add`).
#guard (match elaborate "a.u" [] (fsOf [("a.u", rootA), ("Q.u", libQ)]) with
  | .ok e => match accept "a.u" e with
    | .ok c => c.adds.map (Placer.ofU e.front "a.u" e.text).add
    | .error _ => []
  | .error _ => []) ==
  ["Q.u:1:5: checked `+` (unbounded): %0 = x + 1 in 'inc'"]

/-- A core text with a kind prefix. -/
def text3 : String := "-- sce: from a.u\ndef f(x : Int) : Int =\n  ret x\n\ndevice def g{i}(x : Int) : Int =\n  ret x\n"

-- The block lookup in the core text: the last definition at or before the line, past a
-- kind prefix; none before the first one, and none for line 0 (no position).
#guard blockAt text3 1 == none
#guard blockAt text3 3 == some "f"
#guard blockAt text3 6 == some "g"
#guard blockAt text3 0 == none

/-! ## `.unit` inputs and `--check-only` (`elaborateUnit`, `elaborateU`) -/

def ringI : String := "interface Ring\ndef inc(x : Int) : Int\n"
def ringU : String := "module RingImpl implements Ring\ndef step(x : Int) : Int =\n  ret (x + 1)\ndef inc(x : Int) : Int =\n  tail step(x)\n"
def mainU : String := "module Main\nimport Ring\ndef main(u : Unit) : Int =\n  tail Ring.inc(41)\n"
/-- The unit file `unit` with Ring and Main; a file in `extra` replaces the one of the same name. -/
def unitFs (unit : String) (extra : List (String × String) := []) : SceRun.FS :=
  fsOf (extra ++ [("n.unit", unit), ("Ring.i", ringI), ("RingImpl.u", ringU), ("Main.u", mainU)])
def whole : String := "unit n\ninterface \"Ring.i\"\nmodule \"RingImpl.u\"\nmodule \"Main.u\"\nroot Main\n"
def lib : String := "unit n\ninterface \"Ring.i\"\nmodule \"RingImpl.u\"\n"

/-- The outcome's shape: `whole` with its block names, `checkedOnly`, or the error lines. -/
def shape : Except Err Outcome → String
  | .ok (.whole e) => s!"whole {e.checked.prog.map (·.name)}"
  | .ok (.checkedOnly ws) => s!"checkedOnly {ws.length}"
  | .ok (.bindRoot e) => s!"bindRoot {e.prog.map (·.name)}"
  | .error (.user ms) => "user: " ++ " | ".intercalate ms
  | .error (.internal m) => "internal: " ++ m

-- A whole unit: Form B core names, `main` kept, the name table filled in.
#guard shape (elaborateUnit "n.unit" (unitFs whole)) == "whole [_8RingImpl_step, _4Ring_inc, main]"
#guard (match elaborateUnit "n.unit" (unitFs whole) with
  | .ok (.whole e) => e.names.contains ("_4Ring_inc", "Ring.inc")
  | _ => false)
-- A unit with no root: refused (sce's message), and checked only with `checkOnly`.
#guard (shape (elaborateUnit "n.unit" (unitFs lib))).startsWith "user: n.unit:1:1: unit n has no root"
#guard shape (elaborateUnit "n.unit" (unitFs lib) true) == "checkedOnly 0"
-- `checkOnly` on a whole unit still gives the whole program (scc's frontend runs on it).
#guard shape (elaborateUnit "n.unit" (unitFs whole) true) == "whole [_8RingImpl_step, _4Ring_inc, main]"
-- The output extern in a unit is refused at its site.
#guard (shape (elaborateUnit "n.unit" (unitFs whole [("Main.u", mainU ++ "def print(x : Int) : Int =\n  ret x\n")]))).startsWith
  "user: Main.u:5:5: error: 'print': the output extern"
-- scc's lines in source names, quoted or not.
#guard mapCore [("_4Ring_inc", "Ring.inc")] "in '_4Ring_inc': _4Ring_inc(x)" == "in 'Ring.inc': Ring.inc(x)"
-- A `.u` whose import has an interface and no implementation: refused, checked only with `checkOnly`.
#guard (shape (elaborateU "a.u" [] (fsOf [("a.u", "import Q\ndef main(u : Unit) : Int =\n  tail inc(41)\n"),
    ("Q.i", "def inc(x : Int) : Int\n")]))).startsWith "user: a.u:1:1: cannot emit: import Q"
#guard shape (elaborateU "a.u" [] (fsOf [("a.u", "import Q\ndef main(u : Unit) : Int =\n  tail inc(41)\n"),
    ("Q.i", "def inc(x : Int) : Int\n")]) true) == "checkedOnly 0"
-- An import of `Bind` by a program that is not a binding start: as any interface with no
-- implementation (refused without `checkOnly`, sce's message), never `bindRoot`.
#guard (shape (elaborateU "a.u" [] (fsOf [("a.u", "import Bind\ndef main(u : Unit) : Int =\n  tail inc(41)\n"),
    ("Bind.i", "def inc(x : Int) : Int\n")]))).startsWith "user: a.u:1:1: cannot emit: import Bind"
#guard shape (elaborateU "a.u" [] (fsOf [("a.u", "import Bind\ndef main(u : Unit) : Int =\n  tail inc(41)\n"),
    ("Bind.i", "def inc(x : Int) : Int\n")]) true) == "checkedOnly 0"

/-! ## The implicit-unit prototype (`Scc.UImplicit`, `elaborateImplicit`) -/

def qI : String := "-- the interface of Q\ndef inc(x : Int) : Int\n"
def qU : String := "def inc(x : Int) : Int =\n  ret (x + 1)\ndef hidden(x : Int) : Int =\n  ret x\n"
def aU : String := "import Q\n\ndef main(u : Unit) : Int =\n  tail inc(41)\n"
def implicitFs : List (String × String) := [("a.u", aU), ("lib/Q.i", qI), ("lib/Q.u", qU)]

-- The unit: Q.i an interface, Q.u its module, the root module named after the file.
#guard (UImplicit.plan (fsOf implicitFs) "a.u" ["lib"]).unitText ==
  "unit a\ninterface \"lib/Q.i\"\nmodule \"lib/Q.u\"\nmodule \"a.u\"\nroot a\n"
-- Headers on the first line when it is a comment or an import line (line numbers kept).
#guard ((UImplicit.plan (fsOf implicitFs) "a.u" ["lib"]).entries.map (·.text.splitOn "\n" |>.headD "")) ==
  ["interface Q -- the interface of Q", "module Q implements Q", "module a import Q"]
-- Literally, `import Q` does not make `inc` a bare name; with `from` it does.
#guard (shape (elaborateImplicit "a.u" ["lib"] (fsOf implicitFs) .literal)).startsWith
  "user: a.u:4:8: unknown block 'inc' (visible: Q.inc)"
#guard shape (elaborateImplicit "a.u" ["lib"] (fsOf implicitFs) .fromAll) == "whole [_1Q_inc, _1Q_hidden, main]"

end Scc.Test.UFront
