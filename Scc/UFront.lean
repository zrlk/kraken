import WeakCore.SceFront
import Scc.Frontend
import Scc.Cert.SrcTerm
import Scc.UBytes
import Scc.UImplicit

/-!
# scc's `.u` front end: sce's elaborator, then scc's frontend

`scc prog.u` elaborates the surface program with sce's own front half
(`SceFront.elaborate`: imports, parsing, elaboration, the per-block and
whole-program checks), takes the elaborated core program from
`Front.checked?` and prints it as sce's `.w` text (`coreText`, which is what
`scc --emit-w` writes and what a certificate embeds as `source`). The command
line (`Scc.Cli`) then parses that text with scc's parser and runs scc's
frontend on the parse itself; from there on the pipeline is the `.w` one.

Before the program goes on, `agrees` checks that scc's parse of the core text
is the elaborated program (`Scc.Cert.SrcTerm.progTerm`, compared as the
certificate's `#guard` compares it). A failure is an internal error, never a
silently different program.

Byte-string and constant-array literals (`bytes "…"`, `bytes [...]`,
`u32s [...]`) are not sce syntax yet: `Scc.UBytes` rewrites them into ordinary
`.u` text in every file before sce reads it (through sce's file system), and
maps the positions of sce's diagnostics and block sites back to the sources.

Positions: scc's frontend places its diagnostics in the core text. On a `.u`
input they are reported at the source position of the block they fall in
(`Front.sites`: the file and range of the block's name), block granularity.
The core text (`--emit-w`) has the exact positions.

**A `.unit` input** (`elaborateUnit`) is elaborated with `SceFront.elaborateUnit`: the unit file names
its interface and module files, and block names become core names of Form B (`_4Ring_push` for
`Ring.push`; only the root's `main` keeps its name). scc's own diagnostics and `--report` lines are
rendered with the core names mapped back to the source names (`Placer.ofU`'s name table). scc
recognises the output extern `print`, its loop `printL` and the setup block `rodata` by their bare
names, which a unit does not keep, so a unit that defines one of them is refused with a message
saying so (`reservedIn`).

**`--check-only`** passes `checkOnly` to the elaborator. When the elaborated program is not a whole
program (a unit with no root, or an import with an interface and no implementation), the outcome is
`Outcome.checkedOnly`: the elaboration passed, and there is nothing for scc's frontend to compile.

**A binding start's root** (`bindRoot?`, `Outcome.bindRoot`): a `.u` root whose `main` is a binding
start calls `rebind`, a routine the binding start supplies (`BindDecls.bindDecls`), which no `.u`
defines. Such a root imports the interface `Bind` (`Bind.i`), which declares the routines it calls.
When some file sce reads imports `Bind` (and without `--check-only`), the root is elaborated as with
`--check-only` and, if every signature that has no implementation is one of the binding start's
routines at `main`'s budgets, the outcome is `bindRoot`: the elaborated program without those
routines, for scc's frontend, which checks it with them (`Frontend.ofProg`, `bindProgL`). Otherwise
the outcome is the elaboration's without `--check-only` (an interface with no implementation is an
error, as before). sce's `Checked` is not available for such a program (its `checkProg` needs a whole
program); the round trip is checked here (`SceFront.rtCheck`), and `checkProg` and the scope check
run in `Frontend.ofProg` on the program with the routines.

Nothing here is trusted: the elaborator's output is judged by WeakCore's
checker (in `elaborate` and `checked?`) and by scc's frontend, and the
certificate is about the program term, not about this module.
-/

namespace Scc.UFront

open CoreTerm

/-- sce's `.w` text for the root `input` and the program `p`: the header line,
the program, a final newline (as `sce` writes it). -/
def coreText (input : String) (p : Prog) : String :=
  SceText.header input ++ "\n" ++ Syntax.showProg p ++ "\n"

/-- The block name a top-level line of the core text defines, if any: the name
after the first `def ` of a line that starts in column 1 (a kind prefix such as
`device ` may come before it). -/
def defName? (l : String) : Option String :=
  if l.isEmpty || l.front.isWhitespace || l.startsWith "--" then none else
  match l.splitOn "def " with
  | _ :: rest :: _ =>
    let n := String.ofList (rest.toList.takeWhile fun c => !(c == '(' || c == '{' || c == '[' || c.isWhitespace))
    if n.isEmpty then none else some n
  | _ => none

/-- The block whose definition starts at or before line `l` (from 1) of the core
text `text`, if any. -/
def blockAt (text : String) (l : Nat) : Option String :=
  (((text.splitOn "\n").take l).filterMap defName?).getLast?

/-- The source site (file, line, column) of a block of the elaborated program. -/
def siteOf (f : SceFront.Front) (b : String) : Option (String × Nat × Nat) :=
  (f.sites.find? (·.1 == b)).map fun (_, n) => (n.file, n.rng.line, n.rng.col)

/-- A diagnostic of scc's frontend on the core text `text`, rendered by `r` (`Frontend.Diag.render`
or `Frontend.Diag.renderWarning`) at its block's site in the `.u` sources; with no position or no
block found, on `input` with no position. -/
def renderWith (r : String → Frontend.Diag → String) (f : SceFront.Front) (input text : String)
    (d : Frontend.Diag) : String :=
  match (blockAt text d.line).bind (siteOf f) with
  | some (file, l, c) => r file { d with line := l, col := c }
  | none => r input { d with line := 0, col := 0 }

/-- An error of scc's frontend on the core text, placed by `renderWith`. -/
def renderAt (f : SceFront.Front) (input text : String) (d : Frontend.Diag) : String :=
  renderWith Frontend.Diag.render f input text d

/-- `--report`'s line for an `Int` addition site of an elaborated program: the
position is its block's site (`Frontend.AddSite.render`'s shape). -/
def renderAdd (f : SceFront.Front) (input : String) (s : Frontend.AddSite) : String :=
  match siteOf f s.fn with
  | some (file, l, c) => Frontend.AddSite.render file { s with line := l, col := c }
  | none => Frontend.AddSite.render input { s with line := 0, col := 0 }

/-- How the command line reports what scc's frontend found: errors, warnings and `--report`'s
addition sites, each as one line. The command line builds a `.w` input's from scc's renderers
itself; a `.u` input's is `Placer.ofU`. -/
structure Placer where
  err  : Frontend.Diag → String
  warn : Frontend.Diag → String
  add  : Frontend.AddSite → String

/-- `line` with the core names of `names` (core ↦ source) replaced by their source names: as
`SceFront.mapNames`, and also inside quotes (`'_4Ring_push'`), where `mapNames` sees the quote as
part of the identifier. -/
def mapCore (names : List (String × String)) (line : String) : String :=
  names.foldl (fun s (c, src) => s.replace s!"'{c}'" s!"'{src}'") (SceFront.mapNames names line)

/-- A `.u` or `.unit` input `input` elaborated (by `f`) to the core text `text`: block sites in the
sources (`renderWith`, `renderAdd`), every line with the core names of `names` (a unit's core ↦ source
table; empty for a `.u`) mapped back to source names (`mapCore`). -/
def Placer.ofU (f : SceFront.Front) (input text : String) (names : List (String × String) := []) : Placer :=
  let m := mapCore names
  ⟨fun d => m (renderAt f input text d), fun d => m (renderWith Frontend.Diag.renderWarning f input text d),
   fun s => m (renderAdd f input s)⟩

/-- Why the `.u` path stopped: diagnostics about the program (exit 1), or an
internal error (also exit 1, reported as `scc: internal error: …`). -/
inductive Err where
  | user (msgs : List String)
  | internal (msg : String)
  deriving Repr, Inhabited

/-- The elaborated program, ready for scc's frontend. -/
structure Elab where
  front    : SceFront.Front
  checked  : SceFront.Checked
  /-- `coreText input checked.prog` -/
  text     : String
  /-- the warnings of the elaboration, rendered by sce's renderer -/
  warnings : List String
  /-- a `.unit` input's core ↦ source block names (`SceFront.UFront.names`); empty for a `.u` -/
  names    : List (String × String) := []

/-- A binding start's root, elaborated (`bindRoot?`): as `Elab`, with the program in place of sce's
`Checked` (which needs a whole program). -/
structure ElabB where
  front    : SceFront.Front
  /-- the elaborated program: `front.prog`, without the binding start's routines -/
  prog     : Prog
  /-- `coreText input prog` -/
  text     : String
  warnings : List String
  names    : List (String × String) := []

/-- What the front end gives the command line when the elaboration passes. -/
inductive Outcome where
  /-- a whole program, for scc's frontend -/
  | whole (e : Elab)
  /-- `--check-only` on a program that is not whole (a unit with no root, or an import with an
  interface and no implementation): the elaboration passed; its warnings, rendered by sce's renderer -/
  | checkedOnly (warnings : List String)
  /-- a binding start's root (`bindRoot?`): the elaborated program, which calls routines of the
  binding start that only the interface `Bind` declares; for scc's frontend -/
  | bindRoot (e : ElabB)

/-- The block names scc recognises by their bare name (the output extern, its loop, the setup block). -/
def reserved : List String := ["print", "printL", "rodata"]

/-- A unit's refusals of the reserved blocks: every block of `f`'s program whose source name (in
`names`) is qualified and ends in a reserved name, as an error at its site. A unit gives such a block
a core name scc does not recognise (`_5Print_print`), so it would be compiled as an ordinary block. -/
def reservedIn (f : SceFront.Front) (input : String) (names : List (String × String)) : List String :=
  f.prog.filterMap fun d =>
    match names.find? (·.1 == d.name) with
    | some (core, src) =>
      let short := USyntax.shortOf src
      if core != short && reserved.contains short then
        let msg := s!"'{src}': the output extern `print`, its loop `printL` and the setup block `rodata` " ++
          "are not available in a unit yet (scc recognises them by their bare names, which a unit does not keep)"
        some (match siteOf f d.name with
          | some (file, l, c) => Frontend.Diag.render file { line := l, col := c, msg }
          | none => Frontend.Diag.render input { msg })
      else none
    | none => none

/-- The rest of the front end, on `f` (positions already in the sources), rendered against `fs`:
errors stop; then the `refused` lines stop (exit 1); a program that is not whole (`whole = false`,
possible only with `checkOnly`) stops after the elaboration; otherwise `Front.checked?` and the core
text of `input`. -/
def finish (fs : SceRun.FS) (input : String) (f : SceFront.Front) (names : List (String × String))
    (whole : Bool) (refused : List String := []) : Except Err Outcome :=
  let shown := f.diags.map (SceRun.renderS fs)
  if f.diags.any SceRun.isErr then .error (.user shown) else
  if !refused.isEmpty then .error (.user (shown ++ refused)) else
  if !whole then .ok (.checkedOnly shown) else
  match f.checked? with
  | none => .error (.internal
      "the elaborated program has no diagnostic but fails checkProg, the scope check or the print/parse round trip")
  | some c => .ok (.whole { front := f, checked := c, text := coreText input c.prog, warnings := shown, names })

/-- The interface a binding start's root imports for the binding start's routines. -/
def bindUnit : String := "Bind"

/-- `f` (elaborated with `checkOnly`) as a binding start's root, if it is one: no error, some
signature with no implementation, `main`'s type a binding start's (`Frontend.Entry.lines`, read as
`Frontend.ofProg` reads it), every such signature one of the binding start's routines at its budgets
`F S` (`BindDecls.bindDecls F S`: name, type parameters, indices, argument and result type, kind), no
block named as one of them, and the round trip checked. Untrusted: `Frontend.ofProg` checks the
program with the routines as a whole, and the command line requires it to be a binding start. -/
def bindRoot? (fs : SceRun.FS) (input : String) (f : SceFront.Front) (names : List (String × String)) :
    Option ElabB := do
  if f.diags.any SceRun.isErr || f.isigs.isEmpty then none
  let p := f.prog
  let (_, F, S) ← ((Frontend.entryOf "" (p.filter (·.kind != .device)) !(Frontend.deviceDecls p).isEmpty).toOption.bind
    (·.lines))
  let bd := BindDecls.bindDecls F S
  let same (d b : Decl) : Bool := d.name == b.name && d.tparams.length == b.tparams.length &&
    d.idx.length == b.idx.length && d.argTy == b.argTy && d.retTy == b.retTy && d.kind == b.kind
  unless f.isigs.all (fun d => bd.any (same d)) do none
  if p.any (fun d => Frontend.bindNames.contains d.name) then none
  unless SceFront.rtCheck p do none
  some { front := f, prog := p, text := coreText input p, warnings := f.diags.map (SceRun.renderS fs), names }

/-- sce's front half on `input`, with sce's `--check-only` rule: with `checkOnly`, an import may have
an interface and no implementation, and then the outcome is `checkedOnly`. Otherwise as `elaborate`. -/
def elaborateU (input : String) (incl : List String) (fs : SceRun.FS) (checkOnly : Bool := false) :
    Except Err Outcome :=
  -- the literal pass (`Scc.UBytes`) on every file sce reads, with the prefix of all of them (the pass does not
  -- touch imports, so the files sce reads do not depend on the prefix); positions mapped back to the sources
  let files := SceFront.probes input incl (UBytes.fsOf fs "lit_") checkOnly
  let pfx := UBytes.prefixIn fs files
  let ufs := UBytes.fsOf fs pfx
  let perrs := UBytes.errors fs files
  if !perrs.isEmpty then .error (.user perrs) else
  let f := UBytes.placeFront fs pfx (SceFront.elaborate input incl ufs checkOnly)
  -- a binding start's root (`bindRoot?`): elaborated as with `--check-only`, then judged
  let importsBind := files.any fun x => (SceRun.importsOf (SceRun.srcOf ufs x)).any (·.1 == bindUnit)
  if !checkOnly && importsBind then
    match bindRoot? fs input (UBytes.placeFront fs pfx (SceFront.elaborate input incl ufs true)) [] with
    | some e => .ok (.bindRoot e)
    | none => finish fs input f [] f.isigs.isEmpty
  else
  finish fs input f [] f.isigs.isEmpty

/-- sce's front half on `input` (whole program: an import needs its `.u`), then
`Front.checked?`. Errors are rendered by sce's renderer (`SceRun.renderS`), all
diagnostics in sce's order, warnings included. -/
def elaborate (input : String) (incl : List String) (fs : SceRun.FS) : Except Err Elab :=
  match elaborateU input incl fs with
  | .ok (.whole e) => .ok e
  | .ok (.checkedOnly _) => .error (.internal "the elaboration without --check-only gave no whole program")
  | .ok (.bindRoot _) => .error (.internal "a binding start's root is not a whole program")
  | .error e => .error e

/-- The agreement check: `p`, scc's parse of the elaborated program's core text
`e.text` (`Frontend.parse`, called by the command line), is the elaborated
program `q` (`SrcTerm.progTerm`, compared as the certificate compares it). A parse
that reads otherwise is an internal error. -/
def agreesProg (q p : Prog) : Except Err Unit :=
  if Scc.Cert.SrcTerm.progTerm p != Scc.Cert.SrcTerm.progTerm q then
    .error (.internal "scc's frontend reads the core text as another program than the elaborated one")
  else .ok ()

/-- `agreesProg` against the elaborated program of `e`. -/
def agrees (e : Elab) (p : Prog) : Except Err Unit := agreesProg e.checked.prog p

/-- `elaborate` on the real file system: every file `elaborate` may read, read with
`SceFront.readIO` (`SceFront.loadWith`). -/
def elaborateIO (input : String) (incl : List String) : IO (Except Err Elab) := do
  let cache ← SceFront.loadWith SceFront.readIO input incl
  return elaborate input incl (SceFront.cacheFS cache)

/-- sce's front half on the unit file `unitFile` (`SceFront.elaborateUnit`; a unit file names its
files, so there is no `-I`), then as `elaborateU`: sce's diagnostics (already in source names),
`reservedIn`'s refusals, and with `checkOnly` a unit with no root (or an interface with no
implementation) stops after the elaboration. The literal pass applies to the `.i`/`.u` files, not to
unit files. -/
def elaborateUnit (unitFile : String) (fs : SceRun.FS) (checkOnly : Bool := false) : Except Err Outcome :=
  let isUnitFile (p : String) : Bool := p.endsWith ".unit"
  let ufsWith (pfx : String) : SceRun.FS := fun p => if isUnitFile p then fs p else UBytes.fsOf fs pfx p
  let files := (SceFront.probesUnit unitFile (ufsWith "lit_")).filter (!isUnitFile ·)
  let pfx := UBytes.prefixIn fs files
  let perrs := UBytes.errors fs files
  if !perrs.isEmpty then .error (.user perrs) else
  let u := SceFront.elaborateUnit unitFile (ufsWith pfx) checkOnly
  let f := UBytes.placeFront fs pfx u.front
  finish fs unitFile f u.names (u.root.isSome && f.isigs.isEmpty) (reservedIn f unitFile u.names)

/-- `elaborateUnit` on the real file system (`SceFront.loadUnitWith`). -/
def elaborateUnitIO (unitFile : String) (checkOnly : Bool := false) : IO (Except Err Outcome) := do
  let cache ← SceFront.loadUnitWith SceFront.readIO unitFile
  return elaborateUnit unitFile (SceFront.cacheFS cache) checkOnly

/-- (Prototype, off by default.) A plain `.u` root elaborated as its implicit unit
(`Scc.UImplicit.plan`) with `SceFront.elaborateUnit`, then as `elaborateUnit`. The core text's header
names the in-memory unit file. -/
def elaborateImplicit (input : String) (incl : List String) (fs : SceRun.FS) (mode : UImplicit.Mode)
    (checkOnly : Bool := false) : Except Err Outcome :=
  let p := UImplicit.plan fs input incl mode
  if !p.missing.isEmpty then
    .error (.user (p.missing.map fun (f, x) => s!"{f}: error: cannot find import {x} (as {x}.i or {x}.u)"))
  else
    -- the rewritten texts (header added) go through the literal pass as any other file
    elaborateUnit p.unitPath (UImplicit.fsOf p fs) checkOnly

/-- `elaborateU` on the real file system (`SceFront.loadWith`, with `checkOnly`). With the
environment variable `SCC_IMPLICIT_UNIT` set (a prototype, off by default: `1`, `from` or `dedup`,
`UImplicit.modeOf`), the root is elaborated as its implicit unit (`elaborateImplicit`) instead. -/
def elaborateUIO (input : String) (incl : List String) (checkOnly : Bool := false) : IO (Except Err Outcome) := do
  if let some v := (← IO.getEnv "SCC_IMPLICIT_UNIT") then
    if !v.isEmpty && v != "0" then
      let cache ← SceFront.fixLoad (fun fs => (UImplicit.plan fs input incl).probed) SceFront.readIO
      return elaborateImplicit input incl (SceFront.cacheFS cache) (UImplicit.modeOf v) checkOnly
  let cache ← SceFront.loadWith SceFront.readIO input incl checkOnly
  return elaborateU input incl (SceFront.cacheFS cache) checkOnly

end Scc.UFront
