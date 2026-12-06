/-
# SceFront — the front half of `sce` as a library

`elaborate root incl fs` does what `sce` does to a `.u` root before its live stage: it finds the imports
(`-I` directories, the importer's directory, `.i` preferred for the importers' view), parses and elaborates
every unit, checks each unit's blocks (`UDiag.diagnose`), and, when no unit has an error, checks each block
against the whole program (`checkDecl`), then `checkProg` itself, then the scope (`ProgScopeOKW`). It reads
files only through `fs` (`loadWith` and `elaborateIO` read them for a client). `SceRun.runU` is `elaborate`
followed by the live stage and emission, so `sce` and any other client elaborate identically.

Nothing here is trusted: every verdict is the checker's (shared, not copied). A client takes the program
from `Front.checked?`, which runs `checkProg`, `ProgScopeOKW` and `rtCheck` on it directly and returns it
with their proofs (`Checked`). The round trip of the printer and parser is checked per program (`RoundTrip`,
decided by `rtCheck`; `rtCheck_iff` proves the check equivalent to the property), not proved for all
programs, and only at run time: the parser is `partial`, so the kernel cannot evaluate `rtCheck`. The
`checkProg` and `ProgScopeOKW` parts are kernel-reducible.
-/
import WeakCore.SceCli
import WeakCore.UDiag
import WeakCore.TermScopeW

namespace SceRun
open CoreLang CoreTerm Syntax UnElab USyntax UDiag SceCli

/-! ## Diagnostics across files -/

/-- A secondary range, possibly in another file, with its message. -/
structure Note where
  file : String
  rng  : Rng
  msg  : String := ""
  deriving Repr, Inhabited

/-- A diagnostic with its exit class (`1` parse, `3` import/interface, `2` check, `0` warning). -/
structure SDiag where
  cls    : Nat
  d      : Diag
  xnotes : List Note := []
  /-- printed as the message alone (a live error of the `--threads` scenario, which has no source position) -/
  bare   : Bool := false
  deriving Repr, Inhabited

def mkD (cls : Nat) (file msg : String) (rng : Rng) (block : Option String := none) (xnotes : List Note := []) :
    SDiag :=
  { cls, d := { file := file, block := block, msg := msg, at_ := rng }, xnotes }

def at1 : Rng := { line := 1, col := 1, eline := 1, ecol := 2 }

def errRng (e : Err) : Rng := { line := e.line, col := e.col, eline := e.line, ecol := e.col + 1 }

/-- The file system `sce` sees: a file's text, or the reason it cannot be read. -/
abbrev FS := String → Except String String

structure Result where
  stdout : String := ""
  stderr : String := ""
  write  : Option (String × String) := none
  /-- `--live-proof`: the instance file to write and build (`Sce.lean` builds it). -/
  proof  : Option (String × String) := none
  /-- The PROVED lines, printed (by `Sce.lean`) only once the instance file has built. -/
  proved : List String := []
  /-- `--live-proof` with eligible certificates: the directory `root.cert`, the text of
  its `prog.lean`, and per scenario its directory, its PROVED lines and its files (relative, in build order). -/
  cert   : Option (String × String × List (String × List String × List (String × String))) := none
  code   : Nat := 0
  deriving Repr, Inhabited, BEq

def srcOf (fs : FS) (f : String) : String := match fs f with | .ok s => s | .error _ => ""

def exists_ (fs : FS) (f : String) : Bool := match fs f with | .ok _ => true | .error _ => false

def renderS (fs : FS) (s : SDiag) : String :=
  if s.bare then s.d.msg else
  let main := render (srcOf fs s.d.file) s.d
  let notes := s.xnotes.map fun n =>
    let lines := ((srcOf fs n.file).splitOn "\n").toArray
    let w := (toString n.rng.line).length
    String.intercalate "\n" ((s!"{n.file}:{n.rng.line}:{n.rng.col}: note:" ++ (if n.msg.isEmpty then "" else " " ++ n.msg)) :: excerpt lines w n.rng)
  String.intercalate "\n" (main :: notes)

/-- The exit code of a list of diagnostics: the first failing stage, parse → import → check → live. -/
def codeOf (ds : List SDiag) : Nat :=
  if ds.any (·.cls == 1) then 1 else if ds.any (·.cls == 3) then 3 else if ds.any (·.cls == 2) then 2
  else if ds.any (·.cls == 5) then 5 else if ds.any (·.cls == 4) then 4 else 0

def isErr (s : SDiag) : Bool := s.cls != 0

/-! ## Paths -/

def dirOf (f : String) : String :=
  match f.splitOn "/" with
  | [] | [_] => "."
  | ps => "/".intercalate ps.dropLast

def joinP (d x : String) : String := if d == "." then x else d ++ "/" ++ x

def baseName (f : String) : String :=
  let b := (f.splitOn "/").getLast?.getD f
  match b.splitOn "." with
  | [] | [_] => b
  | ps => ".".intercalate ps.dropLast

/-! ## Imports -/

/-- The `import` lines of a source: the module name and the range `import X`. -/
def importsOf (src : String) : List (String × Rng) :=
  match ulex src with
  | .error _ => []
  | .ok (toks, _) =>
    let rec go (i : Nat) (fuel : Nat) (acc : List (String × Rng)) : List (String × Rng) :=
      match fuel with
      | 0 => acc.reverse
      | f + 1 =>
        match toks[i]?, toks[i + 1]? with
        | some ⟨.id "import", l, c⟩, some ⟨.id n, l2, c2⟩ | some ⟨.id "import", l, c⟩, some ⟨.qid n, l2, c2⟩ =>
            let e := if l2 == l then c2 + n.length else c + 6
            go (i + 2) f ((n, { line := l, col := c, eline := l, ecol := e }) :: acc)
        | _, _ => acc.reverse
    go 0 toks.size []

structure UnitF where
  name  : String
  ufile : Option String
  ifile : Option String
  deriving Repr, Inhabited, BEq

structure LState where
  done  : List UnitF := []     -- dependencies first
  diags : List SDiag := []
  /-- every path looked up (for `Sce.lean`, which reads them before the pure run) -/
  probed : List String := []

/-- A frame of the import stack: the unit, and the import (file, range) that entered it. -/
structure Frame where
  name  : String
  via   : Option Note
  deriving Inhabited

def find (fs : FS) (dirs : List String) (f : String) : Option String :=
  (dirs.map (joinP · f)).find? (exists_ fs)

/-- Depth-first over the imports of `file`, `stk` the units being loaded (innermost first). -/
def loadImports (fs : FS) (incl : List String) (checkOnly : Bool) :
    Nat → List Frame → String → LState → LState
  | 0, _, _, st => st
  | fuel + 1, stk, file, st =>
    (importsOf (srcOf fs file)).foldl (init := st) fun st (x, rng) =>
      let here : Note := { file, rng, msg := SceText.importsHere ((stk.head?.map (·.name)).getD "") x }
      if let some k := stk.findIdx? (·.name == x) then
        -- the cycle: `x`, the units entered after it, back to `x`; a note on each import line entering them
        let inner := (stk.take k).reverse
        let names := x :: inner.map (·.name) ++ [x]
        let d := mkD 3 file (SceText.importCycle names) rng (xnotes := inner.filterMap (·.via))
        { st with diags := st.diags ++ [d] }
      else if st.done.any (·.name == x) then st
      else
        let dirs := dirOf file :: incl
        let st := { st with probed := st.probed ++ dirs.flatMap fun d => [joinP d (x ++ ".i"), joinP d (x ++ ".u")] }
        let fi := find fs dirs (x ++ ".i")
        let fu := find fs dirs (x ++ ".u")
        match fi, fu with
        | none, none => { st with diags := st.diags ++ [mkD 3 file (SceText.importNotFound x dirs) rng] }
        | _, _ =>
          let st := if fu.isNone && !checkOnly then
              { st with diags := st.diags ++ [mkD 3 file (SceText.importNoImpl x) rng] }
            else st
          let f := fu.getD (fi.getD "")
          let st := loadImports fs incl checkOnly fuel ({ name := x, via := some here } :: stk) f st
          if st.done.any (·.name == x) then st
          else { st with done := st.done ++ [{ name := x, ufile := fu, ifile := fi }] }

/-! ## Units -/

/-- The range of the first occurrence of `n` on line `l` at or after column `c`. -/
def nameRng (src : String) (l c : Nat) (n : String) : Rng :=
  let line := ((src.splitOn "\n").toArray)[l - 1]?.getD ""
  let rest := line.toList.drop (c - 1)
  let rec idx (cs : List Char) (i : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | f + 1 => if cs.take n.length == n.toList then some i else match cs with
      | [] => none
      | _ :: t => idx t (i + 1) f
  match idx rest 0 (rest.length + 1) with
  | some i => { line := l, col := c + i, eline := l, ecol := c + i + n.length }
  | none => { line := l, col := c, eline := l, ecol := c + 1 }

/-- The blocks of a parsed unit with the range of each name. -/
def declSites (src : String) (r : UParsed) : List (String × Rng) :=
  (r.unit.items.zip r.itemAt).filterMap fun
    | (.decl d _, (l, c)) => some (d.name, nameRng src l c ("def " ++ d.name) |> fun g =>
        { g with col := g.col + 4 })
    | _ => none

/-- One unit of the elaborated program that has an implementation (`Front.units`). -/
structure UnitOut where
  /-- the unit's `.u` file -/
  file   : String
  /-- its blocks, elaborated -/
  blocks : Prog
  /-- the source span of each node of its blocks that has one (`Span.block`, `Span.path`) -/
  spans  : List Span
  /-- the environment the unit was parsed in: its imports' types and protocols -/
  env    : Env

structure PState where
  env   : Env := {}
  prog  : Prog := []
  /-- per unit with an implementation: file, its blocks, spans, and the env it was parsed in -/
  units : List UnitOut := []
  sites : List (String × Note) := []
  diags : List SDiag := []
  /-- the signatures of imported units with an interface but no implementation (`--check-only`) -/
  isigs : Prog := []

def classify (nParse : Nat) (ds : List Diag) : List SDiag :=
  (ds.take nParse).map (fun d => { cls := 1, d }) ++
  (ds.drop nParse).map fun d => { cls := if d.severity == "warning" then 0 else 2, d }

def dupCheck (f : String) (sites : List (String × Note)) (ds : List (String × Rng)) :
    List SDiag × List (String × Note) :=
  ds.foldl (init := (([] : List SDiag), sites)) fun (acc, sites) (n, rng) =>
    match sites.find? (·.1 == n) with
    | some (_, first) =>
        (acc ++ [mkD 3 f (SceText.duplicate n) rng (some n) [{ first with msg := SceText.firstDefinedHere }]], sites)
    | none => (acc, sites ++ [(n, { file := f, rng })])

def processUnit (fs : FS) (st : PState) (u : UnitF) : PState :=
  let env0 := st.env
  let st := match u.ufile with
    | none => st
    | some f =>
      let src := srcOf fs f
      let r := parseUnitAll src env0
      let ds := classify r.errs.length (diagnose f src env0)
      let own := elabProg r.unit.decls
      let (dups, sites) := dupCheck f st.sites (declSites src r)
      { st with env := r.env, prog := st.prog ++ own, units := st.units ++ [{ file := f, blocks := own, spans := r.spans.toList, env := env0 }],
                sites := sites, diags := st.diags ++ ds ++ dups }
  match u.ifile with
  | none => st
  | some fi =>
    let src := srcOf fs fi
    let r := parseUnitAll src env0 (isI := true)
    -- the importers see the interface
    let sigs := if u.ufile.isSome then [] else r.unit.items.filterMap fun | .sig d _ => some d | _ => none
    { st with env := r.env, isigs := st.isigs ++ sigs, diags := st.diags ++ r.errs.map fun e => mkD 1 fi e.msg (errRng e) }

/-! ## The scope check, placed -/

/-- The first block failing the scope check, with the reason: the verdict is `ProgScopeOK`'s and `declWrapOK`'s
(per block, as `ProgScopeOKW` is their conjunction over the blocks); the reason is `checkW`'s message where it
fails, else the name of the failing predicate. -/
def scopeFail (p : Prog) (ctx : Prog := []) : Option (String × String) :=
  let q := ctx ++ p
  p.findSome? fun d =>
    if !TermScope.ProgScopeOK [d] then some (d.name, "ProgScopeOK")
    else if TermScope.declWrapOK q d then none
    else match TermScope.checkW q { inames := d.idx.reverse, vars := [(d.arg, d.argTy, true)], ret := d.retTy,
                                    ke := d.tparams.reverse.map some } d.body with
      | .error m => some (d.name, m)
      | .ok _ => some (d.name, "wrapOK")

/-- With no context, `scopeFail` is exactly `ProgScopeOKW`'s verdict. -/
theorem scopeFail_none {p : Prog} (h : scopeFail p = none) : TermScope.ProgScopeOKW p = true := by
  simp only [scopeFail, List.nil_append, List.findSome?_eq_none_iff] at h
  simp only [TermScope.ProgScopeOKW, TermScope.ProgWrapOK, TermScope.ProgScopeOK, Bool.and_eq_true,
    List.all_eq_true]
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · have := h d hd
    by_cases h1 : TermScope.ProgScopeOK [d] = true
    · simpa [TermScope.ProgScopeOK] using h1
    · simp [h1] at this
  · have := h d hd
    by_cases h1 : TermScope.ProgScopeOK [d] = true
    · by_cases h2 : TermScope.declWrapOK p d = true
      · exact h2
      · revert this
        simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ite_false]
        split <;> simp
    · simp [h1] at this

/-! ## Emission and re-check -/

/-- Re-parse an emitted text (in `env`) and re-check it against the program it was printed from (`ctx`: the
blocks it may call that it does not contain); `some reason` if that fails. -/
def recheck (text : String) (env : Env) (ctx want : Prog) : Option String :=
  match SceSyntax.parseProg text env with
  | .error e => some (toString e)
  | .ok q =>
    if !(q.length == want.length && (want.zip q).all fun (a, b) => SceSyntax.sameDecl a b) then some SceText.rDiffers
    else match q.forM (checkDecl (ctx ++ q)) with
      | .error m => some m
      | .ok _ => if ctx.isEmpty then (scopeFail q).map fun (_, r) => SceText.rScope r else none

def errText (fs : FS) (ds : List SDiag) : String :=
  let e := String.intercalate "\n" (ds.map (renderS fs))
  if e.isEmpty then "" else e ++ "\n"

end SceRun

namespace SceFront
open CoreLang CoreTerm Syntax UnElab USyntax UDiag SceRun

/-! The exit classes of `SDiag.cls` (named constants; `cls` stays a `Nat`). -/
namespace DiagClass
/-- A warning (exit 0). -/
def warning : Nat := 0
/-- A parse error (exit 1). -/
def parse : Nat := 1
/-- A check error (exit 2). -/
def check : Nat := 2
/-- An import, interface or duplicate-name error (exit 3). -/
def imports : Nat := 3
/-- An unreadable root file (exit 4): `sce` reports an unreadable root before any diagnostic; as a diagnostic it comes only from `elaborate`. -/
def io : Nat := 4
/-- A live-stage error (exit 5); never produced by `elaborate`. -/
def live : Nat := 5
end DiagClass

/-- An error (any class but `DiagClass.warning`). -/
abbrev SDiag.isError (s : SDiag) : Bool := isErr s

/-- What `elaborate` returns: the elaborated program and everything `sce` reports about it. -/
structure Front where
  /-- The elaborated program, dependencies first: a whole program only when `isigs` is empty; take it from
  `checked?`. -/
  prog    : Prog
  /-- Each unit with an implementation, dependencies first. -/
  units   : List UnitOut
  /-- Each block name with the file and range of its name in the source. -/
  sites   : List (String × Note)
  /-- Every diagnostic, in `sce`'s order. Class 1 is a parse error, 3 an import, interface or duplicate-name
  error, 2 a check error, 0 a warning, and 4 an unreadable root file (printed as the message alone). Class 5
  (the live stage) never comes from `elaborate`. The classes are named in `DiagClass`. -/
  diags   : List SDiag
  /-- The environment the root unit was parsed in: its imports' types and protocols. -/
  rootEnv : Env
  /-- With `checkOnly`: the signatures of imported units that have an interface but no implementation;
  otherwise empty. When it is not empty, `prog` is not a whole program (it may call blocks it does not
  contain), and `checked?` is `none`. -/
  isigs   : Prog := []

def loadRoot (fs : FS) (input : String) (incl : List String) (checkOnly : Bool) : LState :=
  loadImports fs incl checkOnly 64 [{ name := baseName input, via := none }] input {}

/-- `sce`'s front half on the root `input`. `incl` lists the `-I` directories, in order. With `checkOnly`
(`sce --check-only`), an import with an interface and no implementation is allowed, and its signatures are
the context of the whole-program check. When every block passes `checkDecl` but `checkProg` rejects the
program (a whole program only), the result has a class 2 diagnostic with `checkProg`'s own message. -/
def elaborate (input : String) (incl : List String) (fs : FS) (checkOnly : Bool := false) : Front :=
  match fs input with
  | .error e =>
    { prog := [], units := [], sites := [], rootEnv := {},
      diags := [{ cls := DiagClass.io, d := { file := input, msg := SceText.cannotRead input e, at_ := at1 },
                  bare := true }] }
  | .ok _ =>
  let ls := loadRoot fs input incl checkOnly
  let units := ls.done ++ [{ name := baseName input, ufile := some input, ifile := none }]
  let ps := units.foldl (processUnit fs) {}
  let ds := ls.diags ++ ps.diags
  -- the whole program (only when every unit is clean): a checker error is placed on its block
  let ds := if ds.any isErr then ds else
    ds ++ ps.prog.filterMap fun d => match checkDecl (ps.isigs ++ ps.prog) d with
      | .ok _ => none
      | .error m =>
        let site := (ps.sites.find? (·.1 == d.name)).map (·.2)
        some (mkD 2 ((site.map (·.file)).getD input) m ((site.map (·.rng)).getD at1) (some d.name))
  let ds := if ds.any isErr || !ps.isigs.isEmpty then ds else match checkProg ps.prog with
    | .ok _ => ds
    | .error m => ds ++ [{ cls := DiagClass.check, d := { file := input, msg := m, at_ := at1 }, bare := true }]
  let ds := if ds.any isErr then ds else match scopeFail ps.prog ps.isigs with
    | some (b, r) =>
        let site := (ps.sites.find? (·.1 == b)).map (·.2)
        ds ++ [mkD 2 ((site.map (·.file)).getD input) (SceText.scopeError r) ((site.map (·.rng)).getD at1)
                (if b.isEmpty then none else some b)]
    | none => ds
  { prog := ps.prog, units := ps.units, sites := ps.sites, diags := ds, isigs := ps.isigs,
    rootEnv := match ps.units.getLast? with | some u => u.env | none => {} }

/-- The files `elaborate input incl _ checkOnly` may read, given what `fs` can read so far: the root and every
import candidate looked up. A client reads them and calls `probes` again until no new file appears;
`loadWith` does that. -/
def probes (input : String) (incl : List String) (fs : FS) (checkOnly : Bool := false) : List String :=
  input :: (loadRoot fs input incl checkOnly).probed

/-- The file system of a cache: a file not in it is "not read". -/
def cacheFS (cache : List (String × Except String String)) : FS := fun f =>
  match cache.find? (·.1 == f) with
  | some (_, r) => r
  | none => .error "not read"

def fixLoad {m : Type → Type} [Monad m] (probe : FS → List String) (read : String → m (Except String String)) :
    m (List (String × Except String String)) := do
  let mut cache : List (String × Except String String) := []
  for _ in [0:1000] do
    let new := (probe (cacheFS cache)).eraseDups.filter fun f => !cache.any (·.1 == f)
    if new.isEmpty then break
    for f in new do
      cache := cache ++ [(f, ← read f)]
  return cache

/-- Reads, with `read`, every file `elaborate input incl _ checkOnly` may look at: `probes` again and again
until no new file appears (at most 1000 rounds), as `sce` does. The result is a cache for `cacheFS`. -/
def loadWith {m : Type → Type} [Monad m] (read : String → m (Except String String)) (input : String)
    (incl : List String) (checkOnly : Bool := false) : m (List (String × Except String String)) :=
  fixLoad (fun fs => probes input incl fs checkOnly) read

def readIO (f : String) : IO (Except String String) := do
  try return .ok (← IO.FS.readFile f) catch e => return .error (toString e)

/-- `elaborate` on the real file system: `loadWith` with `IO.FS.readFile`, then `elaborate`. -/
def elaborateIO (input : String) (incl : List String) (checkOnly : Bool := false) : IO Front := do
  let cache ← loadWith readIO input incl checkOnly
  return elaborate input incl (cacheFS cache) checkOnly

/-- Decides `RoundTrip` by printing and re-parsing. -/
def rtCheck (p : Prog) : Bool :=
  match SceSyntax.parseProg (SceSyntax.showProg p) with
  | .ok q => q.length == p.length && (p.zip q).all fun (a, b) => SceSyntax.sameDecl a b
  | .error _ => false

/-- The printed program parses back to the same program: `SceSyntax.parseProg (SceSyntax.showProg p)` succeeds
(window drop: `SceSyntax`, which prints and reads the window forms; on our window-free test programs it prints as
`Syntax.showProg` and reads as `Syntax.parseProg`), with as many
blocks as `p`, each `sameDecl` to its original. `sameDecl` compares the blocks' fields and the `repr` text
of their bodies. Stated for the empty environment and for the program text alone (no header line); this is
how `sce` emits a whole program. -/
def RoundTrip (p : Prog) : Prop :=
  ∃ q, SceSyntax.parseProg (SceSyntax.showProg p) = .ok q ∧ q.length = p.length ∧
    ∀ a b, (a, b) ∈ p.zip q → SceSyntax.sameDecl a b = true

/-- The check decides exactly the property. -/
theorem rtCheck_iff (p : Prog) : rtCheck p = true ↔ RoundTrip p := by
  constructor
  · intro h
    unfold rtCheck at h
    split at h
    · rename_i q hq
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      exact ⟨q, hq, h.1, fun a b hab => h.2 (a, b) hab⟩
    · simp at h
  · rintro ⟨q, hq, hl, hall⟩
    simp only [rtCheck, hq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact ⟨hl, fun x hx => hall x.1 x.2 hx⟩

instance (p : Prog) : Decidable (RoundTrip p) := decidable_of_iff _ (rtCheck_iff p)

/-- No error diagnostic, and the round trip of the elaborated program is checked (`rtCheck`). With
`checkOnly` this can hold for a program that is not whole (`isigs`); use `checked?` for the program. -/
def Front.ok (f : Front) : Bool := !f.diags.any isErr && rtCheck f.prog

/-- When `Front.ok` holds, `RoundTrip` holds for that program (checked per program, not proved in general;
usable at run time only, since the kernel cannot evaluate the parser). -/
theorem Front.ok_roundTrip {f : Front} (h : f.ok = true) : RoundTrip f.prog := by
  simp only [Front.ok, Bool.and_eq_true] at h
  exact (rtCheck_iff _).1 h.2

/-- A whole program with the proofs a client needs: it is accepted by `checkProg`, it passes the scope check,
and its round trip is checked (`RoundTrip`, at run time). -/
structure Checked where
  prog    : Prog
  checked : checkProg prog = .ok ()
  scope   : TermScope.ProgScopeOKW prog = true
  rt      : RoundTrip prog

/-- The elaborated program with its proofs: `some` only when no diagnostic is an error, `isigs` is empty,
and `checkProg`, `ProgScopeOKW` and `rtCheck` all accept `prog` (each run here, directly). -/
def Front.checked? (f : Front) : Option Checked :=
  if f.diags.any isErr || !f.isigs.isEmpty then none else
  match hc : checkProg f.prog, hs : TermScope.ProgScopeOKW f.prog, hr : rtCheck f.prog with
  | .ok (), true, true => some ⟨f.prog, hc, hs, (rtCheck_iff _).1 hr⟩
  | _, _, _ => none

/-- `checked?` returns the elaborated program itself. -/
theorem Front.checked_prog {f : Front} {c : Checked} (h : f.checked? = some c) : c.prog = f.prog := by
  unfold Front.checked? at h
  split at h
  · simp at h
  · split at h
    · cases h; rfl
    · simp at h

/-- The source span of a node of the elaborated program: its block and its path (child indices from the
block's body, as `Span.path`), with the `.u` file it came from (`UnitOut.file`); `none` for a node with no
span (e.g. one the elaboration introduced). -/
def Front.spanOf (f : Front) (block : String) (path : List Nat) : Option (String × Span) :=
  f.units.findSome? fun u => (spanAt u.spans block path).map (u.file, ·)

/-! ## Units

Added beside the legacy loader, which is unchanged: `elaborate`, `probes`, `loadWith`, `readIO`, `cacheFS`, `Front`
keep their signatures and behaviour.  `elaborateUnit unitFile fs` reads a unit file (the only kind of file that
names files), parses every listed `.i`/`.u` file in unit mode (`USyntax.parseFileM`), checks each module against
the interfaces it implements (K1–K5), and assembles the same `Front` as `elaborate`, with the core names mapped
back to source names in every message (`UFront.names`).  Core block names are `flatName` (Form B). -/

/-- `s` without its last character. -/
def dropLast1 (s : String) : String := String.ofList s.toList.dropLast

/-- The words of a line (separated by spaces, tabs, carriage returns). -/
def wordsOf (s : String) : List String :=
  let (ws, w) := s.toList.foldl (fun (ws, w) c =>
      if c == ' ' || c == '\t' || c == '\r' then (if w.isEmpty then ws else ws ++ [w], "") else (ws, w.push c))
    (([] : List String), "")
  if w.isEmpty then ws else ws ++ [w]

/-- (§6.2, Form B) The core name of item `x` of interface or module `q`: `_` length(q) q `_` x. -/
def flatName (q x : String) : String := "_" ++ toString q.length ++ q ++ "_" ++ x

/-- (§2.1) A unit file, read. -/
structure UnitDesc where
  name   : String := ""
  file   : String := ""
  uses   : List (String × Rng) := []
  ifaces : List (String × Rng) := []
  mods   : List (String × Rng) := []
  root   : Option (String × Rng) := none
  deriving Inhabited

/-- (§2.1) Read a unit file: `unit NAME`, then one entry per line (`uses`/`interface`/`module` "PATH", `root
NAME`); `--` comments; relative paths from the unit file's directory. -/
def parseUnitFile (file src : String) : UnitDesc × List SDiag := Id.run do
  let lines := src.splitOn "\n"
  let mut u : UnitDesc := { file }
  let mut ds : List SDiag := []
  let mut sawUnit := false
  let mut seen : List String := []
  for (ln, i) in lines.zip (List.range lines.length) do
    let l := i + 1
    let body := (ln.splitOn "--").headD ""
    let ws := wordsOf body
    let rng (w : String) : Rng :=
      let c := ((ln.splitOn w).headD "").length + 1
      { line := l, col := c, eline := l, ecol := c + w.length }
    let unq (w : String) : Option String :=
      if w.length ≥ 2 && w.startsWith "\"" && w.endsWith "\"" then some (dropLast1 (String.ofList (w.toList.drop 1))) else none
    match ws with
    | [] => pure ()
    | ["unit", n] =>
        if sawUnit then ds := ds ++ [mkD 1 file "a unit file names its unit once" (rng "unit")]
        else if !validName n || mangledLike n then ds := ds ++ [mkD 1 file s!"'{n}' is not a plain name" (rng n)]
        else u := { u with name := n }
        sawUnit := true
    | [kw, w] =>
        if !sawUnit then ds := ds ++ [mkD 1 file "a unit file begins with `unit NAME`" (rng kw)]
        else if kw == "root" then
          if u.root.isSome then ds := ds ++ [mkD 3 file "a unit has at most one root" (rng kw)]
          else u := { u with root := some (w, rng w) }
        else match unq w with
          | none => ds := ds ++ [mkD 1 file s!"expected a quoted path after {kw}, found {w}" (rng w)]
          | some p =>
            let path := if p.startsWith "/" then p else joinP (dirOf file) p
            if seen.contains path then ds := ds ++ [mkD 3 file s!"{p} is listed twice" (rng w)]
            else
              seen := seen ++ [path]
              let ext (e : String) : List SDiag :=
                if path.endsWith e then [] else
                  [{ cls := 0, d := { file, severity := "warning", msg := s!"{kw} {p}: the conventional extension is {e}", at_ := rng w } }]
              if kw == "uses" then u := { u with uses := u.uses ++ [(path, rng w)] }; ds := ds ++ ext ".unit"
              else if kw == "interface" then u := { u with ifaces := u.ifaces ++ [(path, rng w)] }; ds := ds ++ ext ".i"
              else if kw == "module" then u := { u with mods := u.mods ++ [(path, rng w)] }; ds := ds ++ ext ".u"
              else ds := ds ++ [mkD 1 file s!"unknown unit-file entry '{kw}' (uses, interface, module, root)" (rng kw)]
    | kw :: _ => ds := ds ++ [mkD 1 file s!"malformed unit-file line (one entry per line: {kw} \"PATH\")" (rng kw)]
  if !sawUnit then ds := ds ++ [mkD 1 file "a unit file begins with `unit NAME`" at1]
  return (u, ds)

/-- The unit files reachable through `uses`, depth first, each once; a cycle is reported (class 3). -/
def loadUnits (fs : FS) : Nat → List String → String → (List UnitDesc × List SDiag) → (List UnitDesc × List SDiag)
  | 0, _, _, acc => acc
  | fuel + 1, stk, file, (us, ds) =>
    if us.any (·.file == file) then (us, ds) else
    match fs file with
    | .error e => (us, ds ++ [mkD 3 file (SceText.cannotRead file e) at1])
    | .ok src =>
      let (u, ds1) := parseUnitFile file src
      let (us, ds) := u.uses.foldl (init := (us, ds ++ ds1)) fun (us, ds) (p, r) =>
        if stk.contains p || p == file then (us, ds ++ [mkD 3 file s!"uses cycle: {" -> ".intercalate ((file :: stk).reverse ++ [p])}" r])
        else loadUnits fs fuel (file :: stk) p (us, ds)
      if us.any (·.file == file) then (us, ds) else (us ++ [u], ds)

/-- What an interface gives its importers (§5.1): its blocks (short name, signature with the core name), its
type and protocol entries (short names), and which of its types are index aliases. -/
structure Exports where
  blocks  : List (String × Decl) := []
  full    : List String := []
  types   : List (String × Nat × (List Ty → Ty)) := []
  protos  : List (String × Proto) := []
  protos2 : List (String × Proto2) := []
  /-- (§15.1) its constants -/
  consts  : List (String × Nat) := []

/-- One parsed file of a unit, with the tables it was parsed with. -/
structure FileOut where
  file   : String
  src    : String
  header : Header
  r      : UParsed
  env    : Env
  /-- short ↦ core for its own blocks -/
  own    : List (String × String)
  sites  : List (String × Nat × Nat)

/-- (§4.1 K1) The first component in which two block headers differ, or `none`. -/
def hdrDiff (a b : Decl) : Option String :=
  if a.kind != b.kind then some "the kind (device, restricted[…]) differs"
  else if a.tparams.length != b.tparams.length then
    some s!"the number of type parameters differs ({a.tparams.length} here, {b.tparams.length} in the interface)"
  else match ((a.tparams.zip b.tparams).zip (List.range a.tparams.length)).find? (fun ((x, y), _) => x != y) with
    | some (_, k) => some s!"type parameter {k + 1} has a different kind"
    | none =>
      if a.idx.length != b.idx.length then
        some s!"the number of index parameters differs ({a.idx.length} here, {b.idx.length} in the interface)"
      else if a.idx.map (a.swapIdx.contains ·) != b.idx.map (b.swapIdx.contains ·) then
        some "the `swap` index parameters differ"
      else if a.argTy != b.argTy then
        some s!"the argument type differs: {showType a.argTy} here, {showType b.argTy} in the interface"
      else if a.retTy != b.retTy then
        some s!"the result type differs: {showType a.retTy} here, {showType b.retTy} in the interface"
      else none

/-- (§7) Every maximal run of identifier characters in `m` that is a core name in `tbl` becomes its source name. -/
def mapNames (tbl : List (String × String)) (m : String) : String :=
  if tbl.isEmpty then m else
  let flush (w : String) : String :=
    if w.isEmpty then w else match tbl.find? (·.1 == w) with
      | some (_, s) => s
      | none => w
  let (acc, w) := m.toList.foldl (fun (acc, w) c =>
      if isIdChar c then (acc, w.push c) else (acc ++ flush w ++ c.toString, "")) ("", "")
  acc ++ flush w

/-- What `elaborateUnit` returns: the `Front` (exactly as `elaborate`'s, its messages mapped to source names), the
core ↦ source name table, and the root module (file, source, parse) for the live stage. -/
structure UFront where
  front : Front
  names : List (String × String) := []
  root  : Option (String × String × UParsed) := none

/-- Every file `elaborateUnit unitFile` may read, given what `fs` can read so far. -/
def probesUnit (unitFile : String) (fs : FS) : List String :=
  let (us, _) := loadUnits fs 64 [] unitFile ([], [])
  unitFile :: us.flatMap fun u => u.uses.map (·.1) ++ u.ifaces.map (·.1) ++ u.mods.map (·.1)

/-- `loadWith` for a unit file. -/
def loadUnitWith {m : Type → Type} [Monad m] (read : String → m (Except String String)) (unitFile : String) :
    m (List (String × Except String String)) :=
  fixLoad (fun fs => probesUnit unitFile fs) read

/-- Interfaces in import order (`all`: every interface name); the second list is what a cycle leaves. -/
def topoIfs : Nat → List String → List String → List (String × String × Header × String) → List String × List String
  | 0, _, done, todo => (done, todo.map (·.1))
  | f + 1, all, done, todo =>
    let ready := todo.filter fun (_, _, h, _) =>
      (h.imports ++ h.froms.map (·.1)).all fun j => done.contains j || !all.contains j
    if ready.isEmpty then (done, todo.map (·.1))
    else topoIfs f all (done ++ ready.map (·.1)) (todo.filter fun (n, _, _, _) => !ready.any (·.1 == n))

/-- The exports of interface `j` (empty if unknown). -/
def exportsOf (ex : List (String × Exports)) (j : String) : Exports :=
  match ex.find? (fun (p : String × Exports) => p.1 == j) with
  | some (_, e) => e
  | none => {}

/-- (§2, §4, §5, §7) `sce`'s front half on a unit file. -/
def elaborateUnit (unitFile : String) (fs : FS) (checkOnly : Bool := false) : UFront := Id.run do
  let emptyFront (ds : List SDiag) : UFront :=
    { front := { prog := [], units := [], sites := [], rootEnv := {}, diags := ds } }
  if let .error e := fs unitFile then
    return emptyFront [{ cls := DiagClass.io, d := { file := unitFile, msg := SceText.cannotRead unitFile e, at_ := at1 },
                         bare := true }]
  let (units, ds0) := loadUnits fs 64 [] unitFile ([], [])
  let mut ds := ds0
  let some top := units.find? (·.file == unitFile) | return emptyFront ds
  -- every listed file: its header (class 1 on a missing or wrong header; class 3 on an unreadable file)
  let mut ifs : List (String × String × Header × String) := []   -- name, file, header, unit file
  let mut mods : List (String × String × Header × String) := []
  for u in units do
    for (p, r) in u.ifaces ++ u.mods do
      match fs p with
      | .error e => ds := ds ++ [mkD 3 u.file (SceText.cannotRead p e) r]
      | .ok src =>
        match headerOf src with
        | .error e => ds := ds ++ [mkD 1 p e.msg (errRng e)]
        | .ok h =>
          let listedI := u.ifaces.any (·.1 == p)
          if h.isI != listedI then
            ds := ds ++ [mkD 3 u.file s!"{p} is listed as {if listedI then "an interface" else "a module"} but begins with {if h.isI then "interface" else "module"}" r]
          else if h.isI then
            if ifs.any (·.1 == h.name) then ds := ds ++ [mkD 3 p s!"interface {h.name} is defined twice" at1]
            else ifs := ifs ++ [(h.name, p, h, u.file)]
          else
            if mods.any (·.1 == h.name) then ds := ds ++ [mkD 3 p s!"module {h.name} is defined twice" at1]
            else mods := mods ++ [(h.name, p, h, u.file)]
  -- N3: a module may have an interface's name only if it implements it
  for (n, p, h, _) in mods do
    if ifs.any (·.1 == n) && !h.impls.contains n then
      ds := ds ++ [mkD 3 p s!"module {n} has the name of an interface it does not implement" at1]
  -- K5 (existence) and visibility: a file may name the interfaces of its own unit and of the units it uses
  let visibleIn (uf : String) : List String :=
    let us := match units.find? (fun (u : UnitDesc) => u.file == uf) with
      | some u => uf :: u.uses.map (fun (p : String × Rng) => p.1)
      | none => [uf]
    (ifs.filter fun (_, _, _, f) => us.contains f).map fun (n, _, _, _) => n
  for (_, p, h, uf) in ifs ++ mods do
    for j in h.imports ++ h.froms.map (·.1) ++ h.impls do
      if !(visibleIn uf).contains j then
        ds := ds ++ [mkD 3 p s!"no interface {j} is visible here (interfaces of this unit and of the units it uses)" at1]
  -- the root module (M-main; no root: check only)
  let rootName := top.root.map (·.1)
  if let some (rn, rr) := top.root then
    if !mods.any (·.1 == rn) then ds := ds ++ [mkD 3 unitFile s!"root {rn} names no module of this unit" rr]
  if rootName.isNone && !checkOnly then
    ds := ds ++ [mkD 3 unitFile s!"unit {top.name} has no root; use --check-only to check a library unit" at1]
  if ds.any isErr then return emptyFront ds
  -- the core name of interface item `x` of `i` (M-main: the root's implemented `main` is `main`)
  let rootImpls : List String := match rootName.bind fun rn => mods.find? (·.1 == rn) with
    | some (_, _, h, _) => h.impls
    | none => []
  let coreI (i x : String) : String := if x == "main" && rootImpls.contains i then "main" else flatName i x
  -- interfaces in import order
  let (iorder, cyc) := topoIfs (ifs.length + 1) (ifs.map (·.1)) [] ifs
  if !cyc.isEmpty then
    return emptyFront (ds ++ [mkD 3 unitFile (SceText.importCycle cyc) at1])
  let mut ex : List (String × Exports) := []
  let mut outs : List FileOut := []
  let mut names : List (String × String) := []
  -- the parse environment of a file: imports qualified, `from` names short, implemented interfaces both ways
  let envFor (h : Header) (ex : List (String × Exports)) :
      Env × List (String × String) × List String × List String × List (String × Nat) := Id.run do
      let mut env : Env := {}
      let mut bl : List (String × String) := []
      let mut ia : List String := []
      let mut cs : List (String × Nat) := []
      let get (j : String) : Exports := exportsOf ex j
      let addEx (env : Env) (_j : String) (e : Exports) (spell : String → String) : Env :=
        { env with
          lib := e.blocks.map (·.2) ++ env.lib,
          types := e.types.map (fun (n, x) => (spell n, x)) ++ env.types,
          protos := e.protos.map (fun (n, x) => (spell n, x)) ++ env.protos,
          protos2 := e.protos2.map (fun (n, x) => (spell n, x)) ++ env.protos2 }
      for j in h.imports do
        let e := get j
        env := addEx env j e (j ++ "." ++ ·)
        bl := bl ++ e.blocks.map fun (x, d) => (j ++ "." ++ x, d.name)
        ia := ia ++ (e.types.filter (·.1.endsWith "»")).map fun (n, _) => j ++ "." ++ dropLast1 n
        cs := cs ++ e.consts.map fun (n, v) => (j ++ "." ++ n, v)
      for (j, xs) in h.froms do
        let e := get j
        let pick {α : Type} (l : List (String × α)) : List (String × α) :=
          l.filter fun (n, _) => xs.contains n || xs.contains (dropLast1 n) && n.endsWith "»"
        env := addEx env j { e with blocks := e.blocks.filter (xs.contains ·.1), types := pick e.types,
                                    protos := pick e.protos, protos2 := pick e.protos2 } id
        bl := bl ++ (e.blocks.filter (xs.contains ·.1)).map fun (x, d) => (x, d.name)
        ia := ia ++ ((pick e.types).filter (·.1.endsWith "»")).map fun (n, _) => dropLast1 n
        -- S2: `from J import Lock` also brings Lock's clause labels `Lock.HELD`
        cs := cs ++ e.consts.filter fun (n, _) => xs.contains n || xs.any (fun x => n.startsWith (x ++ "."))
      for i in h.impls do
        let e := get i
        env := addEx env i e (i ++ "." ++ ·)
        env := addEx env i { e with blocks := [] } id
        bl := bl ++ e.blocks.flatMap fun (x, d) => [(x, d.name), (i ++ "." ++ x, d.name)]
        ia := ia ++ (e.types.filter (·.1.endsWith "»")).flatMap fun (n, _) =>
          [dropLast1 n, i ++ "." ++ dropLast1 n]
        cs := cs ++ e.consts.flatMap fun (n, v) => [(n, v), (i ++ "." ++ n, v)]
      return (env, bl, ia, h.imports ++ h.froms.map (·.1) ++ h.impls, cs)
  -- interfaces
  for iname in iorder do
    let some (_, p, h, _) := ifs.find? (·.1 == iname) | continue
    let src := srcOf fs p
    let (env, bl, ia, vis, cs) := envFor h ex
    let own := (declNamesM src).map fun (x, _) => (x, coreI iname x)
    -- a «…» block name consists of identifier characters
    for (x, _) in own do
      if !x.isEmpty && !x.all Syntax.isIdChar then
        ds := ds ++ [mkD 1 p s!"'{x}': in a unit, a «…» block name must consist of identifier characters" at1]
    let bl := bl ++ own.flatMap fun (x, c) => [(x, c), (iname ++ "." ++ x, c)]
    let m : ModCtx := { self := iname, isI := true, blocks := bl, own }
    let pm := parseFileM src env m (iname :: vis) ia cs
    -- N2: every `from` name is declared by its interface
    for (j, xs) in h.froms do
      let e := exportsOf ex j
      for x in xs do
        if !(e.blocks.any (·.1 == x) || e.consts.any (·.1 == x) || e.types.any (fun (n, _) => n == x || n == x ++ "»") || e.protos.any (·.1 == x) || e.protos2.any (·.1 == x)) then
          ds := ds ++ [mkD 3 p s!"interface {j} declares no {x}" at1]
    let newTypes := (pm.r.env.types.take (pm.r.env.types.length - env.types.length)).filter fun (n, _) => !n.startsWith (iname ++ ".")
    let newProtos := (pm.r.env.protos.take (pm.r.env.protos.length - env.protos.length)).filter fun (n, _) => !n.startsWith (iname ++ ".")
    let newProtos2 := (pm.r.env.protos2.take (pm.r.env.protos2.length - env.protos2.length)).filter fun (n, _) => !n.startsWith (iname ++ ".")
    let short (c : String) : String := ((own.find? (·.2 == c)).map (·.1)).getD c
    let sigs := pm.r.unit.items.filterMap fun
      | .sig d _ => some (short d.name, d)
      | .decl d _ => some (short d.name, { elabDecl d with body := Scope.hole })
      | _ => none
    let full := pm.r.unit.items.filterMap fun | .decl d _ => some (short d.name) | _ => none
    ex := ex ++ [(iname, { blocks := sigs, full, types := newTypes, protos := newProtos, protos2 := newProtos2,
                           consts := pm.consts.map fun (n, v, _) => (n, v) })]
    outs := outs ++ [{ file := p, src, header := h, r := pm.r, env, own, sites := pm.sites }]
    names := names ++ own.map fun (x, c) => (c, if c == "main" then "main" else iname ++ "." ++ x)
  -- modules, the root last
  let morder := mods.filter (fun q => some q.1 != rootName) ++ mods.filter (fun q => some q.1 == rootName)
  for (mname, p, h, _) in morder do
    let src := srcOf fs p
    let (env, bl, ia, vis, cs) := envFor h ex
    let isRoot := some mname == rootName
    let implItem (x : String) : Option String :=
      h.impls.findSome? fun i => if (exportsOf ex i).blocks.any (·.1 == x) then some i else none
    let decls := declNamesM src
    -- a «…» block name consists of identifier characters
    for (x, _) in decls do
      if !x.isEmpty && !x.all Syntax.isIdChar then
        ds := ds ++ [mkD 1 p s!"'{x}': in a unit, a «…» block name must consist of identifier characters" at1]
    let own := decls.map fun (x, _) => match implItem x with
      | some i => (x, coreI i x)
      | none => (x, if isRoot && x == "main" then "main" else flatName mname x)
    -- `private` asserts privacy (§3.3)
    for (x, priv) in decls do
      if priv && (implItem x).isSome then
        ds := ds ++ [mkD 3 p s!"{x} is declared by an interface {mname} implements, so it cannot be private" at1]
    let bl := bl ++ own.map fun (x, c) => (x, c)
    let m : ModCtx := { self := mname, isI := false, blocks := bl, own }
    let pm := parseFileM src env m vis ia cs
    -- a scenario in a module other than the root is not run: a warning
    if !isRoot then
      for (it, (l, c)) in pm.r.unit.items.zip pm.r.itemAt do
        if let .scenario sc := it then
          let wmsg := s!"scenario {sc.name} is in module {mname}, not the root module: it is not run"
          let wrng : Rng := { line := l, col := c, eline := l, ecol := c + 8 }
          let w : SDiag := { cls := 0, d := { file := p, severity := "warning", msg := wmsg, at_ := wrng } }
          ds := ds ++ [w]
    -- N2 in a module
    for (j, xs) in h.froms do
      let e := exportsOf ex j
      for x in xs do
        if !(e.blocks.any (·.1 == x) || e.consts.any (·.1 == x) || e.types.any (fun (n, _) => n == x || n == x ++ "»") || e.protos.any (·.1 == x) || e.protos2.any (·.1 == x)) then
          ds := ds ++ [mkD 3 p s!"interface {j} declares no {x}" at1]
    outs := outs ++ [{ file := p, src, header := h, r := pm.r, env, own, sites := pm.sites }]
    names := names ++ own.filterMap fun (x, c) =>
      if (implItem x).isSome then none else some (c, x)
    -- K5: no two implemented interfaces declare the same name
    let implNames := h.impls.flatMap fun i => ((exportsOf ex i).blocks.map (·.1))
    if implNames.eraseDups.length != implNames.length then
      ds := ds ++ [mkD 3 p s!"two interfaces {mname} implements declare the same name" at1]
    -- K1, K2, K3
    let site (c : String) : Rng :=
      match pm.sites.find? (·.1 == c) with
      | some (_, l, col) => { line := l, col, eline := l, ecol := col + 1 }
      | none => at1
    for d in pm.r.unit.decls do
      let d := elabDecl d
      for i in h.impls do
        let e := exportsOf ex i
        match e.blocks.find? (·.2.name == d.name) with
        | some (x, sd) =>
            if e.full.contains x then
              ds := ds ++ [mkD 3 p s!"{i}.{x} is fully defined in interface {i}; a module may not define it again" (site d.name)]
            else match hdrDiff d sd with
              | some why => ds := ds ++ [mkD 3 p s!"{x} does not match its signature in interface {i}: {why}" (site d.name)]
              | none => pure ()
        | none => pure ()
    let envNew := (pm.r.env.types.take (pm.r.env.types.length - env.types.length)).map (·.1) ++
      (pm.r.env.protos.take (pm.r.env.protos.length - env.protos.length)).map (·.1)
    for i in h.impls do
      let e := exportsOf ex i
      for n in envNew do
        if e.types.any (·.1 == n) || e.protos.any (·.1 == n) then
          ds := ds ++ [mkD 3 p s!"{n} is declared by interface {i}; a module takes it from there and may not declare it again" at1]
      for (n, _, l) in pm.consts do
        if e.consts.any (·.1 == n) then
          ds := ds ++ [mkD 3 p s!"constant {n} is declared by interface {i}; a module may not declare it again" { line := l, col := 1, eline := l, ecol := 6 }]
    if isRoot && !own.any (·.2 == "main") then
      ds := ds ++ [mkD 3 p s!"the root module {mname} defines no main" at1]
  -- K4: every signature is defined exactly once (else, with --check-only, it is a placeholder)
  let defined := (outs.filter (!·.header.isI)).flatMap fun o => o.r.unit.decls.map (·.name)
  let mut isigs : Prog := []
  for (i, e) in ex do
    for (x, sd) in e.blocks do
      if !e.full.contains x then
        let n := defined.count sd.name
        if n == 0 then
          if checkOnly then isigs := isigs ++ [sd]
          else ds := ds ++ [mkD 3 unitFile s!"{i}.{x} has no implementation" at1]
        else if n > 1 then ds := ds ++ [mkD 3 unitFile s!"{i}.{x} is defined by {n} modules" at1]
  -- the per-file diagnostics (parse class 1, check class 2, lint warnings) and the program
  let mut prog : Prog := []
  let mut uouts : List UnitOut := []
  let mut sites : List (String × Note) := []
  -- an interface's bodiless signature is not a definition: its site is used only for a block no module defines
  let mut sigSites : List (String × Note) := []
  for o in outs do
    let ds1 := UDiag.diagnoseR o.file o.src o.r o.env
    ds := ds ++ classify o.r.errs.length ds1
    let own := elabProg o.r.unit.decls
    for (c, l, col) in o.sites do
      let w := ((names.find? (·.1 == c)).map (fun q => (shortOf q.2).length)).getD 1
      let rng : Rng := { line := l, col, eline := l, ecol := col + w }
      if o.header.isI && !own.any (·.name == c) then
        sigSites := sigSites ++ [(c, { file := o.file, rng })]
      else
        match sites.find? (·.1 == c) with
        | some (_, first) => ds := ds ++ [mkD 3 o.file (SceText.duplicate c) rng (some c) [{ first with msg := SceText.firstDefinedHere }]]
        | none => sites := sites ++ [(c, { file := o.file, rng })]
    if !own.isEmpty then
      prog := prog ++ own
      uouts := uouts ++ [{ file := o.file, blocks := own, spans := o.r.spans.toList, env := o.env }]
  sites := sites ++ sigSites.filter fun (c, _) => !sites.any (·.1 == c)
  -- the whole program, as `elaborate`
  let placed (b : String) (m : String) : SDiag :=
    let site := (sites.find? (·.1 == b)).map (·.2)
    mkD 2 ((site.map (·.file)).getD unitFile) m ((site.map (·.rng)).getD at1) (some b)
  if !ds.any isErr then
    ds := ds ++ prog.filterMap fun d => match checkDecl (isigs ++ prog) d with
      | .ok _ => none
      | .error m => some (placed d.name m)
  if !ds.any isErr && isigs.isEmpty then
    match checkProg prog with
    | .ok _ => pure ()
    | .error m => ds := ds ++ [{ cls := DiagClass.check, d := { file := unitFile, msg := m, at_ := at1 }, bare := true }]
  if !ds.any isErr then
    match scopeFail prog isigs with
    | some (b, r) => ds := ds ++ [placed b (SceText.scopeError r)]
    | none => pure ()
  -- every message in source names (§7)
  let dsOut := ds.map fun s => { s with d := { s.d with msg := mapNames names s.d.msg, block := s.d.block.map (mapNames names) } }
  let root := (rootName.bind fun rn => outs.find? fun o => o.header.name == rn && !o.header.isI).map fun o => (o.file, o.src, o.r)
  let rootEnv := ((rootName.bind fun rn => outs.find? fun o => o.header.name == rn && !o.header.isI).map (·.env)).getD {}
  return { front := { prog, units := uouts, sites, diags := dsOut, rootEnv, isigs }, names, root }

/-- `elaborateUnit` on the real file system. -/
def elaborateUnitIO (unitFile : String) (checkOnly : Bool := false) : IO UFront := do
  let cache ← loadUnitWith readIO unitFile
  return elaborateUnit unitFile (cacheFS cache) checkOnly

end SceFront

#print axioms SceFront.rtCheck_iff
#print axioms SceFront.Front.ok_roundTrip
#print axioms SceFront.Front.checked_prog
