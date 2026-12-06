import WeakCore.SceFront

/-!
# An implicit unit for a plain `.u` program (prototype)

`plan fs root incl mode` builds, in memory, the unit a plain `.u` root would have, so that WeakCore's
unit elaborator (`SceFront.elaborateUnit`) can check it:

- the root file is the root module;
- each `import X`, of any file reached, found as `X.i` and/or `X.u` (the importer's directory, then
  the `-I` directories, as the legacy loader looks them up) gives interface `X` (from `X.i`) and
  module `X` (from `X.u`; it implements `X` when `X.i` exists); an `X.u` with no `X.i` is listed as
  an interface (an interface may define its blocks), so that it stays importable;
- a file with no header gets one in memory only: `interface X`, `module X [implements X]`, and for
  the root `module R` (`R` its base name). A header-less `X.i` with no imports of its own also gets
  `import` of every import of `X.u`: a legacy interface is read in its importer's environment and
  commonly names the types of the module's imports. The header goes on the first line when that line is
  blank, a comment or an `import` line, so that the file's line numbers are kept; otherwise it is a
  new first line;
- with `Mode.fromAll`, every `import X` of a header-less file also gets `from X import` every name
  `X`'s interface declares (its blocks, types, protocols and constants), so that bare uses keep
  resolving;
- with `Mode.fromDedup`, also: a module's `type N …` line, when its interface declares `N`, becomes a
  blank line (the only change to a file's own text besides the header; line numbers are kept).

The unit file itself (`unitPath`, in the working directory) and the rewritten texts exist only in `fsOf`'s file system. Nothing
on disk changes; the directories only locate files. Nothing here is trusted.
-/

namespace Scc.UImplicit

open SceRun SceFront

/-- How an `import X` is carried over. -/
inductive Mode where
  /-- `import X` stays: importers must name `X`'s items `X.name` (or import them with `from`) -/
  | literal
  /-- `import X` also gets `from X import` every name `X` declares -/
  | fromAll
  /-- as `fromAll`, and a module's `type` item that its interface also declares becomes a blank line
  (a unit module takes its interface's types from the interface) -/
  | fromDedup
  deriving BEq, Repr, Inhabited

/-- One file of the implicit unit. -/
structure Entry where
  path      : String
  /-- the interface or module name -/
  name      : String
  isI       : Bool
  /-- the header was added in memory -/
  synthetic : Bool
  /-- the text the elaborator reads -/
  text      : String
  deriving Repr, Inhabited

/-- The implicit unit of a root. -/
structure Plan where
  unitPath : String
  unitText : String
  rootName : String
  entries  : List Entry := []
  /-- imports found as a `.u` only (listed as interfaces) -/
  uOnly    : List String := []
  /-- (importer, import) pairs found neither as `.i` nor as `.u` -/
  missing  : List (String × String) := []
  /-- every path looked up -/
  probed   : List String := []
  deriving Repr, Inhabited

/-- The header of `src`, if it has one. -/
def headerOf? (src : String) : Option USyntax.Header := (USyntax.headerOf src).toOption

/-- The imports of a file: its header's (`import`, `from`), or the legacy `import` lines. -/
def importNames (src : String) : List String :=
  match headerOf? src with
  | some h => h.imports ++ h.froms.map (·.1)
  | none => (importsOf src).map (·.1)

/-- The identifier at the start of `s`. -/
def identAt (s : String) : String :=
  String.ofList (s.toList.takeWhile fun c => c.isAlphanum || c == '_' || c == '\'')

/-- The names an interface text declares at top level: `def`, `type`, `proto`, `const` items (after
kind prefixes such as `device` or `restricted[…]`), not `private` ones. A text scan: good enough for
the prototype. -/
def declaredNames (src : String) : List String :=
  (src.splitOn "\n").filterMap fun l =>
    if l.isEmpty || l.front.isWhitespace then none else
    let ws := (l.splitOn " ").filter (!·.isEmpty)
    let ws := ws.dropWhile fun w => w == "device" || w.startsWith "restricted"
    match ws with
    | kw :: rest =>
      if kw == "def" || kw == "type" || kw == "proto" || kw == "const" then
        match rest with
        | n :: _ => let x := identAt n; if x.isEmpty then none else some x
        | [] => none
      else none
    | [] => none

/-- A name usable as a unit, interface or module name. -/
def plainName (s : String) : Bool := Syntax.validName s && !USyntax.mangledLike s

/-- The import walk's state. -/
structure St where
  todo     : List String := []
  visited  : List String := []
  /-- import name ↦ (`.i` path, `.u` path), in discovery order -/
  found    : List (String × Option String × Option String) := []
  missing  : List (String × String) := []
  probed   : List String := []

/-- One step of the walk: the file `f` and its imports. -/
def visit (fs : FS) (incl : List String) (st : St) (f : String) : St :=
  if st.visited.contains f then st else
  let st := { st with visited := st.visited ++ [f], probed := st.probed ++ [f] }
  match fs f with
  | .error _ => st
  | .ok src =>
    (importNames src).foldl (init := st) fun st x =>
      if st.found.any (·.1 == x) then st else
      let dirs := dirOf f :: incl
      let st := { st with probed := st.probed ++ dirs.flatMap fun d => [joinP d (x ++ ".i"), joinP d (x ++ ".u")] }
      let fi := find fs dirs (x ++ ".i")
      let fu := find fs dirs (x ++ ".u")
      if fi.isNone && fu.isNone then { st with missing := st.missing ++ [(f, x)] } else
      { st with found := st.found ++ [(x, fi, fu)], todo := st.todo ++ fi.toList ++ fu.toList }

/-- The walk from the root, at most `fuel` files. -/
def walk (fs : FS) (incl : List String) : Nat → St → St
  | 0, st => st
  | fuel + 1, st =>
    match st.todo with
    | [] => st
    | f :: rest => walk fs incl fuel (visit fs incl { st with todo := rest } f)

/-- `src` with the header `hdr` and the `from` clauses `froms` in front: on its first line when that
line is blank, a comment or an `import` line (the line numbers are kept), else on a new first line. -/
def withHeader (hdr : String) (froms : List String) (src : String) : String :=
  let pre := " ".intercalate (hdr :: froms)
  match src.splitOn "\n" with
  | l :: rest =>
    let t := String.ofList (l.toList.dropWhile Char.isWhitespace)
    if t.isEmpty || t.startsWith "--" || t.startsWith "import " then "\n".intercalate ((pre ++ " " ++ l) :: rest)
    else pre ++ "\n" ++ src
  | [] => pre ++ "\n"

/-- The implicit unit of the root `root`, with the `-I` directories `incl`. -/
def plan (fs : FS) (root : String) (incl : List String) (mode : Mode := .literal) : Plan :=
  let st := walk fs incl 512 { todo := [root] }
  let text (f : String) : String := match fs f with | .ok s => s | .error _ => ""
  -- the names each import's interface declares (its `.i`, else its `.u`)
  let decl (x : String) : List String := match st.found.find? (·.1 == x) with
    | some (_, some fi, _) => declaredNames (text fi)
    | some (_, none, some fu) => declaredNames (text fu)
    | _ => []
  let froms (xs : List String) : List String :=
    if mode == .literal then [] else
    xs.filterMap fun x =>
      let ns := decl x
      if ns.isEmpty then none else some s!"from {x} import {", ".intercalate ns}"
  let dedup (iface : Option String) (src : String) : String :=
    match mode, iface with
    | .fromDedup, some fi =>
      let tys := (declaredNames (text fi)).filter fun n =>
        ((text fi).splitOn "\n").any (·.startsWith s!"type {n}")
      "\n".intercalate ((src.splitOn "\n").map fun l =>
        if tys.any fun n => l.startsWith s!"type {n} " || l.startsWith s!"type {n}(" then "" else l)
    | _, _ => src
  let entry (path name : String) (isI : Bool) (hdr : String) (extra : List String := [])
      (iface : Option String := none) : Entry :=
    let src := dedup iface (text path)
    match headerOf? src with
    | some h => { path, name := h.name, isI := h.isI, synthetic := false, text := src }
    | none =>
      let own := (importsOf src).map (·.1)
      let extra := if own.isEmpty then extra.filter (· != name) else []
      let hdr := if extra.isEmpty then hdr else hdr ++ " import " ++ ", ".intercalate extra
      { path, name, isI, synthetic := true, text := withHeader hdr (froms (own ++ extra)) src }
  let ifaceEntries := st.found.filterMap fun (x, fi, fu) => match fi, fu with
    | some p, _ => some (entry p x true s!"interface {x}" ((fu.map fun u => importNames (text u)).getD []))
    | none, some p => some (entry p x true s!"interface {x}")
    | none, none => none
  let modEntries := st.found.filterMap fun (x, fi, fu) => match fi, fu with
    | some fi, some p => some (entry p x false s!"module {x} implements {x}" [] (some fi))
    | _, _ => none
  let base := baseName root
  let rn0 := if plainName base then base else "Main"
  let rn := if st.found.any (·.1 == rn0) then rn0 ++ "Root" else rn0
  let rootE := entry root rn false s!"module {rn}"
  let unitName := if plainName base then base else "implicit"
  -- the unit file sits in the working directory, so that its paths are the paths the walk found
  -- (the unit loader joins without normalising `..`)
  let unitPath := "implicit." ++ (root.replace "/" ".") ++ ".unit"
  let rel (p : String) : String := p
  let unitText := s!"unit {unitName}\n" ++
    String.join (ifaceEntries.map fun e => s!"interface \"{rel e.path}\"\n") ++
    String.join ((modEntries ++ [rootE]).map fun e => s!"module \"{rel e.path}\"\n") ++
    s!"root {rootE.name}\n"
  { unitPath, unitText, rootName := rootE.name, entries := ifaceEntries ++ modEntries ++ [rootE],
    uOnly := st.found.filterMap (fun (x, fi, fu) => if fi.isNone && fu.isSome then some x else none),
    missing := st.missing, probed := st.probed }

/-- The file system the elaborator reads for `p`: the unit file and the rewritten texts in memory,
every other file from `fs`. -/
def fsOf (p : Plan) (fs : FS) : FS := fun f =>
  if f == p.unitPath then .ok p.unitText else
  match p.entries.find? (·.path == f) with
  | some e => .ok e.text
  | none => fs f

/-- The mode `SCC_IMPLICIT_UNIT`'s value selects: `from` gives `fromAll`, `dedup` gives `fromDedup`,
anything else `literal`. -/
def modeOf (v : String) : Mode :=
  if v == "from" then .fromAll else if v == "dedup" then .fromDedup else .literal

end Scc.UImplicit
