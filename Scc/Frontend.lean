import WeakCore.Syntax
import WeakCore.TermScopeW
import WeakCore.BindRules
import WeakCore.BindDecls
import Scc.Lower.Obj
import Scc.PrintModel

/-!
# scc frontend: parsing, type checking, and the accepted fragment

Reads a `.w` file (WeakCore's concrete syntax, `Syntax.parseProg`), runs
WeakCore's checker (`CoreTerm.checkProg`), and checks that the program lies in
the fragment scc compiles (`accepted`).  Errors carry a
`line:col` where one is known.

## Provisional surface forms

WeakCore's concrete syntax has its own spawn forms (`spawn f[ts] a : T` and
`spawnI f[ts]{is}(a) : T`), which scc reads as WeakCore does.  In addition, scc reads:

* `let t = spawn{f}(a)` (with optional type arguments `spawn[τ…]{f}(a)`) as
  `Op.tcall .spawn f [] a T ts`, where `T` is `f`'s declared argument type.  The parser
  reads the form as a call of a block named `spawn`; `rewriteSpawn` turns it
  into the spawn.  A program may not define a block named `spawn`.
* A call of the block `print` is the output extern when `print` has exactly the
  signature `printSig` (a published byte slice and a byte count) or
  `printOwnSig` (the same with an owned slice, which the call consumes, so a
  program may print without `publish`): it writes the first `n` bytes of the
  slice to standard output.  Its body is ignored.
* The block `printL` is the output extern's loop when it is textually
  `printLoopD` or its published twin `printLoopPubD` (`Scc/PrintModel.lean`,
  `declIs`): the `emit` loop of the extern's WeakCore model, which `print`'s
  model body (`printExtD`, `printExtPubD`) tail-calls.
  Like the extern's body it is not checked or compiled (`externOf` lists it
  with the extern, so the lowering skips it), and no compiled block may call,
  tail-call or spawn it (`modelDiags`).  Any other block named `printL` is an
  ordinary block.

## The accepted fragment

Terms: `let`, `let (x, y) =`, `unpack` (index and type existentials), `if`,
`iflt` (the unsigned comparison form; outside the certified fragments, like `mod` and `&`),
`ret`, `tail`.  Operations: atoms and pairs, `Int` `+`/`-`, index `mod` and `&`,
`new`, `publish`, `newBuf`, `bufInit`, `b[i]`, `fld`, plain/acquire `load` (also `load b[i]`),
plain/release `store` (without a token), `fence`, `pack` (both kinds), calls,
`xchg` (also `xchg b[i]`), `cas` on a `pub` one-word cell (always acquire-release; not
certified), `nameI`, `zero`, the fixed-width family (`cvt`, `toInt`,
`asLanes`, `fop`, `fcmp`, `fop1`, `lane`, `setLane`, `bits` other than
`msb16`, `bit1`), `spawn`, `spawnI` (WeakCore's native form `spawnI f{is}(a) : T`,
lowered as `spawn`; its argument's layout must be the callee's), the machine
externs `park` and `unpark` (the runtime's `park`/`unpark`), and the device-indexed register
externs `mmioReadD`, `mmioWriteD` and `regAtD` (`Scc.Lower.Device`; a program that uses them is
not certified).  Types: `Unit`, `Void`, `Int`, `Int[i]`,
`ThreadId`, fixed-width and lanes words, products, `Ptr`/`Loc` with mode `own`
or `pub`, arrays of one-word elements, refinements, index existentials and
type existentials of those, and the device-indexed handles `Dev[d]`, `Reg[d, w, acc]`,
`Blk[d, n, w, acc …]` outside memory cells and packages (`devBad`).  Declarations: plain blocks
and `restricted` blocks (a restricted block is lowered without a stack check, within its stack
budget, `Scc.Lower.Restricted`, and is not certified); a `device` declaration is accepted with a
warning and not compiled (see "Device declarations").  Everything else is rejected with the
construct named.

## Static checks beyond the fragment

* **Stack pointers never escape.**  The source has no stack addresses at all:
  every `Ptr`/`Loc` value is a heap label and offset (`TermRun.alloc`,
  `TermRun.allocBuf` and `TermRun.freshLabel`, TermRun.lean:266 and 288–302),
  and spawn arguments must be copyable (`Trusted.check`'s `spawn`) and `spawnI`
  arguments own-free (`Trusted.check`'s `spawnI`, `Ty.noOwnIn`), so no owned
  reference crosses threads.  The lowering keeps it that way:
  every pointer comes from `new`/`newBuf` (the heap arena), from `fld`/`b[i]`
  on such a pointer (a base and an offset word), or from the runtime (the
  thread's TCB, in the pinned region); values live in registers and frame
  slots and no operation takes the address of either.  The check is therefore a documented no-op
  (`stackNoEscape`); it becomes a real check when a construct that can take
  the address of a frame slot enters the fragment.
* **Mixed units do not race** (`regionHomog`, provisional).  Under the
  object layout (`Scc/LAYOUT.md`) a locative's base and offset words live in
  different regions, so a locative may not sit inline in a shared (`pub`)
  cell, where a racing reader could pair the halves of two writes.  Checked on every signature and binding type; to be dropped
  when WeakCore's checker has the rule.
* **Literals fit in 64 bits.**  WeakCore's `Int` literals are any `Nat`; a
  literal of `2^64` or more cannot be represented and is rejected, in a term
  (`bigLit`) and in a type (`tyBig`: an index literal or scaling constant of
  a singleton `Int[i]`, an array length or a refinement, in a signature or
  in the type an operation names).  WeakCore has no negative literals (a
  negation is the operation `fop1 neg`), so there is no lower bound to check.
* **Buffers fit the 32-bit offsets.**  A locative's offset word packs two
  32-bit byte offsets (`Scc/LAYOUT.md` §4), so each region of an object must
  stay below 4 GiB.  A `newBuf` of a literal length whose region would take
  `2^32` bytes or more is rejected (`bufTooBig`); a dynamic length is bounded
  at run time by the allocator (`2^lenBits` elements, and the arena, whose
  size the lowering requires below `2^32`).
* **`Int` addition.**  Plain `Int` is unbounded in WeakCore; scc lowers
  **every** `+` to an addition whose overflow beyond `2^64 - 1` takes the
  abort outcome.  No check is elided: eliding one would need a WeakCore lemma
  (index-typed variables hold their index values in reachable states) that a
  certificate could cite, and none exists yet.  `addSites` still classifies
  each site: *boundable* when both operands are literals or singletons
  `Int[e]` and the sum of their index terms is, by `Lin.leB` under the
  checker's own context, at most the length of an array of non-empty elements
  that some variable in scope refers to (an allocated array has fewer than
  `2^61` elements), so the check could be elided once that lemma exists;
  *unbounded* otherwise.  `--report` lists every site with its class.
-/

open CoreLang CoreTerm

namespace Scc.Frontend

/-- A diagnostic: a message with a `line:col` position (`0` = unknown). -/
structure Diag where
  line : Nat := 0
  col : Nat := 0
  msg : String
  deriving Repr, Inhabited

def Diag.render (file : String) (d : Diag) : String :=
  if d.line == 0 then s!"{file}: error: {d.msg}"
  else s!"{file}:{d.line}:{d.col}: error: {d.msg}"

/-- A diagnostic as a warning (`Checked.warnings`). -/
def Diag.renderWarning (file : String) (d : Diag) : String :=
  if d.line == 0 then s!"{file}: warning: {d.msg}"
  else s!"{file}:{d.line}:{d.col}: warning: {d.msg}"

/-! ## Locating constructs in the source text

The AST carries no positions; diagnostics about a block are placed by finding
the block's `def` line and, inside it, the line that binds the variable
concerned. -/

/-- `s` without leading whitespace. -/
def ltrim (s : String) : String := String.ofList (s.toList.dropWhile Char.isWhitespace)

/-- `s` without its first `n` characters. -/
def sdrop (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-- Lines of the source, numbered from 1. -/
def srcLines (src : String) : Array String := (src.splitOn "\n").toArray

/-- The column (from 1) of the first occurrence of `pat` in `s`. -/
def findCol (s pat : String) : Option Nat :=
  let n := s.length
  let m := pat.length
  let rec go (i : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if i + m > n then none
      else if (sdrop s i).startsWith pat then some (i + 1) else go (i + 1) fuel
  go 0 (n + 1)

/-- The line (from 1) of `def f`, if found. -/
def defLine (ls : Array String) (f : String) : Option Nat := Id.run do
  for h : i in [0:ls.size] do
    let t := ltrim ls[i]
    if t.startsWith "def " then
      let rest := ltrim (sdrop t 4)
      if rest.startsWith f then
        let after := sdrop rest f.length
        if after.isEmpty || after.startsWith "(" || after.startsWith "{" || after.startsWith "[" ||
            after.startsWith " " then
          return some (i + 1)
  return none

/-- Position of the first line at or after block `f`'s `def` containing one
of `pats` (before the next `def`); else the `def` line; else unknown. -/
def locate (src : String) (f : String) (pats : List String) : Nat × Nat := Id.run do
  let ls := srcLines src
  match defLine ls f with
  | none => return (0, 0)
  | some d =>
    let mut j := d
    while j < ls.size do
      let l := ls[j]!
      if (ltrim l).startsWith "def " then break
      for p in pats do
        if let some c := findCol l p then return (j + 1, c)
      j := j + 1
    return (d, 1)

def diagAt (src f : String) (pats : List String) (msg : String) : Diag :=
  let (l, c) := locate src f pats
  { line := l, col := c, msg := msg }

/-- Patterns that find the binding of `x`. -/
def bindPats (x : String) : List String :=
  [s!"let {x} ", s!"let {x}=", s!"let ({x},", s!"let ({x} ,", s!", {x})", s!",{x})", s!", {x}>"]

/-! ## Parsing, with the provisional `spawn` form -/

/-- Rewrite `spawn[ts]{f}(a)` calls into `Op.tcall .spawn`. -/
partial def rewriteSpawnE (p : Prog) (src fn : String) : Expr → Except Diag Expr
  | .let_ x (.call "spawn" is a ts) e => do
      let f ← match is with
        | [f] => pure f
        | _ => throw (diagAt src fn (bindPats x) "spawn: write `spawn{f}(a)`, naming exactly one block")
      let d ← match p.find? (·.name == f) with
        | some d => pure d
        | none => throw (diagAt src fn (bindPats x) s!"spawn: unknown block '{f}'")
      if !d.tparams.isEmpty || !d.idx.isEmpty then
        throw (diagAt src fn (bindPats x) s!"spawn: block '{f}' has type or index parameters")
      pure (.let_ x (.tcall .spawn f [] a d.argTy ts) (← rewriteSpawnE p src fn e))
  | .let_ x op e => return .let_ x op (← rewriteSpawnE p src fn e)
  | .split a x y e => return .split a x y (← rewriteSpawnE p src fn e)
  | .unpack a i x e => return .unpack a i x (← rewriteSpawnE p src fn e)
  | .unpackT a al x e => return .unpackT a al x (← rewriteSpawnE p src fn e)
  | .region a r q t e => return .region a r q t (← rewriteSpawnE p src fn e)
  | .openPub a r q c e => return .openPub a r q c (← rewriteSpawnE p src fn e)
  | .case a x e₁ y e₂ => return .case a x (← rewriteSpawnE p src fn e₁) y (← rewriteSpawnE p src fn e₂)
  | .ifnull a e₁ x e₂ => return .ifnull a (← rewriteSpawnE p src fn e₁) x (← rewriteSpawnE p src fn e₂)
  | .parity a k e₁ e₂ => return .parity a k (← rewriteSpawnE p src fn e₁) (← rewriteSpawnE p src fn e₂)
  | .ifeq a b e₁ e₂ => return .ifeq a b (← rewriteSpawnE p src fn e₁) (← rewriteSpawnE p src fn e₂)
  | .iflt a b x e₁ e₂ => return .iflt a b x (← rewriteSpawnE p src fn e₁) (← rewriteSpawnE p src fn e₂)
  | .cas acq rel w e v t ok fl =>
      return .cas acq rel w e v t (← rewriteSpawnE p src fn ok) (← rewriteSpawnE p src fn fl)
  | .casp acq rel w e0 e1 v0 v1 t ok fl =>
      return .casp acq rel w e0 e1 v0 v1 t (← rewriteSpawnE p src fn ok) (← rewriteSpawnE p src fn fl)
  | e => pure e

/-- The provisional spawn form's keyword escaped: every `spawn{` that does not end a
longer name (the character before it is neither an identifier character,
`Syntax.isIdChar`, nor the `»` of an escaped name) becomes `«spawn»{`; any other
`spawn{`, as in a call `respawn{k}(a)` of a block `respawn`, is left as it is. -/
def escapeSpawn (src : String) : String :=
  match src.splitOn "spawn{" with
  | [] => src
  | p :: ps =>
    -- `prev`: the character before the next `spawn{` (`none` at the start of the text)
    let step (st : String × Option Char) (q : String) : String × Option Char :=
      let free := match st.2 with
        | some c => !(Syntax.isIdChar c || c == '»')
        | none => true
      (st.1 ++ (if free then "«spawn»{" else "spawn{") ++ q, some ((q.toList.getLast?).getD '{'))
    (ps.foldl step (p, p.toList.getLast?)).1

#guard escapeSpawn "let t = spawn{f}(a)" == "let t = «spawn»{f}(a)"
#guard escapeSpawn "spawn{f}(a)" == "«spawn»{f}(a)"
#guard escapeSpawn "tail _4Ring_spawn{d}(a)" == "tail _4Ring_spawn{d}(a)"
#guard escapeSpawn "respawn{k}(spawn{f}(a))" == "respawn{k}(«spawn»{f}(a))"
#guard escapeSpawn "(spawn{f}(a),spawn{g}(b))" == "(«spawn»{f}(a),«spawn»{g}(b))"
#guard escapeSpawn "x'spawn{k} «a»spawn{k} μspawn{k} spawn" == "x'spawn{k} «a»spawn{k} μspawn{k} spawn"
#guard escapeSpawn "" == "" && escapeSpawn "no spawn here" == "no spawn here"

/-- Parse a `.w` source text. -/
def parse (src : String) : Except Diag Prog := do
  -- `spawn` is now a WeakCore keyword (native form `spawn f[ts] a : T`); the
  -- provisional `spawn{f}(a)` is read as a call of the escaped name `«spawn»`
  -- (`escapeSpawn`).
  let p ← match Syntax.parseProg (escapeSpawn src) with
    | .ok p => pure p
    | .error e => throw { line := e.line, col := e.col, msg := e.msg }
  if p.any (·.name == "spawn") then
    throw (diagAt src "spawn" [] "a block may not be named 'spawn' (the provisional spawn form)")
  p.mapM fun d => do pure { d with body := ← rewriteSpawnE p src d.name d.body }

/-- Run WeakCore's checker. -/
def typecheck (src : String) (p : Prog) : Except Diag Unit :=
  p.forM fun d =>
    match checkDecl p d with
    | .ok _ => pure ()
    | .error e => throw (diagAt src d.name [] s!"type error in '{d.name}': {e}")

/-! ## Externs -/

/-- The signature of the provisional output extern `print`. -/
def printSigText : String := "({Loc pub Array[m] LanesU8 | ini >= m} * Int[m]) * Int"

/-- `printSigText` as a term, so that the kernel reduces `externOf` (the
parser is `partial`); the `#guard` below pins it to the text's parse. -/
def printSig : Option Ty :=
  some (.prod (.prod (.refine (.loc .pub (.array (.var 0) (.lanes false .w8))) (.ini (.var 0)))
    (.intS (.var 0))) .int)

#guard printSig == (Syntax.parseTy printSigText {} ["m"]).toOption

/-- The signature of the output extern on an owned slice. -/
def printOwnSigText : String := "({Loc own Array[m] LanesU8 | ini >= m} * Int[m]) * Int"

/-- `printOwnSigText` as a term (as `printSig`), pinned to the text's parse by
the `#guard` below. -/
def printOwnSig : Option Ty :=
  some (.prod (.prod (.refine (.loc .own (.array (.var 0) (.lanes false .w8))) (.ini (.var 0)))
    (.intS (.var 0))) .int)

#guard printOwnSig == (Syntax.parseTy printOwnSigText {} ["m"]).toOption

/-- Which extern a block is, if any. -/
inductive Extern
  | print
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `some e` if block `d` is the extern `e` (name and signature match), or,
for `.print`, the extern's loop (textually `printLoopD` or `printLoopPubD`;
see the module docstring). -/
def externOf (d : Decl) : Option Extern :=
  if d.name == "print" && d.idx.length == 1 && d.tparams.isEmpty &&
      (some d.argTy == printSig || some d.argTy == printOwnSig) &&
      d.retTy == .unit then some .print
  else if d.name == "printL" && (declIs d printLoopD || declIs d printLoopPubD) then some .print
  else none

/-- Is block `d` the output extern's loop (`printLoopD` or `printLoopPubD`, textually)? -/
def isPrintLoop (d : Decl) : Bool := d.name == "printL" && (declIs d printLoopD || declIs d printLoopPubD)

/-- The externs among the program's blocks. -/
def externs (p : Prog) : List (String × Extern) :=
  p.filterMap fun d => (externOf d).map (d.name, ·)

/-! ## The accepted fragment -/

/-! ### Handler binding's types (WeakCore's binding start, `TermStartL`)

The binding start hands `main`, per line, the package `∃l. (∃r. Sl{r, l}) * Line[l]`
(`TermStartL.linePkgTy F S`); `rebind` takes the slot, the line token and a handler package
`∃(E : {share, noOwn}). Code(Ptr pub E, Unit; restricted F S) * Ptr pub E` (`TermStartL.slHTy F S`).
The slot `Sl{r, l}` holds a protocol word and a region pointer, which the fragment refuses, but no
program can touch them: WeakCore's slot rule lets a program only pass a slot on (`checkDecl`), and
no operation of the fragment makes a protocol word or a region. So a slot is one opaque word (a
pointer to the runtime's slot record), recognised by its shape at any index variables. -/

/-- Mirror of `TermStartL.slProto` (WeakCore/TermStartL.lean): the slot word's protocol. -/
def bindProto : CoreLang.Proto := { clauses := [⟨0, 0, true⟩, ⟨0, 1, false⟩], trans := [(0, 1, 0), (1, 0, 0)] }

/-- Mirror of `TermStartL.slHTy` (WeakCore/TermStartL.lean): the handler package at budgets `F S`. -/
def bindHTy (F S : Nat) : Ty :=
  .tex { share := true, noOwn := true } (.prod (.code (.ptr .pub (.tvar 0)) .unit (.restricted F S false)) (.ptr .pub (.tvar 0)))

/-- A handler package `∃(E : {share, noOwn}). Code(Ptr pub E, Unit; restricted F S) * Ptr pub E`,
for some budgets `F S` (`bindHTy F S`). -/
def handlerPkg : Ty → Bool
  | t@(.tex _ (.prod (.code _ _ (.restricted F S false)) _)) => t == bindHTy F S
  | _ => false

/-- A line's slot `Sl{r, l}` (`TermStartL.slTy`) at any index variables `r`, `l`: a `pub` pointer
to the slot word of protocol `bindProto` at `r`, the handler package's cell in region `r`, the
line thread's id cell and `Line[l]`. -/
def slotTy : Ty → Bool
  | .ptr .pub (.prod (.word (.var i) P) (.prod (.ptr (.rgn (.var i')) H)
      (.prod (.ptr .pub .tid) (.opq (.line (.var _)))))) =>
      i == i' && P == bindProto && handlerPkg H
  | _ => false

/-- A line package `∃l. (∃r. Sl{r, l}) * Line[l]` (`TermStartL.linePkgTy`): two words, the slot
and the line token. -/
def linePkg : Ty → Bool
  | .iex (.prod (.iex s) (.opq (.line (.var 0)))) => slotTy s
  | _ => false

/-- An exclusive window with its length, `∃a. Win[d, a, …] * Int[a]`, any window of any device,
alignment, access and width (a function package's configuration window, `TermStartP.cfgTy`, is
one): two words in values, the window's base and its length,
as `Scc.Lower.Obj.winPair` lays it out (a window is refused in a memory cell, `hasCellDev`). -/
def winPkg : Ty → Bool
  | .iex (.prod (.opq (.winD _ (.var 0) _ _ _)) (.intS (.var 0))) => true
  | _ => false

/-- Mirror of `TermStartL.slTy` (WeakCore/TermStartL.lean): `Sl{r, l}` with `r = .var 0`, `l = .var 1`. -/
def bindSlTy (F S : Nat) : Ty :=
  .ptr .pub (.prod (.word (.var 0) bindProto)
    (.prod (.ptr (.rgn (.var 0)) (bindHTy F S)) (.prod (.ptr .pub .tid) (.opq (.line (.var 1))))))

/-- Mirror of `TermStartL.linePkgTy` (WeakCore/TermStartL.lean): what `main` receives per line. -/
def bindLinePkgTy (F S : Nat) : Ty := .iex (.prod (.iex (bindSlTy F S)) (.opq (.line (.var 0))))

/-- The budgets `F S` of a line package `bindLinePkgTy F S`. -/
def bindLinePkgFS : Ty → Option (Nat × Nat)
  | t@(.iex (.prod (.iex (.ptr .pub (.prod _ (.prod (.ptr _ (.tex _ (.prod (.code _ _ (.restricted F S false)) _))) _)))) _)) =>
      if t == bindLinePkgTy F S then some (F, S) else none
  | _ => none

/-- **The lines of a binding start's `main`**: `Z` in `main(m : CA * (ThreadId * Z))` is one line
package, or a pair of one and the packages of the further lines (right-nested, as the binding
start's wrapper builds it, `TermStartL.zLets`), all at the same budgets `F S`: `some (L, F, S)`. -/
def bindLinesOf : Ty → Option (Nat × Nat × Nat)
  | .prod a b => do
      let (F, S) ← bindLinePkgFS a
      let (L, F', S') ← bindLinesOf b
      if F == F' && S == S' then some (L + 1, F, S) else none
  | t => (bindLinePkgFS t).map fun (F, S) => (1, F, S)

/-- Runtime words of a value of type `t` (as `TermRun.accs`, restricted to
the fragment's types: every access is one word).  `none` off the fragment. -/
def words : Ty → Option Nat
  | .unit | .void => some 0
  | .int | .intS _ | .fix _ _ | .lanes _ _ => some 1
  | .ptr _ _ | .ptrOpt _ _ | .loc _ _ => some 1
  -- a device handle (`devBad`): one word
  | .opq _ => some 1
  -- a code value (of a restricted block, `tyBad`): its address, one word
  | .code _ _ _ => some 1
  | .prod a b => do pure ((← words a) + (← words b))
  -- a niche sum: one word; a wide sum: two (one 16-byte unit, `TermRun.accs`); a boxed sum is
  -- not lowered (`tyBad`)
  | t@(.sum _ _) => if t.tier == .boxed then none else t.rawWords
  | .refine t _ | .iall t | .mu t => words t
  | .iex t =>
      -- a line package: the slot and the line token, two words in values (`tyBad` refuses it in a cell);
      -- a window with its length: the base and the length, two words in values (`winPkg`)
      if linePkg (.iex t) || winPkg (.iex t) then some 2
      else if t.countI 0 ≥ 2 then
        match (Ty.iex t).rawWords with
        | some 0 => some 0 | some 1 => some 1 | some 2 => none  -- a 16-byte granule
        | _ => words t
      else words t
  | .tex κ t =>
      -- a handler package: the code value and the environment, two words in values (`tyBad`
      -- refuses it in a cell)
      if handlerPkg (.tex κ t) then some 2
      else if t.countT 0 ≥ 2 then
        match (Ty.tex κ t).rawWords with
        | some 0 => some 0 | some 1 => some 1 | some 2 => none
        | _ => words t
      else words t
  | _ => none

/-- `none` if mode `μ` is in the fragment, else what it is. -/
def modeBad : Mode → Option String
  | .own => none
  | .pub => none
  -- WeakCore's device memory (`Ptr dev τ`, cells created by `devNew`): the lowering places the
  -- cells and refuses it except on `--host raw`, x86-64 (`Scc.Lower.DevMem`); not certified: no
  -- certified fragment admits `devNew` (`Scc.Lower.Accepted2`).
  | .dev => none
  | _ => some "a region mode"

/-- Does `t` hold a device handle (`Opq`) anywhere? -/
def hasDev : Ty → Bool
  | .opq _ => true
  | .prod a b | .sum a b | .code a b _ => hasDev a || hasDev b
  | .ptr _ t | .ptrOpt _ t | .loc _ t | .array _ t | .refine t _ | .iex t | .tex _ t | .mu t
  | .iall t => hasDev t
  | _ => false

/-- Does `t` hold a device handle (`Opq`) other than a device `Dev[d]` or a shared register
`SReg[d, w, acc]`? Those two are copyable one-word handles (`Opq.copyable`) that grant nothing
by being stored: a cell may hold them (a handler's environment holds its shared registers,
handler binding), every other handle stays out of memory. -/
def hasCellDev : Ty → Bool
  | .opq (.dev _) | .opq (.sreg ..) => false
  | .opq _ => true
  | .prod a b | .sum a b | .code a b _ => hasCellDev a || hasCellDev b
  | .ptr _ t | .ptrOpt _ t | .loc _ t | .array _ t | .refine t _ | .iex t | .tex _ t | .mu t
  | .iall t => hasCellDev t
  | _ => false

/-- A line's slot (`slotTy`) in a cell type `t`, through products, sums, arrays, refinements and
binders (a reference inside has its own check). A slot stays in values: WeakCore's slot rule lets a
program only pass it on (`checkDecl`), and no layout of a slot in memory is tested. -/
def cellSlot : Ty → Bool
  | t@(.ptr ..) => slotTy t
  | .prod a b | .sum a b => cellSlot a || cellSlot b
  | .array _ t | .refine t _ | .iall t | .iex t | .tex _ t | .mu t => cellSlot t
  | _ => false

/-- `hasCellDev` for the cells of a reference of mode `own` (`own = true`) or another mode: an
`own` cell, or an own buffer's slot, may also hold a lent buffer's token `Lent[d, c, k]` (one
scalar word, affine: WeakCore reads it out only by `xchg`/`xchgAt`, and a `publish` of the cell
gives a `pub` reference, refused here). A reference inside the cell is judged by its own mode; a
type package inside the cell holds no token, as in a value (`devBad`). -/
def hasCellDevM (own : Bool) : Ty → Bool
  | .opq (.lent ..) => !own
  | .opq o => hasCellDev (.opq o)
  | .prod a b | .sum a b | .code a b _ => hasCellDevM own a || hasCellDevM own b
  | .ptr μ t | .ptrOpt μ t | .loc μ t => hasCellDevM (μ == .own) t
  | .tex _ t => hasCellDev t
  | .array _ t | .refine t _ | .iex t | .mu t | .iall t => hasCellDevM own t
  | _ => false

/-- **A device handle** (`Opq`) as a value's type: `none` if admitted, else the offending construct
(see `devBad`). One arm per constructor and NO catch-all: a new `Opq` constructor fails to build
here until it is decided. -/
def devBadO : Opq → Option String
  | .dev _ | .regD .. | .blkD .. => none
  | .reg .. | .blk .. =>
      some "an unindexed device register type (`Reg[w, acc]`, `Blk[n, w, acc]`; write the device-indexed `Reg[d, w, acc]`, `Blk[d, n, w, acc]`)"
  | .bus | .busD _ => some "a bus handle"
  | .irq => some "an interrupt line"
  -- An exclusive device window (WeakCore's `Win[d, a, align, rw|ro, mw]`, a window start's pieces):
  -- affine, one scalar word, the window's base; its length travels beside it as an `Int[a]` word.
  -- In values only: `hasCellDev` refuses it in a memory cell. The shared window stays refused.
  -- Admitted in every program, which is sound because no operation makes a window from nothing:
  -- the window operations only split, carve or read one they are given, so every window comes
  -- from a window start's argument (`bindChecksP`'s `pkg`); every other start refuses windows in
  -- its argument (`boardChecks`' `noWinArg`), and a program with no start has none.
  | .winD .. => none
  | .swin .. => some "a shared device window (`SWin[…]`)"
  -- A shared register (WeakCore's `regShare`): copyable, one scalar word, the register's address;
  -- read and written by `mmioReadS`/`mmioWriteS` (`Scc.Lower.Device`).
  | .sreg .. => none
  -- A line token (handler binding): affine, one scalar word. Only the binding start makes one
  -- (`TermStartL`); every other start refuses it in its argument types (`boardChecks`).
  | .line _ => none
  -- A lent buffer's token (WeakCore's `lend`, `takeBack`): affine, one scalar word (the address of the
  -- buffer's cells, `Scc.Lower.DevMem`), in values only (`devBad` refuses it in a memory cell).
  | .lent .. => none

/-- **Device handles** (`Opq`): `none` if every handle in `t` is admitted, else the offending
construct. Admitted: the device-indexed handles `Dev[d]`, `Reg[d, w, acc]` and `Blk[d, …]`, and a
lent buffer's token `Lent[d, c, k]`, each one scalar word (`Scc.Obj.regE`), in values (frames,
arguments, results). Refused: the unindexed
`Reg[w, acc]`, `Blk[n, w, acc …]`, `Bus`, `Irq` and the indexed `Bus[d]`; the shared window
`SWin[…]` (no shared window operation is admitted yet); a handle in a memory
cell (behind `Ptr`, `Ptr?`, `Loc`, or as an array element: device words stay out of memory), but
for the copyable `Dev[d]` and `SReg[…]` (`hasCellDev`), and a lent buffer's token in an `own` cell
outside a type package (`hasCellDevM`); a line's slot in a memory cell (`cellSlot`); such a
handle in a type package (`∃ α. …`). An index package (`∃ d. …`, a device start's package) is
checked as its body: WeakCore lays it out as its body's words (`TermRun.accs`), except a coupled
package of exactly two words, one 16-byte granule, for which `words` gives no layout (so the
lowering refuses it, as every coupled two-word package). Applied to signatures and named types
(`tyBad`) and to every binding's type (`devE`). -/
def devBad : Ty → Option String
  | .opq o => devBadO o
  | .prod a b | .sum a b | .code a b _ => devBad a <|> devBad b
  | t'@(.ptr μ t) | t'@(.ptrOpt μ t) | t'@(.loc μ t) =>
      if slotTy t' then none
      else if cellSlot t then some "a line's slot in a memory cell"
      else if hasCellDevM (μ == .own) t then some "a device handle in a memory cell" else none
  -- An array is a reference's pointee (an array is never a value), and that reference's arm has
  -- judged its slots at the reference's mode; here a slot may hold what an own buffer's may.
  | .array _ t =>
      if cellSlot t then some "a line's slot in a memory cell"
      else if hasCellDevM true t then some "a device handle in a memory cell" else none
  | .iex t => devBad t
  | .tex _ t => if hasCellDev t then some "a device handle in an existential package" else none
  | .refine t _ | .iall t | .mu t => devBad t
  | _ => none

/-- A value of handler binding, lending or a window in a sum's arm (through products, nested sums,
refinements and binders; a reference's pointee is not the sum's): a code value, a handler or line
package, a line's slot, a line token, a lent buffer's token or a device window. No sum layout of
these is tested yet, so they stay out of sums. -/
def sumArmBad : Ty → Option String
  | .code .. => some "a code value in a sum"
  | t@(.iex u) => if linePkg t then some "a line package in a sum" else sumArmBad u
  | t@(.tex _ u) => if handlerPkg t then some "a handler package in a sum" else sumArmBad u
  | t@(.ptr ..) => if slotTy t then some "a line's slot in a sum" else none
  | .opq (.line _) => some "a line token in a sum"
  | .opq (.winD ..) => some "a device window in a sum"
  | .opq (.lent ..) => some "a lent buffer's token in a sum"
  | .prod a b | .sum a b => sumArmBad a <|> sumArmBad b
  | .refine t _ | .iall t | .mu t => sumArmBad t
  | _ => none

/-- A sum node the lowering has no layout for (`Scc.Lower.Sum`): a boxed sum (an arm of more
than one word), or a niche sum of more than `Obj.nicheArmsMax` flattened arms (a payload-free
arm's word is its index, which must stay below the header test's floor, `Scc/LAYOUT.md` §8); or
a sum with a value of handler binding or lending in an arm (`sumArmBad`). -/
def sumNodeBad (t : Ty) : Option String :=
  (match t with | .sum a b => sumArmBad a <|> sumArmBad b | _ => none) <|>
  if t.tier == .boxed then some "a boxed sum (an arm of more than one word)"
  else if t.tier == .niche && Obj.nicheArmsMax < Obj.sumArms t then
    some s!"a niche sum of {Obj.sumArms t} arms (at most {Obj.nicheArmsMax})"
  else none

/-- `sumNodeBad` anywhere in `t`, behind references and in arrays too: applied to every
binding's type (`sumE`), since a binding's type need not appear in a signature or in the type
an operation names (`inl[Unit] a` with a two-word `a` binds a boxed sum). -/
def sumBad : Ty → Option String
  | t@(.sum a b) => sumBad a <|> sumBad b <|> sumNodeBad t
  | .prod a b => sumBad a <|> sumBad b
  | .ptr _ t | .ptrOpt _ t | .loc _ t | .array _ t | .refine t _ | .iall t | .iex t | .mu t
  | .tex _ t => sumBad t
  | _ => none

/-- A two-word package of handler binding (a line package or a handler package) in a cell type `t`,
through products, sums, arrays, refinements and binders (a reference inside has its own check):
it would be a 16-byte granule in memory, which no access reads or writes as one. -/
def cellPkg : Ty → Bool
  | t@(.iex u) | t@(.tex _ u) => linePkg t || handlerPkg t || cellPkg u
  | .prod a b | .sum a b => cellPkg a || cellPkg b
  | .array _ t | .refine t _ | .iall t | .mu t => cellPkg t
  | _ => false

/-- `none` if type `t` is in the fragment, else the offending construct. -/
def tyBad : Ty → Option String
  | .unit | .void | .int | .intS _ | .fix _ _ | .lanes _ _ => none
  | .prod a b => tyBad a <|> tyBad b
  -- `Ptr? μ τ` (own and pub modes) is one trace word, 0 for `null` (`Obj.slots`; WeakCore's
  -- `TermRun.zeroWords` gives `null` as the all-zero word). A line's slot is one opaque word
  -- (`slotTy`).
  | t@(.ptr μ u) | t@(.ptrOpt μ u) | t@(.loc μ u) =>
      if slotTy t then none
      else devBad t <|> modeBad μ <|>
        (if cellPkg u then some "a two-word package of handler binding in a memory cell" else none) <|>
        tyBad u
  | t@(.array _ u) =>
      match devBad t <|> tyBad u with
      | some s => some s
      | none => if words u == some 1 then none else some "an array of multi-word or empty elements"
  | t@(.refine u _) => devBad t <|> tyBad u
  | t@(.iex u) => devBad t <|> tyBad u
  | t@(.tex _ u) => devBad t <|> tyBad u
  | .tvar _ => none
  -- Niche and wide sums (`Scc.Lower.Sum`, uncertified: no certified fragment has a sum form).
  | t@(.sum a b) => tyBad a <|> tyBad b <|> sumNodeBad t
  -- A code value of a restricted block (`fnptr`, admitted for those only: `fnptrBad`): one word, its
  -- address (`Scc.Lower.Term`); handler binding passes it to `rebind`. No `callc` is admitted.
  | .code a b (.restricted ..) => tyBad a <|> tyBad b
  | .code _ _ _ => some "a code pointer type"
  | t@(.opq _) => devBad t
  | .share _ => some "a read share"
  | .cap _ _ => some "a capability"
  | .word _ _ | .word2 _ _ | .epair _ _ => some "a protocol word"
  | .tok _ _ | .tok2 _ _ _ _ | .tokE _ _ _ => some "a region token"
  | .mu _ => some "a recursive type"
  | .iall _ => some "an index universal"
  | .tid => none

/-- Is the first flattened arm of a sum (`TermRun.armsOf`'s head) payload-free? -/
def firstFree : Ty → Bool
  | .sum a b => if (armAny (fun _ => true) a) then firstFree a else firstFree b
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => firstFree t
  | t => t.payloadFree
where
  /-- Does some flattened arm satisfy `q`? -/
  armAny (q : Ty → Bool) : Ty → Bool
    | .sum a b => armAny q a || armAny q b
    | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => armAny q t
    | .void => false
    | t => q t

/-- Is some flattened arm of a sum payload-free (so it is `Zeroable` as a niche sum)? -/
def anyFree (t : Ty) : Bool := firstFree.armAny Ty.payloadFree t

mutual

/-- A zero value (`zero`, `newBuf`) whose words are not all 0: the lowering writes all-zero words
(and the arena is zero-filled), while WeakCore's zero (`TermRun.zeroWords`) of a sum is its zero
arm with that arm's zero payload, over the flattened arms (`TermRun.armsOf`):
* a niche sum: its first payload-free arm `j` (`TermRun.zeroIdx`), whose word is `j`: refused
  unless `j = 0` (`firstFree`; with no payload-free arm WeakCore's checker refuses the zero);
* a wide sum: arm 0 (tag 0) with arm 0's zero payload, which may hold a sum (`zeroArmBad`);
* a boxed sum: not `Zeroable` (and refused by `sumNodeBad`).
An inner sum is not judged on its own: its arms are the outer sum's.  Products, inline arrays
and wrappers hold their components' zero values.  `Scc/Test/SumZeroTest.lean` checks this against
`TermRun.zeroWords`. -/
def zeroBad : Ty → Option String
  | .sum a b =>
      match (Ty.sum a b).tier with
      | .niche =>
          if !firstFree (.sum a b) && anyFree (.sum a b) then
            some "a zero value of a niche sum whose zero word is not 0 (its first payload-free arm is not its first arm)"
          else none
      | .wide => if firstFree.armAny (fun _ => true) a then zeroArmBad a else zeroArmBad b
      | .boxed => none
  | .prod a b => zeroBad a <|> zeroBad b
  -- an inline array's elements are zero values too (`ptr`, `ptrOpt` and `loc` hold no inline
  -- value: a `Loc`'s zero is null)
  | .array _ t => zeroBad t
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => zeroBad t
  | _ => none

/-- `zeroBad` of the first flattened arm of a nest of `+` (a wide sum's zero arm). -/
def zeroArmBad : Ty → Option String
  | .sum a b => if firstFree.armAny (fun _ => true) a then zeroArmBad a else zeroArmBad b
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => zeroArmBad t
  | .prod a b => zeroBad a <|> zeroBad b
  | .array _ t => zeroBad t
  | _ => none

end

/-- `none` if operation `op` is in the fragment, else the offending construct. -/
def opBad : Op → Option String
  | .atom _ | .pair _ _ | .add _ _ | .sub _ _ | .new _ _ | .publish _ | .idx _ _ | .fld _ _
  | .fence _ | .xchg _ _ | .nameI _ | .xchgAt _ _ _ | .loadAt _ _ | .bit1 _ _
  | .cvt _ _ _ | .toInt _ | .asLanes _ _ _ | .fop _ _ _ | .fcmp _ _ _ | .fop1 _ _
  | .lane _ _ | .setLane _ _ _ | .bufInit _ _ _ => none
  | .load _ _ => none
  -- WeakCore's checker (`checkOp`'s `.rem` and `.band`) accepts `a mod n` only with `n : Int[v + 1]`
  -- and `a & m` only with `m : Int[v]`, `v` an undetermined index variable.  In a typed thread the
  -- modulus is then `v + 1`, never 0 (`TermSound.pure_progress`, case `rem`).
  | .rem _ _ | .band _ _ => none
  | .store _ _ _ none => none
  | .store _ _ _ (some _) => some "a store with a token (`store … with t`)"
  | .newBuf _ τ => tyBad τ <|> zeroBad τ
  | .zero τ => tyBad τ <|> zeroBad τ
  | .pack _ _ τ => tyBad τ
  | .packT _ σ τ => tyBad σ <|> tyBad τ
  | .call _ _ _ ts => ts.findSome? tyBad
  | .tcall .spawn _ _ _ T ts => tyBad T <|> (ts.findSome? tyBad)
  -- WeakCore's child of a `spawnI` (`TermSpawnStep.spawnKidI`) runs `tail f d.idx a ts`, the callee
  -- at its own index parameters; a `tail` ignores its index arguments (`TermRun.enter`), so the
  -- child is a `spawn`'s on the same words.  The hand-off of the capabilities in the argument's
  -- type (`Cx.handOffR`) is static, and on the fragment's types (no capability, no key) the
  -- identity.  Type parameters are refused on every block (`acceptDiags`); the argument's layout
  -- must be the callee's (`spawnILayoutBad`).  An argument holding device handles (`Dev`, `Reg`,
  -- `Blk`; a `Reg[d, w, rw]` is affine, so only `spawnI` passes it, consuming it in the parent)
  -- stays a `spawn`'s: `handOffR` is the identity on such a type, since `capRgnsD` has no `opq`
  -- arm (no capability) and `keyFreeT` answers `true` at `opq` (no key); each handle is one scalar
  -- word of the child's TCB (`Obj.slots`), and its device index is erased at run time.
  | .tcall .spawnI _ _ _ T ts => tyBad T <|> (ts.findSome? tyBad)
  | .bits .msb16 _ _ => some "`bits msb16`"
  | .bits _ _ _ => none
  -- the other arm's type; the sum's layout is the lowering's (`Scc.Lower.Sum`)
  | .inl τ _ | .inr τ _ => tyBad τ
  | .null μ τ => tyBad (.ptrOpt μ τ)
  | .fold _ _ => some "`fold`"
  | .intoRgn _ _ => some "`intoRgn`"
  | .mkWord .. => some "`mkWord`"
  | .ext .park _ | .ext .unpark _ => none
  -- The thread's own id (`current`): the thread pointer (`Tcb.self`). WeakCore's checker refuses
  -- it in a restricted function (`restrictedCoreOK`).
  | .ext .current _ => none
  -- Shared registers (WeakCore's `regShare`, `mmioReadS`, `mmioWriteS`): the share is the register's
  -- word unchanged, each read or write one access of its width (`Scc.Lower.Device`).
  | .ext (.regShare ..) _ | .ext (.mmioRS ..) _ | .ext (.mmioWS ..) _ => none
  -- The device-indexed register accesses and the static split (WeakCore's `mmioReadD`,
  -- `mmioWriteD`, `regAtD`): each read or write is one access of its width through a device
  -- register (`Scc.Lower.Device`), the split is address arithmetic.  Their handle types are
  -- checked by `devBad`.
  | .ext (.mmioRD ..) _ | .ext (.mmioWD ..) _ | .ext (.regAtD ..) _ => none
  -- The exclusive window operations (WeakCore's `winSplit`, `winReg`, `winSplitD`, `winReadAtD`):
  -- the static split and the register carve are address arithmetic; the run-time split and the
  -- checked read are the bounds check, total, the read one access of its width on the check's
  -- success path only (`Scc.Lower.Term`'s window operations). Lowered on `--host raw`, x86-64 only
  -- (`DevMem.check`), never certified (a device register, `Scc.Lower.Device.has`).
  | .ext (.winSplit ..) _ | .ext (.winReg ..) _ | .ext (.winSplitD ..) _ | .ext (.winReadAtD ..) _ => none
  -- WeakCore's map and unmap of device memory: calls of the kernel's routines (slots 15 and 16,
  -- `Scc.Lower.DevMem`), lowered on `--host raw`, x86-64 only (`DevMem.check`), never certified.
  -- WeakCore's checker refuses them in a restricted function (`restrictedCoreOK`).
  | .ext (.devMap ..) _ | .ext (.devUnmap _) _ => none
  -- WeakCore's lending operations (the core forms its parser writes for `lnNew[d, τ] h n else F` and
  -- `lend[d, τ] h b n else F`, and `takeBack`, `devMapO`): calls of the kernel's routines (slots 18-23,
  -- `Scc.Lower.DevMem`), lowered on `--host raw`, x86-64 only, never certified. WeakCore admits 64-bit
  -- cells, lanes and records of them (`Ty.lendCellOK`, `ExtName.ok`); scc lays out arrays of one-word
  -- elements only, so a record cell is refused here. WeakCore's checker refuses all six in a restricted
  -- function (`restrictedCoreOK`, `ExtName.isMapping`).
  | .ext (.lnTry _ τ _) _ | .ext (.lnNew _ τ _) _ | .ext (.lendTry _ τ _) _ | .ext (.lend _ τ _) _
  | .ext (.takeBack _ τ _) _ | .ext (.devMapO _ τ _) _ =>
      if words τ == some 1 then none
      else some "a lending operation on a record cell (scc lays out arrays of one-word elements only)"
  -- Every other extern is refused, the unindexed register externs and the device-only externs
  -- included.  Do not narrow this arm: WeakCore's checker does not refuse a device extern in a
  -- plain block, so this arm is what refuses it (test `reject_devext`).
  | .ext .. => some "an extern call"
  | .validate _ => some "`validate`"
  | .borrow _ _ => some "`borrow`"
  | .endBorrow _ => some "`endBorrow`"
  -- A code value: of a restricted block only (`fnptrBad`, which needs the program).
  | .fnptr _ => none
  | .callc _ _ => some "`callc`"
  -- Device memory creation: admitted with the `dev` mode (`modeBad`); WeakCore's checker refuses
  -- arrays and non-device handles, the lowering refuses other hosts (`Scc.Lower.DevMem`).
  | .devNew .. => none
  | .vmatch _ _ _ => some "`vmatch`"
  | .loadAtF _ _ _ => some "a field-path slot load"
  | .xchgAtF _ _ _ _ => some "a field-path slot exchange"
  | .freeze _ => some "`freeze`"
  | .ldl _ _ | .stl _ _ _ | .ldlw _ _ _ | .stlw _ _ _ _ => some "a lane access to a buffer (`ldl`/`stl`/`ldlw`/`stlw`)"
  | .mkWord2 .. => some "`mkWord2`"
  | .ldp .. => some "`ldp`"
  | .stp .. => some "`stp`"
  | .mkEPair .. => some "`mkEPair`"
  | .mkTicket .. => some "`mkTicket`"
  | .claim _ _ => some "`claim`"
  -- `fetch add` on an `Int` cell also grows without bound.  If it enters the
  -- fragment, its checked form must be a CAS loop that never stores on
  -- overflow, never `ldaddal`/`lock xadd`: those publish the wrapped value
  -- before the check could abort.
  | .fetch .. => some "a fetch-op (`fetch`)"
  | .isTy _ _ => some "a type test (`isTy`)"

/-- The atoms an operation of the fragment reads. -/
def opAts : Op → List At
  | .atom a | .new a _ | .publish a | .nameI a | .toInt a | .cvt _ _ a | .asLanes _ _ a
  | .fop1 _ a | .bit1 _ a | .pack a _ _ | .packT a _ _ | .call _ _ a _ | .tcall _ _ _ a _ _
  | .newBuf a _ | .fld _ a | .load _ a => [a]
  | .pair a b | .add a b | .sub a b | .idx a b | .xchg a b | .loadAt a b | .fop _ a b
  | .fcmp _ a b | .lane a b | .bits _ a b | .store _ a b _ | .rem a b | .band a b => [a, b]
  | .xchgAt a b c | .setLane a b c | .bufInit a b c => [a, b, c]
  | _ => []

/-- The first integer literal that does not fit in 64 bits. -/
def bigLit (as : List At) : Option Nat :=
  as.findSome? fun | .lit n => if n ≥ 2 ^ 64 then some n else none | _ => none

def bigLitDiag (src fn : String) (pats : List String) (as : List At) : List Diag :=
  match bigLit as with
  | some n => [diagAt src fn pats s!"the literal {n} does not fit in 64 bits (in '{fn}')"]
  | none => []

/-- The first literal or scaling constant of an index term that does not fit
in 64 bits. -/
def idxBig : Idx → Option Nat
  | .lit n => if n ≥ 2 ^ 64 then some n else none
  | .var _ => none
  | .add i j | .sub i j => idxBig i <|> idxBig j
  | .smul n i => if n ≥ 2 ^ 64 then some n else idxBig i

/-- The first index literal of a refinement predicate that does not fit in
64 bits. -/
def predBig : Pred → Option Nat
  | .tt => none
  | .le i j | .eq i j => idxBig i <|> idxBig j
  | .and p q => predBig p <|> predBig q
  | .ini i => idxBig i

/-- The first index literal of a type that does not fit in 64 bits (the
fragment's types: singletons, arrays, refinements and what contains them). -/
def tyBig : Ty → Option Nat
  | .intS i => idxBig i
  | .array i t => idxBig i <|> tyBig t
  | .prod a b | .sum a b | .code a b _ => tyBig a <|> tyBig b
  | .ptr _ t | .ptrOpt _ t | .loc _ t => tyBig t
  | .mu t | .iall t | .iex t | .tex _ t => tyBig t
  | .refine t ψ => tyBig t <|> predBig ψ
  | _ => none

/-- The types an operation of the fragment names. -/
def opTys : Op → List Ty
  | .newBuf _ τ | .zero τ | .pack _ _ τ => [τ]
  | .packT _ σ τ => [σ, τ]
  | .call _ _ _ ts => ts
  | .tcall .spawn _ _ _ T ts | .tcall .spawnI _ _ _ T ts => T :: ts
  | .null μ τ => [.ptrOpt μ τ]
  | _ => []

def tyBigDiag (src fn : String) (pats : List String) (where_ : String) (ts : List Ty) : List Diag :=
  match ts.findSome? tyBig with
  | some n => [diagAt src fn pats s!"the index literal {n} does not fit in 64 bits ({where_})"]
  | none => []

/-- A `newBuf` of literal length `n` whose regions would take `2^32` bytes or
more: `8·n` bytes per word of the element in a region (`Scc/LAYOUT.md` §3),
beyond what a 32-bit byte offset of the locative's offset word addresses. -/
def bufTooBig : Op → Option Nat
  | .newBuf (.lit n) τ => if 8 * n * ((words τ).getD 1) ≥ 2 ^ 32 then some n else none
  | _ => none

/-- A `spawnI` whose argument type `T` has another runtime layout (`Obj.slots`) than its
callee's declared argument type: the child's TCB is laid out at `T` (`Lower.Term.spawn`), its
trampoline at the callee's `argTy` (`Lower.Runtime.threadF`), and the two must agree word for
word, trace words included.  WeakCore's checker makes `T` a subtype of the callee's instantiated
argument type, and on the fragment's types subsumption (`sub`: `Int[i] ≤ Int`, forgetting a
refinement, componentwise on products) and index instantiation keep the layout, so a checked
program does not reach this; it guards the lowering against a wider subsumption. -/
def spawnILayoutBad (p : Prog) : Op → Option String
  | .tcall .spawnI f _ _ T _ => match p.find? (·.name == f) with
      | some d => if Obj.slots T 0 0 == Obj.slots d.argTy 0 0 then none else
          some s!"a `spawnI` of '{f}' whose argument layout differs from '{f}''s declared argument type"
      | none => none
  | _ => none

/-- A `fnptr` of a block that is not a `restricted` declaration of the program: scc lowers code
values only for handler binding, whose handlers are restricted (WeakCore's slot type). -/
def fnptrBad (p : Prog) : Op → Option String
  | .fnptr f => match p.find? (·.name == f) with
      | some d => match d.kind with
        | CoreTerm.DeclKind.restricted .. => none
        | _ => some s!"`fnptr` of '{f}', which is not a restricted declaration,"
      | none => some s!"`fnptr` of '{f}', which is not a restricted declaration,"
  | _ => none

/-- Check one block's body against the fragment. -/
partial def exprDiags (p : Prog) (src fn : String) : Expr → List Diag
  | .let_ x op e =>
      let here := match opBad op <|> spawnILayoutBad p op <|> fnptrBad p op with
        | some c => [diagAt src fn (bindPats x) s!"{c} is not in the accepted fragment (in '{fn}', binding '{x}')"]
        | none =>
          match bufTooBig op with
          | some n => [diagAt src fn (bindPats x)
              s!"the buffer of {n} elements would take 4 GiB or more in a region, beyond the 32-bit byte offsets of its locatives (in '{fn}', binding '{x}')"]
          | none =>
            bigLitDiag src fn (bindPats x) (opAts op) ++
              tyBigDiag src fn (bindPats x) s!"in '{fn}', binding '{x}'" (opTys op)
      here ++ exprDiags p src fn e
  | .split a x _ e => bigLitDiag src fn (bindPats x) [a] ++ exprDiags p src fn e
  | .unpack a _ x e | .unpackT a _ x e => bigLitDiag src fn (bindPats x) [a] ++ exprDiags p src fn e
  | .ifeq a b e₁ e₂ => bigLitDiag src fn ["if "] [a, b] ++ exprDiags p src fn e₁ ++ exprDiags p src fn e₂
  | .iflt a b _ e₁ e₂ => bigLitDiag src fn ["iflt "] [a, b] ++ exprDiags p src fn e₁ ++ exprDiags p src fn e₂
  | .ret a => bigLitDiag src fn ["ret "] [a]
  | .tail _ _ a _ => bigLitDiag src fn ["tail "] [a]
  | .region _ _ _ _ _ => [diagAt src fn ["region"] s!"`region` is not in the accepted fragment (in '{fn}')"]
  | .openPub _ _ _ _ _ => [diagAt src fn ["openPub"] s!"`openPub` is not in the accepted fragment (in '{fn}')"]
  | .case a _ e₁ _ e₂ => bigLitDiag src fn ["case "] [a] ++ exprDiags p src fn e₁ ++ exprDiags p src fn e₂
  | .ifnull a e₁ _ e₂ => bigLitDiag src fn ["ifnull"] [a] ++ exprDiags p src fn e₁ ++ exprDiags p src fn e₂
  | .parity _ _ _ _ => [diagAt src fn ["parity"] s!"`parity` is not in the accepted fragment (in '{fn}')"]
  -- This arm admits `cas` with no check of its own. It relies on `tyBad`/`modeBad`
  -- refusing protocol words, capabilities and region modes (in signatures and in every
  -- binding's type), and on WeakCore's checker refusing own, device and non-one-word cells
  -- (`casCellTy`, §3.5), so that only a plain `pub` one-word cell reaches the lowering
  -- (which re-checks it). If `tyBad` ever admits `Word` or region types, this arm must
  -- refuse them. Outside the proved fragment: no correctness theorem covers it.
  | .cas _ _ w e v _ ok fail =>
      bigLitDiag src fn ["cas "] [w, e, v] ++ exprDiags p src fn ok ++ exprDiags p src fn fail
  | .casp .. => [diagAt src fn ["casp "] s!"`casp` is not in the accepted fragment (in '{fn}')"]

/-- `newBuf`s of zero-word elements in a block's body (their bindings): the
code check's heap counter counts a buffer's words in source units, so such a
buffer is outside what `scc --code` certifies (`codeDiags`). -/
partial def zeroBufs : Expr → List String
  | .let_ x op e =>
      (match op with
       | .newBuf _ τ => if words τ == some 0 then [x] else []
       | _ => []) ++ zeroBufs e
  | .split _ _ _ e | .unpack _ _ _ e | .unpackT _ _ _ e => zeroBufs e
  | .ifeq _ _ e₁ e₂ => zeroBufs e₁ ++ zeroBufs e₂
  | .iflt _ _ _ e₁ e₂ => zeroBufs e₁ ++ zeroBufs e₂
  | .ifnull _ e₁ _ e₂ => zeroBufs e₁ ++ zeroBufs e₂
  | .cas _ _ _ _ _ _ e₁ e₂ => zeroBufs e₁ ++ zeroBufs e₂
  | .case _ _ e₁ _ e₂ => zeroBufs e₁ ++ zeroBufs e₂
  | _ => []

/-- **The code check's limits on the source** (`scc --code`, both ISAs):
a `newBuf` of a zero-word element type is refused (`zeroBufs`). The compiler
itself accepts it. -/
def codeDiags (src : String) (p : Prog) : List Diag :=
  let ext := externs p
  p.flatMap fun d =>
    if ext.any (·.1 == d.name) then [] else
    (zeroBufs d.body).map fun x => diagAt src d.name (bindPats x)
      s!"a buffer of zero-word elements is outside the certified fragment of the code check (in '{d.name}', binding '{x}')"

/-- The entry point's shape: what `main` takes. -/
inductive EntryArg
  /-- `main(a : Unit)` -/
  | unit
  /-- `main(a : ThreadId)` (or the older stub `Ptr pub Void`): the main
  thread's `ThreadId`. -/
  | tid
  /-- `main(a : S * ThreadId)` (or `S * Ptr pub Void`), with `S` the result of the setup block
  `rodata(u : Unit) : S`, run as code before `main` (static data by the
  heap-bytes route). -/
  | setupTid
  /-- **A device start** (WeakCore's `TermStartD.boardTerm`): `main(m : CA * ThreadId)` with the
  block `setup(a : A) : CA * DA` and exactly one `device` declaration `dev(x : DA)`. The start
  calls `setup` on the start argument `a : A` (built by the platform), spawns the device on `da`,
  and calls `main` on `(ca, d)`, `d` the device thread's id. Only a program with a `device`
  declaration is classified so (`entryOf`'s `dev`); `Frontend.run` checks the start with
  WeakCore's decidable `TermStartD.BoardOK` fields (`boardDiags`). scc spawns no device thread
  (the hardware stands for it). Not certified: a program with a device declaration refuses the
  certification options (`Scc.Cli`), and `Scc.Sem.SrcOut.progInit` classifies `main` by its
  type only, so it would read a board `main` as the `rodata` start. -/
  | board
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The entry point's shape: what `main` takes and whether it returns an `Int`. -/
structure Entry where
  arg : EntryArg
  retInt : Bool
  /-- **The binding start** (WeakCore's `TermStartL.startDL`), for a device start (`arg = .board`)
  whose `main` takes `CA * (ThreadId * Z)` with `Z` the packages of `L` lines at handler budgets
  `F S` (`bindLinesOf`): `some (L, F, S)`. The program checked is `progL p F S` (`bindProgL`). -/
  lines : Option (Nat × Nat × Nat) := none
  deriving Repr, Inhabited

/-- Check the entry point `main`.  `dev`: the source has a `device` declaration (`Frontend.run`
passes it; the program `p` itself is the compiled one, without its device declarations). Only
then is `main(m : CA * ThreadId)` with a block `setup` and no block `rodata` a device start
(`EntryArg.board`); with `dev = false` the classification ignores `setup`. -/
def entryOf (src : String) (p : Prog) (dev : Bool := false) : Except Diag Entry := do
  let d ← match p.find? (·.name == "main") with
    | some d => pure d
    | none => throw { msg := "no block named 'main'" }
  let bad (m : String) : Diag := diagAt src "main" [] m
  if !d.tparams.isEmpty || !d.idx.isEmpty then throw (bad "'main' may not have type or index parameters")
  let retInt ← match d.retTy with
    | .int => pure true
    | .unit => pure false
    | _ => throw (bad "'main' must return Int (the exit status) or Unit")
  let arg ← match d.argTy with
    | .unit => pure EntryArg.unit
    | .ptr .pub .void | .tid => pure .tid
    | .prod _ (.prod .tid Z) =>
        match bindLinesOf Z with
        | some lfs =>
            if !dev then throw (bad "a binding start ('main(m : CA * (ThreadId * lines))') needs a device declaration")
            else if (p.find? (·.name == "setup")).isNone then
              throw (bad "a binding start ('main(m : CA * (ThreadId * lines))') needs a block 'setup'")
            else if (p.find? (·.name == "rodata")).isSome then
              throw (bad "a binding start's block 'setup' and a setup block 'rodata' cannot both start 'main'")
            else return ⟨.board, retInt, some lfs⟩
        | none => throw (bad "'main' must take Unit, ThreadId, or S * ThreadId")
    | .prod s (.ptr .pub .void) | .prod s .tid =>
        if dev && d.argTy == .prod s .tid && (p.find? (·.name == "setup")).isSome then
          if (p.find? (·.name == "rodata")).isSome then
            throw (bad "a device start's block 'setup' and a setup block 'rodata' cannot both start 'main'")
          else pure .board
        else
        match p.find? (·.name == "rodata") with
        | some r =>
            if r.tparams.isEmpty && r.idx.isEmpty && r.argTy == .unit && r.retTy == s then pure .setupTid
            else throw (bad "'main(a : S * ThreadId)' needs a setup block 'rodata(u : Unit) : S'")
        | none => throw (bad "'main(a : S * ThreadId)' needs a setup block 'rodata(u : Unit) : S'")
    | _ => throw (bad "'main' must take Unit, ThreadId, or S * ThreadId")
  pure ⟨arg, retInt, none⟩

/-- All fragment diagnostics of a program.  A `device` declaration is not checked: it is not
compiled (`deviceDiags`). -/
def acceptDiags (src : String) (p : Prog) : List Diag :=
  let ext := externs p
  p.flatMap fun d =>
    if d.kind == .device then [] else
    let sig := match tyBad d.argTy <|> tyBad d.retTy with
      | some c => [diagAt src d.name [] s!"{c} is not in the accepted fragment (in the signature of '{d.name}')"]
      | none => tyBigDiag src d.name [] s!"in the signature of '{d.name}'" [d.argTy, d.retTy]
    let tps := if d.tparams.isEmpty then [] else
      [diagAt src d.name [] s!"type parameters are not in the accepted fragment (block '{d.name}')"]
    -- A restricted declaration is accepted: WeakCore's checker (`typecheck`) has checked its
    -- rules, fuel and stack cells, and the lowering checks its stack bytes
    -- (`Scc.Lower.Restricted`). An extern's body is replaced by the runtime; it is not compiled.
    if ext.any (·.1 == d.name) then sig else sig ++ tps ++ exprDiags p src d.name d.body

/-- The blocks a body calls, tail-calls, spawns or names as a code value
(`fnptr`), in every sub-term (whether or not the fragment admits it). -/
def reachedE : Expr → List String
  | .let_ _ op e =>
      (match op with
       | .call f .. | .tcall _ f .. | .fnptr f => [f]
       | _ => []) ++ reachedE e
  | .split _ _ _ e => reachedE e
  | .unpack _ _ _ e => reachedE e
  | .unpackT _ _ _ e => reachedE e
  | .region _ _ _ _ e => reachedE e
  | .openPub _ _ _ _ e => reachedE e
  | .case _ _ e₁ _ e₂ => reachedE e₁ ++ reachedE e₂
  | .ifnull _ e₁ _ e₂ => reachedE e₁ ++ reachedE e₂
  | .parity _ _ e₁ e₂ => reachedE e₁ ++ reachedE e₂
  | .ifeq _ _ e₁ e₂ => reachedE e₁ ++ reachedE e₂
  | .iflt _ _ _ e₁ e₂ => reachedE e₁ ++ reachedE e₂
  | .cas _ _ _ _ _ _ e₁ e₂ => reachedE e₁ ++ reachedE e₂
  | .casp _ _ _ _ _ _ _ _ e₁ e₂ => reachedE e₁ ++ reachedE e₂
  | .ret _ => []
  | .tail f .. => [f]

/-- **The extern's loop is reached only through the extern**: a compiled
block that calls, tail-calls, spawns or takes a code value of the loop
(`isPrintLoop`, anywhere in its body: `reachedE`) is refused,
since the loop is not compiled (the lowering would read the call as the
extern's). -/
def modelDiags (src : String) (p : Prog) : List Diag :=
  let ext := externs p
  let loops := (p.filter isPrintLoop).map (·.name)
  p.flatMap fun d =>
    if ext.any (·.1 == d.name) || d.kind == .device then [] else
    ((reachedE d.body).filter loops.contains).eraseDups.map fun f =>
      diagAt src d.name [] s!"the output extern's loop '{f}' may be reached only from the extern (in '{d.name}')"

/-! ## Device declarations: accepted, not compiled

A `device` declaration models a device in WeakCore (a start spawns it on a board); scc's start
spawns none, the hardware stands for it.  So scc accepts the declaration without checking it
against the fragment and does not compile it (`run` leaves it out of `Checked.prog`), with a
warning (`deviceWarnings`).  Since it is not compiled, no compiled block may call, tail-call,
spawn or name it (`deviceDiags`), and `main` may not be one. -/

/-- The names of the program's `device` declarations. -/
def deviceDecls (p : Prog) : List String := (p.filter (·.kind == .device)).map (·.name)

/-- No compiled block reaches a device declaration, and `main` is not one. -/
def deviceDiags (src : String) (p : Prog) : List Diag :=
  let ext := externs p
  let devs := deviceDecls p
  (if devs.contains "main" then [diagAt src "main" [] "'main' may not be a device declaration"] else []) ++
  p.flatMap fun d =>
    if ext.any (·.1 == d.name) || d.kind == .device then [] else
    ((reachedE d.body).filter devs.contains).eraseDups.map fun f =>
      diagAt src d.name [] s!"the device declaration '{f}' is not compiled (the hardware stands for it), so no compiled block may call, tail-call, spawn or name it (in '{d.name}')"

/-- One warning per `device` declaration. -/
def deviceWarnings (src : String) (p : Prog) : List Diag :=
  (p.filter (·.kind == .device)).map fun d =>
    diagAt src d.name [] s!"the device declaration '{d.name}' is not compiled: the hardware stands for it"

/-! ## Device starts (`EntryArg.board`)

WeakCore's device start is `TermStartD.boardTerm` with the decidable program-side facts
`TermStartD.BoardOK`. That module's imports hold an executable's `main` (`WeakCore.WeakMem`), so
the frontend cannot import it; the definitions the checks need are restated here, verbatim
(`board*` below), and `Scc/FrontendBoardEq.lean` proves each equal to WeakCore's definition
at every argument. -/

/-- Mirror of `TermStartW.unRefine` (WeakCore/TermStartW.lean). -/
def boardUnRefine : Ty → Ty
  | .refine t _ => boardUnRefine t
  | t => t

/-- Mirror of `TermStartW.numWord` (WeakCore/TermStartW.lean). -/
def boardNumWord (t : Ty) : Bool :=
  (intOf t).isSome || (fixOf (boardUnRefine t)).isSome || (lanesOf (boardUnRefine t)).isSome

/-- Mirror of `TermStartW.mainRet` (WeakCore/TermStartW.lean). -/
def boardMainRet (p : Prog) : Option Ty := (p.find? (·.name == "main")).map (·.retTy)

/-- Mirror of `TermStartW.exitTail` (WeakCore/TermStartW.lean). -/
def boardExitTail : Option Ty → Expr
  | some t =>
      if (intOf t).isSome then .let_ "u" (.ext .exitEv (.var "r")) (.ret .unit)
      else if boardNumWord t then
        .let_ "v" (.cvt false .w64 (.var "r"))
          (.let_ "n" (.toInt (.var "v")) (.let_ "u" (.ext .exitEv (.var "n")) (.ret .unit)))
      else .let_ "u" (.ext .exitEv (.lit 0)) (.ret .unit)
  | none => .let_ "u" (.ext .exitEv (.lit 0)) (.ret .unit)

/-- Mirror of `TermStartD.boardTerm` (WeakCore/TermStartD.lean): the device start's wrapper body (`setup(a)`, the spawn of `dev` on
`da` at `T`, `main(ca, d)`, the exit). -/
def boardTerm (dev : String) (T : Ty) (rt : Option Ty) : Expr :=
  .let_ "s" (.call "setup" [] (.var "a")) <|
  .split (.var "s") "ca" "da" <|
  .let_ "d" (.tcall .spawn dev [] (.var "da") T) <|
  .let_ "m" (.pair (.var "ca") (.var "d")) <|
  .let_ "r" (.call "main" [] (.var "m")) (boardExitTail rt)

/-- Mirror of `TermStartD.bcx` (WeakCore/TermStartD.lean) at a start with argument type `A`: `a : A`, returning `Unit`. -/
def boardCx (A : Ty) : Cx := { vars := [("a", A, true)], ret := .unit }

/-- Mirror of `TermStartD.devCount` (WeakCore/TermStartD.lean). -/
def boardDevCount (k : Nat) : Ty → Nat
  | .opq (.dev (.var j)) => if j = k then 1 else 0
  | .prod a b | .sum a b => boardDevCount k a + boardDevCount k b
  | .array _ t | .ptr _ t | .ptrOpt _ t | .loc _ t | .mu t | .tex _ t | .refine t _ => boardDevCount k t
  | .iall t | .iex t => boardDevCount (k + 1) t
  | _ => 0

/-- Mirror of `TermStartD.onlyDevPos` (WeakCore/TermStartD.lean). -/
def boardOnlyDevPos (k : Nat) : Ty → Bool
  | .opq (.dev d) | .opq (.regD d _ _) | .opq (.blkD d _ _ _ _ _) | .opq (.sreg d _ _) => d == .var k || !d.mentions k
  -- (Win) a window's device index is a whole-index position; its length may not mention the package's variable.
  | .opq (.winD d l _ _ _) | .opq (.swin d l _ _ _) => (d == .var k || !d.mentions k) && !l.mentions k
  | .prod a b | .sum a b => boardOnlyDevPos k a && boardOnlyDevPos k b
  | .array i t => !i.mentions k && boardOnlyDevPos k t
  | .ptr μ t | .ptrOpt μ t | .loc μ t => !μ.mentions k && boardOnlyDevPos k t
  | .mu t | .tex _ t => boardOnlyDevPos k t
  | .refine t ψ => !ψ.mentions k && boardOnlyDevPos k t
  | .iall t | .iex t => boardOnlyDevPos (k + 1) t
  | t => !t.idxMentions k

/-- Mirror of `TermStartD.pkgOK` (WeakCore/TermStartD.lean). -/
def boardPkgOK : List Bool → Ty → Bool
  | bs, .opq o => match o, o.idx with
    | .busD _, _ => false
    | _, none => true
    | _, some (.var j) => bs.getD j false
    | _, some _ => false
  | bs, .prod a b | bs, .sum a b => boardPkgOK bs a && boardPkgOK bs b
  | bs, .code a b _ => boardPkgOK (bs.map fun _ => false) a && boardPkgOK (bs.map fun _ => false) b
  | bs, .array _ t | bs, .ptr _ t | bs, .ptrOpt _ t | bs, .loc _ t | bs, .mu t | bs, .tex _ t | bs, .refine t _ =>
      boardPkgOK bs t
  | bs, .iall t => boardPkgOK (false :: bs) t
  | bs, .iex t => boardPkgOK ((boardDevCount 0 t == 1 && boardOnlyDevPos 0 t) :: bs) t
  | _, _ => true

/-- Mirror of `TermStartD.DevPkgOK` (WeakCore/TermStartD.lean): the start condition's shape part at a start argument type. -/
def boardDevPkgOK (t : Ty) : Bool := boardPkgOK [] t

/-- Mirror of `TermStartD.noWinO` (WeakCore/TermStartD.lean). No catch-all, as there. -/
def boardNoWinO : Opq → Bool
  | .winD .. | .swin .. | .sreg .. => false
  | .reg .. | .blk .. | .bus | .irq | .dev _ | .regD .. | .blkD .. | .busD _ => true
  | .line _ => true
  | .lent .. => true

/-- Mirror of `TermStartD.noWin` (WeakCore/TermStartD.lean). No catch-all, as there. -/
def boardNoWin : Ty → Bool
  | .unit | .void | .int | .intS _ | .fix .. | .lanes .. | .share _ | .cap .. | .word .. | .tok .. | .word2 ..
  | .tok2 .. | .epair .. | .tokE .. | .tvar _ | .tid => true
  | .opq o => boardNoWinO o
  | .prod a b | .sum a b | .code a b _ => boardNoWin a && boardNoWin b
  | .array _ t | .ptr _ t | .ptrOpt _ t | .loc _ t | .mu t | .iall t | .iex t | .tex _ t | .refine t _ => boardNoWin t

/-! ### The window start's package types (WeakCore's `TermStartP`, restated) -/

/-- Mirror of `TermStartP.pieceTy`: one BAR piece, `∃n. (Win[d, n, align 3, rw, 64] * Int[n]) * U64`. -/
def boardPieceTy : Ty :=
  .iex (.prod (.prod (.opq (.winD (.var 1) (.var 0) 3 true .w64)) (.intS (.var 0))) (.fix false .w64))

/-- Mirror of `TermStartP.cfgTy`: the configuration window, `∃n. Win[d, n, align 12, ro, 32] * Int[n]`. -/
def boardCfgTy : Ty := .iex (.prod (.opq (.winD (.var 1) (.var 0) 12 false .w32)) (.intS (.var 0)))

/-- Mirror of `TermStartP.prodN`. -/
def boardProdN (t : Ty) : Nat → Ty
  | 0 => .unit
  | 1 => t
  | k + 2 => .prod t (boardProdN t (k + 1))

/-- Mirror of `TermStartP.fnPkgTy`: one PCI function's package, `∃d. Dev[d] * (18 pieces * cfg)`. -/
def boardFnPkgTy : Ty := .iex (.prod (.opq (.dev (.var 0))) (.prod (boardProdN boardPieceTy 18) boardCfgTy))

/-- Mirror of `TermStartP.pkgTy`: the packages of `k` PCI functions. -/
def boardPkgTy (k : Nat) : Ty := boardProdN boardFnPkgTy k

/-- Mirror of `TermStartP.pkgArgOK`: the start argument is a window-free non-PCI part beside
exactly `pkgTy k`. -/
def boardPkgArgOK (k : Nat) (t : Ty) : Bool :=
  match t with
  | .prod l q => q == boardPkgTy k && boardNoWin l
  | _ => false

/-- **The number of function packages** of a start argument type `l * P`: `some k` when `P` is a
right-nested product of `k ≥ 1` copies of `boardFnPkgTy` (so `P = boardPkgTy k`); the binding
start with window packages (`bindChecksP`) is chosen by it. Not a mirror: `bindChecksP` checks
`boardPkgArgOK k` itself. -/
def boardPkgCount (t : Ty) : Option Nat :=
  match t with
  | .prod _ q => go q
  | _ => none
where
  go : Ty → Option Nat
    | q@(.prod a b) => if q == boardFnPkgTy then some 1 else if a == boardFnPkgTy then (go b).map (· + 1) else none
    | q => if q == boardFnPkgTy then some 1 else none

/-- **A device start's checks** on the whole program `p` (its device declarations included), for
the device declaration `dev(x : T)` and the start argument type `A` (`setup`'s): the failed ones'
messages. With `b := {dev, devTy := T, argTy := A, args := []}` these are the decidable fields
of WeakCore's `TermStartD.BoardOK p b` (`checked`, `scope`, `devKind`, `wrap`, `wrapW`,
`wrapScope`, `argDrf`, `argTv`, `noWinArg`) and its start condition's shape part `TermStartD.DevPkgOK A`
(`Scc/FrontendBoardEq.lean`: `boardOK_of_boardChecks`). The remaining fields (`arg`,
`regsIn`, `regsNodup`, `devCode`) are about the start's words and registers, which the platform
supplies at run time. -/
def boardChecks (p : Prog) (dev : String) (T A : Ty) : List String :=
  let w := boardTerm dev T (boardMainRet p)
  let err (r : M Unit) (m : String) : List String := match r with
    | .ok () => []
    | .error x => [s!"{m}: {x}"]
  let chk (ok : Bool) (m : String) : List String := if ok then [] else [m]
  err (checkProg p) "a device start's program does not check as a whole" ++
  chk (TermScope.ProgScopeOKW p) "a device start's program is outside WeakCore's scope (`ProgScopeOKW`)" ++
  chk (((p.find? (·.name == dev)).map (·.kind == .device)).getD false)
    s!"the device start's device '{dev}' is not a device declaration" ++
  err (check p (boardCx A) w)
    s!"the device start (setup(a), spawn of '{dev}', main(ca, d)) does not check" ++
  err (TermScope.checkW p (boardCx A) w)
    s!"the device start (setup(a), spawn of '{dev}', main(ca, d)) does not check (`checkW`)" ++
  chk (TermScope.allOK w) "the device start is outside WeakCore's scope (`allOK`)" ++
  chk (TermScope.drf A) "the device start's argument type holds a region mode or an index universal" ++
  chk (TermClose.tb 0 A && TermTv.mg A && TermScope.wrapOK A)
    "the device start's argument type is not closed, or carries a key" ++
  chk (boardDevPkgOK A)
    "the device start's argument type is not a list of device packages (each `exists d.` holds exactly one `Dev[d]` and uses `d` only as the whole index of its handles; no `Bus[d]`)" ++
  chk (boardNoWin A) "the device start's argument type holds a window, a shared window or a shared register" ++
  chk (BindRules.noLine A && BindRules.noLine T)
    "the device start's argument type or its device's argument type holds a line token (`Line[l]`): only the binding start makes one"

/-! ## The binding start (`Entry.lines`)

WeakCore's binding start (`TermStartL.startDL`) runs the program `progL p F S`, the user's blocks
followed by the six routines of handler binding at budgets `F S` (`BindDecls.bindDecls`), with the
wrapper `TermStartL.boardTermL`. Its decidable conditions are the fields of `TermStartL.BoardOKL`.
That module's imports hold an executable's `main` (as `TermStartD`'s), so the definitions the
checks need are restated here, verbatim (`bind*` below), and `Scc/FrontendBoardEq.lean`
proves each equal to WeakCore's. scc runs no line thread and no device thread: its runtime makes
the line slots, runs a line's handler on the line's interrupt and implements `rebind` natively;
the user's blocks are compiled, the six routines are not (`rebind` is a kernel routine,
`Scc.Lower.Term`). -/

/-- The binding start's program: the user's blocks, then the six routines (`TermStartL.progL`). -/
def bindProgL (p : Prog) (F S : Nat) : Prog := p ++ BindDecls.bindDecls F S

/-- Mirror of `TermStartL.lineP` (WeakCore/TermStartL.lean). -/
def bindLineP : Ty := .iex (.prod (.opq (.line (.var 0))) (.opq (.line (.var 0))))

/-- Mirror of `TermStartL.lineTy` (WeakCore/TermStartL.lean). -/
def bindLineTy : Nat → Ty
  | 0 => .unit
  | 1 => bindLineP
  | n + 2 => .prod bindLineP (bindLineTy (n + 1))

/-- Mirror of `TermStartL.blN` (WeakCore/TermStartL.lean). -/
def bindBlN (x : String) (k : Nat) : String := "bl_" ++ x ++ toString k

/-- Mirror of `TermStartL.lineSeg` (WeakCore/TermStartL.lean). -/
def bindLineSeg (F S k : Nat) (pk : String) (rest : Expr) : Expr :=
  .unpack (.var pk) (bindBlN "l" k) (bindBlN "g" k) <|
  .split (.var (bindBlN "g" k)) (bindBlN "g1" k) (bindBlN "g2" k) <|
  .let_ (bindBlN "c" k) (.new (.var "bl_me") (some .tid)) <|
  .let_ (bindBlN "tc" k) (.publish (.var (bindBlN "c" k))) <|
  .let_ (bindBlN "a" k) (.pair (.var (bindBlN "tc" k)) (.var (bindBlN "g1" k))) <|
  .let_ (bindBlN "b" k) (.call "mkSlot" [bindBlN "l" k] (.var (bindBlN "a" k))) <|
  .unpack (.var (bindBlN "b" k)) (bindBlN "r" k) (bindBlN "s" k) <|
  .let_ (bindBlN "t" k) (.tcall .spawnI "lineForever" [bindBlN "r" k, bindBlN "l" k] (.var (bindBlN "s" k)) (bindSlTy F S)) <|
  .let_ (bindBlN "x" k) (.store false (.var (bindBlN "tc" k)) (.var (bindBlN "t" k)) none) <|
  .let_ (bindBlN "q" k) (.pair (.var (bindBlN "b" k)) (.var (bindBlN "g2" k))) <|
  .let_ (bindBlN "P" k) (.pack (.var (bindBlN "q" k)) (bindBlN "l" k) (bindLinePkgTy F S)) rest

/-- Mirror of `TermStartL.linesGo` (WeakCore/TermStartL.lean). -/
def bindLinesGo (F S : Nat) (body : Expr) : Nat → Nat → String → Expr
  | _, 0, _ => body
  | k, 1, cur => bindLineSeg F S k cur body
  | k, n + 2, cur =>
      .split (.var cur) (bindBlN "p" k) (bindBlN "n" k)
        (bindLineSeg F S k (bindBlN "p" k) (bindLinesGo F S body (k + 1) (n + 1) (bindBlN "n" k)))

/-- Mirror of `TermStartL.zName` (WeakCore/TermStartL.lean). -/
def bindZName (L k : Nat) : String := if k = L then bindBlN "P" k else bindBlN "z" k

/-- Mirror of `TermStartL.zLets` (WeakCore/TermStartL.lean). -/
def bindZLets (L : Nat) (e : Expr) : Expr :=
  ((List.range (L - 1)).reverse).foldr
    (fun i acc => .let_ (bindBlN "z" (i + 1)) (.pair (.var (bindBlN "P" (i + 1))) (.var (bindZName L (i + 2)))) acc) e

/-- Mirror of `TermStartL.idName` (WeakCore/TermStartL.lean). -/
def bindIdName (L k : Nat) : String := if k = L then bindBlN "t" k else bindBlN "i" k

/-- Mirror of `TermStartL.idLets` (WeakCore/TermStartL.lean). -/
def bindIdLets (L : Nat) (e : Expr) : Expr :=
  ((List.range (L - 1)).reverse).foldr
    (fun i acc => .let_ (bindBlN "i" (i + 1)) (.pair (.var (bindBlN "t" (i + 1))) (.var (bindIdName L (i + 2)))) acc) e

/-- Mirror of `TermStartL.boardTermL` (WeakCore/TermStartL.lean): the binding start's wrapper. -/
def bindTermL (dev : String) (T : Ty) (rt : Option Ty) (L F S : Nat) : Expr :=
  .let_ "s" (.call "setup" [] (.var "a")) <|
  .split (.var "s") "ca" "da" <|
  if L = 0 then
    .let_ "d" (.tcall .spawnI dev [] (.var "da") T) <|
    .let_ "m" (.pair (.var "ca") (.var "d")) (.let_ "r" (.call "main" [] (.var "m")) (boardExitTail rt))
  else
    .let_ "bl_me" (.ext .current .unit) <|
    bindLinesGo F S
      (bindIdLets L <|
        .let_ "bl_da" (.pair (.var "da") (.var (bindIdName L 1))) <|
        .let_ "d" (.tcall .spawnI dev [] (.var "bl_da") T) <|
        bindZLets L <|
        .let_ "bl_dl" (.pair (.var "d") (.var (bindZName L 1))) <|
        .let_ "m" (.pair (.var "ca") (.var "bl_dl")) (.let_ "r" (.call "main" [] (.var "m")) (boardExitTail rt)))
      1 L "ln"

/-- Mirror of `TermStartL.bcxL` (WeakCore/TermStartL.lean) at a start with argument type `A` and
`L` lines. -/
def bindCxL (A : Ty) (L : Nat) : Cx := { vars := [("a", A, true), ("ln", bindLineTy L, true)], ret := .unit }

/-- **A binding start's checks** on the user's program `p` (its device declarations included),
for the device declaration `dev(x : T)`, the start argument type `A` (`setup`'s), `L` lines and
handler budgets `F S`: the failed ones' messages. With `bl := {b := {dev, devTy := T, argTy := A,
args := []}, nLines := L}` these are the decidable fields of WeakCore's
`TermStartL.BoardOKL p bl F S` that do not concern the start's words (`checked`, `scope`,
`devKind`, `wrap`, `wrapW`, `wrapScope`, `wrapScan`, `argDrf`, `argTv`, `reserved`, `noLineArg`,
`devCells`, `lineDrf`, `lineTv`, `noWinArg`; `Scc/FrontendBoardEq.lean`:
`boardOKL_of_bindChecks`), and the device start's shape part `TermStartD.DevPkgOK A`. The
remaining fields (`arg`, `lineArg`, `lines`, `regsIn`, `regsNodup`, `devCode`) are about the
start's words and registers, which the platform supplies at run time. -/
def bindChecks (p : Prog) (dev : String) (T A : Ty) (L F S : Nat) : List String :=
  let pl := bindProgL p F S
  let w := bindTermL dev T (boardMainRet pl) L F S
  let cx := bindCxL A L
  let err (r : M Unit) (m : String) : List String := match r with
    | .ok () => []
    | .error x => [s!"{m}: {x}"]
  let chk (ok : Bool) (m : String) : List String := if ok then [] else [m]
  let sc := scan annNew (progTgts pl) [] w
  err (checkProg pl) "a binding start's program (with the six routines of handler binding) does not check as a whole" ++
  chk (TermScope.ProgScopeOKW pl) "a binding start's program is outside WeakCore's scope (`ProgScopeOKW`)" ++
  chk (((pl.find? (·.name == dev)).map (·.kind == .device)).getD false)
    s!"the binding start's device '{dev}' is not a device declaration" ++
  err (check pl cx w) s!"the binding start (setup(a), the {L} line slots, spawn of '{dev}', main) does not check" ++
  err (TermScope.checkW pl cx w)
    s!"the binding start (setup(a), the {L} line slots, spawn of '{dev}', main) does not check (`checkW`)" ++
  chk (TermScope.allOK w) "the binding start is outside WeakCore's scope (`allOK`)" ++
  chk (sc.1.isEmpty && sc.2.all (·.2.isEmpty))
    "the binding start allocates a refused type or makes a tainted call (`scan`)" ++
  chk (TermScope.drf A) "the binding start's argument type holds a region mode or an index universal" ++
  chk (TermClose.tb 0 A && TermTv.mg A && TermScope.wrapOK A)
    "the binding start's argument type is not closed, or carries a key" ++
  chk (BindRules.bindReservedOK p)
    "a block calls, tail-calls, spawns or takes a code value of 'lineRun', 'lineForever' or 'mkSlot'" ++
  chk (BindRules.noLine A && BindRules.noLine T)
    "the binding start's argument type or its device's argument type holds a line token (`Line[l]`)" ++
  chk ((CoreTerm.devCells T).all devCellOK) "the binding start's device argument hands the device a cell it may not hold" ++
  chk (TermScope.drf (bindLineTy L)) "the binding start's line type holds a region mode or an index universal" ++
  chk (TermClose.tb 0 (bindLineTy L) && TermTv.mg (bindLineTy L) && TermScope.wrapOK (bindLineTy L))
    "the binding start's line type is not closed, or carries a key" ++
  chk (boardNoWin A) "the binding start's argument type holds a window, a shared window or a shared register" ++
  chk (boardDevPkgOK A)
    "the binding start's argument type is not a list of device packages (each `exists d.` holds exactly one `Dev[d]` and uses `d` only as the whole index of its handles; no `Bus[d]`)"

/-- **A binding start's checks with window packages** (WeakCore's `TermStartLP.BoardOKLP p bl nFn F
S`, `bl` as for `bindChecks`): `bindChecks`' list with its window refusal of the start argument
(`noWinArg`) replaced by the window start's two fields, `pkg` (`boardPkgArgOK nFn A`: a window-free
non-PCI part beside exactly `pkgTy nFn`) and `pkgDev` (`boardNoWin T`: no window in the device's
argument type), in the same place; `Scc/FrontendBoardEq.lean`: `boardOKLP_of_bindChecksP`. The
shape part `TermStartD.DevPkgOK A` is kept (every `pkgTy k` passes it). -/
def bindChecksP (p : Prog) (dev : String) (T A : Ty) (nFn L F S : Nat) : List String :=
  let pl := bindProgL p F S
  let w := bindTermL dev T (boardMainRet pl) L F S
  let cx := bindCxL A L
  let err (r : M Unit) (m : String) : List String := match r with
    | .ok () => []
    | .error x => [s!"{m}: {x}"]
  let chk (ok : Bool) (m : String) : List String := if ok then [] else [m]
  let sc := scan annNew (progTgts pl) [] w
  err (checkProg pl) "a binding start's program (with the six routines of handler binding) does not check as a whole" ++
  chk (TermScope.ProgScopeOKW pl) "a binding start's program is outside WeakCore's scope (`ProgScopeOKW`)" ++
  chk (((pl.find? (·.name == dev)).map (·.kind == .device)).getD false)
    s!"the binding start's device '{dev}' is not a device declaration" ++
  err (check pl cx w) s!"the binding start (setup(a), the {L} line slots, spawn of '{dev}', main) does not check" ++
  err (TermScope.checkW pl cx w)
    s!"the binding start (setup(a), the {L} line slots, spawn of '{dev}', main) does not check (`checkW`)" ++
  chk (TermScope.allOK w) "the binding start is outside WeakCore's scope (`allOK`)" ++
  chk (sc.1.isEmpty && sc.2.all (·.2.isEmpty))
    "the binding start allocates a refused type or makes a tainted call (`scan`)" ++
  chk (TermScope.drf A) "the binding start's argument type holds a region mode or an index universal" ++
  chk (TermClose.tb 0 A && TermTv.mg A && TermScope.wrapOK A)
    "the binding start's argument type is not closed, or carries a key" ++
  chk (BindRules.bindReservedOK p)
    "a block calls, tail-calls, spawns or takes a code value of 'lineRun', 'lineForever' or 'mkSlot'" ++
  chk (BindRules.noLine A && BindRules.noLine T)
    "the binding start's argument type or its device's argument type holds a line token (`Line[l]`)" ++
  chk ((CoreTerm.devCells T).all devCellOK) "the binding start's device argument hands the device a cell it may not hold" ++
  chk (TermScope.drf (bindLineTy L)) "the binding start's line type holds a region mode or an index universal" ++
  chk (TermClose.tb 0 (bindLineTy L) && TermTv.mg (bindLineTy L) && TermScope.wrapOK (bindLineTy L))
    "the binding start's line type is not closed, or carries a key" ++
  chk (boardPkgArgOK nFn A)
    s!"the window start's argument type is not a window-free part beside exactly the packages of {nFn} function(s)" ++
  chk (boardNoWin T) "the window start's device argument type holds a window, a shared window or a shared register" ++
  chk (boardDevPkgOK A)
    "the binding start's argument type is not a list of device packages (each `exists d.` holds exactly one `Dev[d]` and uses `d` only as the whole index of its handles; no `Bus[d]`)"

/-- The six routines of handler binding (`BindDecls.bindDecls`' declarations, in order). -/
def bindNames : List String := ["nop", "mkDefault", "mkSlot", "rebind", "lineRun", "lineForever"]

/-- The six routines' names (`bindNames`), which a binding start's program supplies:
a user block may not have one of them, and no compiled block may reach one but `rebind` (which
the lowering calls as a kernel routine). -/
def bindDiags (src : String) (p : Prog) : List Diag :=
  (p.filter (bindNames.contains ·.name)).map (fun d =>
    diagAt src d.name [] s!"a block may not be named '{d.name}': the binding start supplies it") ++
  p.flatMap fun d =>
    if d.kind == .device then [] else
    ((reachedE d.body).filter fun f => f != "rebind" && bindNames.contains f).eraseDups.map fun f =>
      diagAt src d.name [] s!"'{f}' is a routine of the binding start, which scc does not compile; only 'rebind' may be called (in '{d.name}')"

/-- **No block named `rebind`** in any program: the lowering calls handler binding's kernel routine
for a call of `rebind` that names no block (`Scc.Lower.Term`), and lays out the call as a device
operation (`Scc.Lower.DevMem`). A binding start reports it through `bindDiags`. -/
def rebindNameDiags (src : String) (p : Prog) : List Diag :=
  (p.filter (·.name == "rebind")).map fun d =>
    diagAt src d.name [] "a block may not be named 'rebind': it is handler binding's kernel routine"

/-- **A device start's diagnostics** (`EntryArg.board`), on the whole program `p`: exactly one
`device` declaration, `setup` without type or index parameters, and `boardChecks`. Empty unless
`e` is a device start. -/
def boardDiags (src : String) (p : Prog) (e : Entry) : List Diag :=
  if e.arg != .board then [] else
  match p.filter (·.kind == .device), p.find? (·.name == "setup") with
  | [dv], some s =>
      let tps := if s.tparams.isEmpty && s.idx.isEmpty then [] else
        ["a device start's block 'setup' may not have type or index parameters"]
      let cs := match e.lines with
        | some (L, F, S) => match boardPkgCount s.argTy with
          -- function packages in the start argument: the binding start with window packages
          | some k => bindChecksP p dv.name dv.argTy s.argTy k L F S
          | none => bindChecks p dv.name dv.argTy s.argTy L F S
        | none => boardChecks p dv.name dv.argTy s.argTy
      (tps ++ cs).map fun m => diagAt src "setup" [] m
  | [], _ => [diagAt src "main" [] "a device start needs a device declaration"]
  | dvs@(_ :: _ :: _), _ =>
      [diagAt src "main" [] s!"a device start needs exactly one device declaration (found {dvs.length}: {", ".intercalate (dvs.map (·.name))})"]
  | _, none => [diagAt src "main" [] "a device start needs a block 'setup'"]

/-- The stack-pointer no-escape check: a no-op on the fragment (see the module
docstring), kept as the place where the check goes. -/
def stackNoEscape (_p : Prog) : List Diag := []

/-! ## Mixed units do not race (provisional `regionHomog`) -/

/-- The cell types behind the shared (`pub`) references anywhere in `t`; for
a buffer, its element type. -/
def sharedCells : Ty → List Ty
  | .ptr μ u | .ptrOpt μ u | .loc μ u =>
      (if μ == .pub then [elem u] else []) ++ sharedCells u
  | .prod a b | .sum a b | .code a b _ => sharedCells a ++ sharedCells b
  | .array _ u => sharedCells u
  | .mu t | .iall t | .iex t | .tex _ t | .refine t _ => sharedCells t
  | _ => []
where
  elem : Ty → Ty
    | .array _ u => u
    | .refine t _ => elem t
    | t => t

/-- Does a value of type `t` hold a wide sum inline (a 16-byte single-copy-atomic unit, which
the lowering has no access for yet)? -/
def inlineWide : Ty → Bool
  | t@(.sum _ _) => t.tier == .wide
  | .prod a b => inlineWide a || inlineWide b
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => inlineWide t
  | _ => false

/-- `some u` if a shared cell type `u` in `t` holds a mixed unit inline
(`Scc.Obj.inlineMixed`) or a wide sum (`inlineWide`). -/
def homogBad (t : Ty) : Option Ty := (sharedCells t).find? fun u => Obj.inlineMixed u || inlineWide u

def homogMsg (u : Ty) : String :=
  if inlineWide u then
    s!"the shared cell type `{Syntax.showType u}` holds a wide sum inline, which is not supported: " ++
      "a 16-byte single-copy-atomic access is not lowered yet"
  else
  s!"the shared cell type `{Syntax.showType u}` holds a locative inline, which is not supported: " ++
    "its base and offset words live in different regions and a racing access could tear them"

/-- The `regionHomog` diagnostics of a block body: every binding's type in the
checker's context, at the first place it is found. -/
partial def homogE (p : Prog) (src fn : String) (cx : Option Cx) (e : Expr) : List Diag :=
  let kids : List Expr := match e with
    | .let_ _ _ k | .split _ _ _ k | .unpack _ _ _ k | .unpackT _ _ _ k => [k]
    | .ifeq _ _ y n | .iflt _ _ _ y n | .ifnull _ y _ n
    | .cas _ _ _ _ _ _ y n | .case _ _ y _ n => [y, n]
    | _ => []
  let here := match cx with
    | some c => c.vars.filterMap fun (x, t, _) =>
        (homogBad t).map fun u => diagAt src fn (bindPats x) s!"{homogMsg u} (in '{fn}', binding '{x}')"
    | none => []
  match here with
  | d :: _ => [d]
  | [] => (kids.zipIdx.flatMap fun (k, i) => homogE p src fn (Scope.nth p cx e i) k).take 1

/-- Provisional `regionHomog`: a mixed unit (in the
fragment: a locative) may live in a frame, an argument or an own cell, but not
inline in a shared cell, where a racing reader could pair the base of one
write with the offset of another.  Checked on every signature and every
binding's type.  To be removed when WeakCore's checker has the rule. -/
def regionHomog (src : String) (p : Prog) (blocks : List Decl := p) : List Diag :=
  let ext := externs p
  blocks.flatMap fun d =>
    let sig := match homogBad d.argTy <|> homogBad d.retTy with
      | some u => [diagAt src d.name [] s!"{homogMsg u} (in the signature of '{d.name}')"]
      | none => []
    if d.kind == .device then [] else
    if ext.any (·.1 == d.name) || !sig.isEmpty then sig
    else homogE p src d.name (some (Scope.start d)) d.body

/-- The `devBad` diagnostics of a block body: every binding's type in the checker's context, at
the first place it is found (as `homogE`). -/
partial def devE (p : Prog) (src fn : String) (cx : Option Cx) (e : Expr) : List Diag :=
  let kids : List Expr := match e with
    | .let_ _ _ k | .split _ _ _ k | .unpack _ _ _ k | .unpackT _ _ _ k => [k]
    | .ifeq _ _ y n | .iflt _ _ _ y n | .ifnull _ y _ n
    | .cas _ _ _ _ _ _ y n | .case _ _ y _ n => [y, n]
    | _ => []
  let here := match cx with
    | some c => c.vars.filterMap fun (x, t, _) =>
        (devBad t).map fun m => diagAt src fn (bindPats x) s!"{m} is not in the accepted fragment (in '{fn}', binding '{x}')"
    | none => []
  match here with
  | d :: _ => [d]
  | [] => (kids.zipIdx.flatMap fun (k, i) => devE p src fn (Scope.nth p cx e i) k).take 1

/-- Device handles in binding types (`devBad`, beyond the signatures and the types operations
name, which `acceptDiags` checks): on every compiled block (`blocks`, by default every block of
`p`; a binding start's checks follow the user's blocks in `progL p F S`, `ofProg`). -/
def devBindDiags (src : String) (p : Prog) (blocks : List Decl := p) : List Diag :=
  let ext := externs p
  blocks.flatMap fun d =>
    if d.kind == .device || ext.any (·.1 == d.name) then [] else
    devE p src d.name (some (Scope.start d)) d.body

/-- The `sumBad` diagnostics of a block body: every binding's type in the checker's context, at
the first place it is found (as `devE`). -/
partial def sumE (p : Prog) (src fn : String) (cx : Option Cx) (e : Expr) : List Diag :=
  let kids : List Expr := match e with
    | .let_ _ _ k | .split _ _ _ k | .unpack _ _ _ k | .unpackT _ _ _ k => [k]
    | .ifeq _ _ y n | .iflt _ _ _ y n | .ifnull _ y _ n
    | .cas _ _ _ _ _ _ y n | .case _ _ y _ n => [y, n]
    | _ => []
  let here := match cx with
    | some c => c.vars.filterMap fun (x, t, _) =>
        (sumBad t).map fun m => diagAt src fn (bindPats x) s!"{m} is not in the accepted fragment (in '{fn}', binding '{x}')"
    | none => []
  match here with
  | d :: _ => [d]
  | [] => (kids.zipIdx.flatMap fun (k, i) => sumE p src fn (Scope.nth p cx e i) k).take 1

/-- Sums with no layout in binding types (`sumBad`, beyond the signatures and the types
operations name, which `acceptDiags` checks with `tyBad`): on every compiled block. -/
def sumBindDiags (src : String) (p : Prog) : List Diag :=
  let ext := externs p
  p.flatMap fun d =>
    if d.kind == .device || ext.any (·.1 == d.name) then [] else
    sumE p src d.name (some (Scope.start d)) d.body

/-! ## `Int` addition sites -/

/-- An `Int` addition.  Every site keeps its overflow check; `boundable`
records whether index facts bound the sum (a candidate for elision once
WeakCore proves that index-typed variables hold their index values). -/
structure AddSite where
  fn : String
  x : String
  a : At
  b : At
  boundable : Bool
  line : Nat
  col : Nat
  deriving Repr

/-- The linear form of an `Int` operand, under the checker's context. -/
def atLin (cx : Cx) : At → Option Lin
  | .lit n => some (Lin.ofConst n)
  | .var x => do
      let (_, t, _) ← cx.vars.find? (·.1 == x)
      let rec intIdx : Ty → Option Idx
        | .intS i => some i
        | .refine t _ => intIdx t
        | _ => none
      cx.norm (← intIdx t)
  | .unit => none

/-- Array lengths visible in a type without crossing a binder. -/
partial def arrayLens : Ty → List Idx
  | .array i t => if words t == some 1 then [i] else []
  | .ptr _ t | .loc _ t | .refine t _ => arrayLens t
  | .prod a b => arrayLens a ++ arrayLens b
  | _ => []

/-- Is `a + b` bounded by an array length in scope (by index facts)? -/
def addBounded (cx : Cx) (a b : At) : Bool :=
  match atLin cx a, atLin cx b with
  | some la, some lb =>
      let s := Lin.add la lb
      cx.vars.any fun (_, t, _) =>
        (arrayLens t).any fun L => match cx.norm L with
          | some l => Lin.leB s l
          | none => false
  | _, _ => false

/-- The `Int` additions of a block, following the checker's context. -/
partial def addSitesE (p : Prog) (src fn : String) (cx : Option Cx) (e : Expr) : List AddSite :=
  let kids : List Expr := match e with
    | .let_ _ _ k | .split _ _ _ k | .unpack _ _ _ k | .unpackT _ _ _ k => [k]
    | .ifeq _ _ y n | .iflt _ _ _ y n | .ifnull _ y _ n
    | .cas _ _ _ _ _ _ y n | .case _ _ y _ n => [y, n]
    | _ => []
  let here := match e with
    | .let_ x (.add a b) _ =>
        let ok := match cx with | some c => addBounded c a b | none => false
        let (l, c) := locate src fn (bindPats x)
        [{ fn, x, a, b, boundable := ok, line := l, col := c }]
    | _ => []
  here ++ (kids.zipIdx.flatMap fun (k, i) => addSitesE p src fn (Scope.nth p cx e i) k)

/-- All `Int` addition sites of the compiled blocks. -/
def addSites (src : String) (p : Prog) (blocks : List Decl := p) : List AddSite :=
  let ext := externs p
  blocks.flatMap fun d =>
    if ext.any (·.1 == d.name) then []
    else addSitesE p src d.name (some (Scope.start d)) d.body

def showAt : At → String
  | .var x => x | .lit n => toString n | .unit => "()"

def AddSite.render (file : String) (s : AddSite) : String :=
  s!"{file}:{s.line}:{s.col}: checked `+` ({if s.boundable then "boundable by index facts" else "unbounded"}): " ++
    s!"{s.x} = {showAt s.a} + {showAt s.b} in '{s.fn}'"

/-! ## The whole frontend -/

/-- A program that passed the frontend. -/
structure Checked where
  prog : Prog
  entry : Entry
  externs : List (String × Extern)
  adds : List AddSite
  /-- The `device` declarations of the source (not in `prog`: not compiled). -/
  devices : List String := []
  /-- Warnings (`deviceWarnings`). -/
  warnings : List Diag := []

/-- Type-check a parsed program and check the fragment and the entry point.  Errors: all
diagnostics.  `src` is only the text the diagnostics are placed in (`diagAt`): the `.w` source,
or the core text of an elaborated `.u` (`Scc.UFront`).  The program checked is the whole of `p`;
the program compiled (`Checked.prog`) leaves out its `device` declarations (see "Device
declarations"), which no compiled block reaches. -/
def ofProg (src : String) (p : Prog) : Except (List Diag) Checked := do
  -- A binding start (`Entry.lines`) is checked as WeakCore's `progL p F S`: the user's blocks with
  -- the six routines of handler binding (`bindProgL`); its shape is read off `main`'s type alone.
  let lines := ((entryOf src (p.filter (·.kind != .device)) !(deviceDecls p).isEmpty).toOption.bind (·.lines))
  if lines.isSome then
    let bs := bindDiags src p
    if !bs.isEmpty then throw bs
  else
    let rs := rebindNameDiags src p
    if !rs.isEmpty then throw rs
  let pc := match lines with
    | some (_, F, S) => bindProgL p F S
    | none => p
  (typecheck src pc).mapError ([·])
  let ds := acceptDiags src p ++ modelDiags src p ++ deviceDiags src p ++ stackNoEscape p
  if !ds.isEmpty then throw ds
  -- (the checker's contexts follow `pc`, where `rebind` is a block; the blocks checked are the program's own)
  let hs := regionHomog src pc p
  if !hs.isEmpty then throw hs
  let vs := devBindDiags src pc p
  if !vs.isEmpty then throw vs
  let ss := sumBindDiags src p
  if !ss.isEmpty then throw ss
  let cp := p.filter (·.kind != .device)
  let entry ← (entryOf src cp (!(deviceDecls p).isEmpty)).mapError ([·])
  let bs := boardDiags src p entry
  if !bs.isEmpty then throw bs
  pure { prog := cp, entry, externs := externs cp, adds := addSites src (pc.filter (·.kind != .device)) cp,
         devices := deviceDecls p,
         warnings := deviceWarnings src p }

/-- Parse, type-check, and check the fragment.  Errors: all diagnostics.  The program checked is
the whole source; the program compiled (`Checked.prog`) leaves out its `device` declarations
(see "Device declarations"), which no compiled block reaches. -/
def run (src : String) : Except (List Diag) Checked := do
  let p ← (parse src).mapError ([·])
  ofProg src p

end Scc.Frontend
