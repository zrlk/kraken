/-
# USyntax — the UnElab parser (`.u`, `.i`) and the `--print-elab` printer

Types, kinds, protocols and index terms are read by `Syntax`'s
own parsers (`pTy`, `pProto`, `pProto2`, `pKind`, `pIdx`), against the checker's context as `Syntax` follows it
(`Sc`, `Scope.nth`).  The operation table is a copy of `Syntax.pOp` with every atom position read as an operand
(UnElab's *surface syntax* may copy from `Syntax.lean` and drift; its
meaning stays the elaboration `UnElab.elabT`, judged by the core checker).

Operands.  `ARG ::= atom | "(" op ")" | tuple` is the operand of a keyword operation; `TARG ::= ARG | call` the
operand of a term form (`ret`, `if`, `case`, …) or of a binary operator; `ITEM ::= ARG | op` a call argument or
tuple component.  Whitespace is never
significant.  The parser elaborates as it reads: it threads the elaborator's counter (`ES.k`) and steps the
checker's context after every nested operation exactly as the elaborated `let «%k» = …` would, so index names in
types written inside code resolve as the checker's de Bruijn indices.  A type written *before*
the operands of its operation (`inl[τ] a`, `newBuf[τ] n`, `f[τ](a)`, `spawn f[τ] a`) is read again after them, in
the context the elaborated head is checked in.

Positions.  The lexer (a copy of `Syntax.lex`) also records every token's end; the parser records a span table:
(block, path of the core node in the elaborated body) ↦ source span, for diagnostics and `--print-elab`.

Nothing here is trusted: the elaborated program is judged by `checkProg`.

The follow-up on d0cc3e02: hexadecimal/binary/`_` literals in the lexer; shadowing of value names by renaming to a
fresh `x'n` before `elabT` (index names are not renamed: rebinding one is refused); file-local `const NAME = N`;
`store b[i] v` as `store (b[i]) v`; `let y = x * N` by doubling through named fresh lets.  The parser still never
writes a `%` name, so hygiene by reservation (`UHygiene`) is unchanged.

The devNew operations: `devNew[τ] a`, `mmioReadD[d, w, acc, mo] a`, `mmioWriteD[d, w, acc, mo] a` and
`regAtD[k of Blk[d, …]] a`, the four operations of `Syntax.pOp` this table lacked; the bracket (a type or an index
term) is read again after the operand, as `new`'s type.

Modules M0 + M1: the unit mode.  The loader (`SceFront.elaborateUnit`) parses each
`.i`/`.u` file of a unit with `parseFileM` and a `ModCtx` (`USt.mods`): a header `interface N` / `module N
implements I, …`, then `import J, …` and `from J import x, …`; qualified names `J.y` are fused into one token;
index aliases `N{i}` are rewritten to the hidden type `N»`; every block name is mapped to its core name.  With
`mods = none` (every entry point that existed before) none of this runs.

Window syntax (drop 1, folded into `Syntax`): types are read by `Syntax`'s parsers, which take `Win[…]`,
`SWin[…]` and `SReg[…]` only where `[` follows (otherwise the word reads as before), and the nine window
operations (`Syntax.winOpNames`) are in the operation table, in the form `name[every index] a` (the bracket is read
again after the operand, as `devMap`'s), taken only where the name is followed by a window bracket that reads
(`Syntax.winAhead`): the nine names are not keywords, and every source that read before reads as before.
-/
import WeakCore.Syntax
import WeakCore.UnElab
open CoreLang CoreTerm Syntax UnElab

namespace USyntax

/-! ## Tokens with end positions (a copy of `Syntax.lexAux`) -/

/-! Number literals: `DEC ::= digit (digit | "_" digit)*`, `HEX ::= 0x hex (hex | "_" hex)*`,
`BIN ::= 0b bit (bit | "_" bit)*`.  A decimal followed by a letter lexes as before (`parity … of 2k`). -/

def isHexDigitU (c : Char) : Bool :=
  c.isDigit || (c.val ≥ 97 && c.val ≤ 102) || (c.val ≥ 65 && c.val ≤ 70)
def isBinDigitU (c : Char) : Bool := c == '0' || c == '1'
def digitValU (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if c.val ≥ 97 then c.toNat - 87 else c.toNat - 55
/-- The value of digits `cs` in `base`, `_` skipped. -/
def numValU (base : Nat) (cs : List Char) : Nat :=
  cs.foldl (fun n c => if c == '_' then n else n * base + digitValU c) 0
def msgHexDigits : String := "0x needs hexadecimal digits: 0x6745_2301"
def msgBinDigits : String := "0b needs binary digits: 0b1010"
def msgNotDigit (c : Char) (what : String) : String := s!"'{c}' is not a {what} digit"
def msgUnderscoreNum : String := "'_' in a number goes between two digits"

partial def ulexAux (cs : Array Char) (i line col : Nat) (acc : Array Tok) (ends : Array (Nat × Nat)) :
    Except Err (Array Tok × Array (Nat × Nat)) :=
  if h : i < cs.size then
    let c := cs[i]
    let nxt := cs[i + 1]?
    if c == '\n' then ulexAux cs (i + 1) (line + 1) 1 acc ends
    else if c == ' ' || c == '\t' || c == '\r' then ulexAux cs (i + 1) line (col + 1) acc ends
    else if c == '-' && nxt == some '-' then
      let rec skip (j : Nat) : Nat := if j < cs.size && cs[j]! != '\n' then skip (j + 1) else j
      let j := skip i
      ulexAux cs j line (col + (j - i)) acc ends
    else if c == '«' then
      let rec close (j : Nat) : Nat := if j < cs.size && cs[j]! != '»' then close (j + 1) else j
      let j := close (i + 1)
      if j ≥ cs.size then .error ⟨line, col, "unterminated «"⟩
      else
        let s := String.ofList (cs.extract (i + 1) j).toList
        let w := j + 1 - i
        ulexAux cs (j + 1) line (col + w) (acc.push ⟨.qid s, line, col⟩) (ends.push (line, col + w))
    else if c == '0' && (nxt == some 'x' || nxt == some 'X' || nxt == some 'b' || nxt == some 'B') then
      -- `0x…` / `0b…`: a based literal; no digit after the prefix, a trailing `_`, or an
      -- identifier character right after the digits is an error
      let hex := nxt == some 'x' || nxt == some 'X'
      let ok : Char → Bool := if hex then isHexDigitU else isBinDigitU
      let what := if hex then "hexadecimal" else "binary"
      let rec based (j : Nat) : Nat :=
        if j < cs.size && ok cs[j]! then based (j + 1)
        else if j + 1 < cs.size && cs[j]! == '_' && ok cs[j + 1]! then based (j + 2) else j
      let j0 := i + 2
      let j := based j0
      if cs[j0]? == some '_' then .error ⟨line, col, msgUnderscoreNum⟩
      else if j == j0 then .error ⟨line, col, if hex then msgHexDigits else msgBinDigits⟩
      else if j < cs.size && isIdChar cs[j]! then
        if cs[j]! == '_' then .error ⟨line, col, msgUnderscoreNum⟩
        else .error ⟨line, col + (j - i), msgNotDigit cs[j]! what⟩
      else
        let n := numValU (if hex then 16 else 2) (cs.extract j0 j).toList
        ulexAux cs j line (col + (j - i)) (acc.push ⟨.num n, line, col⟩) (ends.push (line, col + (j - i)))
    else if c.isDigit then
      -- `_` is part of a decimal only between two digits
      let rec digits (j : Nat) : Nat :=
        if j < cs.size && cs[j]!.isDigit then digits (j + 1)
        else if j + 1 < cs.size && cs[j]! == '_' && cs[j + 1]!.isDigit then digits (j + 2) else j
      let j := digits i
      let n := (String.ofList ((cs.extract i j).toList.filter (· != '_'))).toNat!
      ulexAux cs j line (col + (j - i)) (acc.push ⟨.num n, line, col⟩) (ends.push (line, col + (j - i)))
    else if isIdStart c then
      let rec word (j : Nat) : Nat := if j < cs.size && isIdChar cs[j]! then word (j + 1) else j
      let j := word i
      let s := String.ofList (cs.extract i j).toList
      let (s, j) := if s == "Ptr" && cs[j]? == some '?' then ("Ptr?", j + 1) else (s, j)
      let s := if s == "μ" then "mu" else s
      ulexAux cs j line (col + (j - i)) (acc.push ⟨.id s, line, col⟩) (ends.push (line, col + (j - i)))
    else match uniSym c with
      | some t => ulexAux cs (i + 1) line (col + 1) (acc.push ⟨t, line, col⟩) (ends.push (line, col + 1))
      | none =>
        let two := String.ofList [c, nxt.getD ' ']
        if syms2.contains two then
          ulexAux cs (i + 2) line (col + 2) (acc.push ⟨.sym two, line, col⟩) (ends.push (line, col + 2))
        else if syms1.contains c then
          ulexAux cs (i + 1) line (col + 1) (acc.push ⟨.sym c.toString, line, col⟩) (ends.push (line, col + 1))
        else .error ⟨line, col, s!"unexpected character '{c}'"⟩
  else .ok (acc.push ⟨.eof, line, col⟩, ends.push (line, col))

def ulex (s : String) : Except Err (Array Tok × Array (Nat × Nat)) := ulexAux s.toList.toArray 0 1 1 #[] #[]

/-! ## The parser state -/

/-- A source span of a core node: `path` is the node's position in the elaborated body (`Scope` child indices,
from the root), `what` its binder (`x`, `%3`) or its head form (`if`, `ret`, `split`, …). -/
structure Span where
  block : String
  path  : List Nat
  line  : Nat
  col   : Nat
  eline : Nat
  ecol  : Nat
  what  : String
  deriving Repr, Inhabited, BEq

/-- A value binder in the source: its token, and the core path of the node whose checker context (before that
node) first has it bound (for tooltips, `DocU`). -/
structure Bind where
  block : String
  name  : String
  line  : Nat
  col   : Nat
  ctx   : List Nat
  deriving Repr, Inhabited, BEq

/-- A token whose core name differs from its text (`tok`), or (`tok = false`) a
generated binder with a description: `UDiag` shows `src` for `core` in messages, `DocU` looks `core` up. -/
structure RenAt where
  line : Nat
  col  : Nat
  src  : String
  core : String
  tok  : Bool := true
  deriving Repr, Inhabited, BEq

/-- (modules) The unit-mode context of the file being parsed, made by the loader.
`none` in `USt.mods` is legacy mode, in which nothing of the unit mode applies. -/
structure ModCtx where
  /-- the file's own interface or module name -/
  self   : String
  /-- an interface file: a `def` may have a body; no `scenario`, `live` or `private` -/
  isI    : Bool
  /-- every visible block spelling (`x`, `J.x`) with its core name (§5.1) -/
  blocks : List (String × String) := []
  /-- this file's own blocks: short name ↦ core name (§5.3, §6) -/
  own    : List (String × String) := []
  /-- (filled while parsing) each own block's core name and the position of its name token -/
  sites  : List (String × Nat × Nat) := []
  deriving Repr, Inhabited

structure USt where
  ends  : Array (Nat × Nat) := #[]
  block : String := ""
  spans : Array Span := #[]
  binds : Array Bind := #[]
  /-- The file's constants: name, value, line. -/
  consts : List (String × Nat × Nat) := []
  /-- The names `freshName` has made. -/
  fresh : List String := []
  /-- Renamed tokens and generated binders. -/
  renAt : Array RenAt := #[]
  /-- The core nodes a desugaring made: (block, path from the root). -/
  gen : Array (String × List Nat) := #[]
  /-- The unit-mode context; `none` in legacy mode. -/
  mods : Option ModCtx := none
  deriving Inhabited

abbrev UP := StateT USt Syntax.P

instance {γ : Type} : Inhabited (UP γ) := ⟨fun _ => default⟩

def liftP {γ : Type} (x : Syntax.P γ) : UP γ := StateT.lift x
def failU {γ : Type} (msg : String) : UP γ := liftP (failP msg)
def tokPos : UP Nat := liftP (get : Syntax.P Nat)
def setPos (n : Nat) : UP Unit := liftP (set n : Syntax.P Unit)
def curU : UP Tok := liftP cur
def bumpU : UP Unit := liftP bump
def isSymU (s : String) : UP Bool := liftP (isSym s)
def isKwU (s : String) : UP Bool := liftP (isKw s)
def eatSymU (s : String) : UP Bool := liftP (eatSym s)
def eatKwU (s : String) : UP Bool := liftP (eatKw s)
def expectSymU (s : String) : UP Unit := liftP (expectSym s)
def expectKwU (s : String) : UP Unit := liftP (expectKw s)

/-- A value name bound on this path: its source name, its core name, and whether that
binding also names an index (`nameI`, `mod`, `&`, `iflt … as`). -/
structure RenE where
  src  : String
  core : String
  idx  : Bool := false

/-- The elaborator's state at a point of the source: the checker's scope, the next temporary, and the path of
the next core node (reversed). -/
structure ES where
  sc   : Sc
  k    : Nat := 0
  path : List Nat := []
  /-- The value names bound on this path, innermost first. -/
  ren  : List RenE := []

/-- After a core `let x = op`, continuing with counter `k'`. -/
def ES.stepLet (env : Env) (es : ES) (x : String) (op : Op) (k' : Nat) : ES :=
  { es with sc := es.sc.step env.lib (.let_ x op Scope.hole) 0 (afterOp · x op), k := k', path := 0 :: es.path }

/-- Into subterm `i` of the core head `hd`, with the syntactic fallback `syn`. -/
def ES.into (env : Env) (es : ES) (hd : Expr) (i : Nat) (syn : Sc → Sc) : ES :=
  { es with sc := es.sc.step env.lib hd i syn, path := i :: es.path }

/-- Record the span of the core node at `es.path`, from token `i0` to the current position. -/
def recSpan (es : ES) (what : String) (i0 : Nat) : UP Unit := do
  let i1 ← tokPos
  let ts ← liftP (read : Syntax.P (Array Tok))
  let st ← get
  let t0 := ts[i0]?.getD default
  let (el, ec) := st.ends[i1 - 1]?.getD (t0.line, t0.col)
  let sp : Span :=
    { block := st.block, path := es.path.reverse, line := t0.line, col := t0.col, eline := el, ecol := ec, what }
  set { st with spans := st.spans.push sp }

/-- Record the binder `x` written at token `ti`, bound in the context before the node at `ctx` (reversed). -/
def recBind (x : String) (ti : Nat) (ctx : List Nat) : UP Unit := do
  if x == "_" || UnElab.reserved x then return
  let ts ← liftP (read : Syntax.P (Array Tok))
  let t := ts[ti]?.getD default
  modify fun st => { st with binds := st.binds.push { block := st.block, name := x, line := t.line, col := t.col,
                                                      ctx := ctx.reverse } }

/-- The current token's name (`""` if it is not a name). -/
def curName : UP String := do
  match (← curU).tk with
  | .id x => pure x
  | _ => pure ""

/-- The identifiers of the tokens `i0 … i1 - 1` (a pattern's or binder list's names), with their token indices. -/
def idsIn (i0 i1 : Nat) : UP (List (String × Nat)) := do
  let ts ← liftP (read : Syntax.P (Array Tok))
  pure ((List.range (i1 - i0)).filterMap fun j =>
    match ts[i0 + j]? with
    | some t => (match t.tk with | .id x => some (x, i0 + j) | _ => none)
    | none => none)

/-! ## Names -/

def msgReserved : String :=
  "names beginning with '%' are the elaborator's temporaries («%0», «%1», …); they cannot be written in UnElab"
def msgUnderscore : String :=
  "'_' is not a variable (only `let _ = …` and patterns discard a value)"
def msgParen : String :=
  "an operation used as the operand of another operation must be parenthesised: load acq (fld 0 m), store rel c (f(x))"
def msgParenT : String :=
  "an operation used as the operand of a term form must be parenthesised: ret (x + 1), if (x + 1) = y"
def msgChain : String :=
  "binary operators take one level: write (x + y) + z, not x + y + z"
def msgJoin : String :=
  "a branching form (if, case, parity, ifnull, cas, casp) ends a term: `let x = if …` is refused (no join points)"

/-! ### Messages and helpers (shadowing, constants, `*` by a number) -/

def msgIdxRebind (x : String) : String :=
  s!"'{x}' is already bound here, and a binding of it names an index (nameI, mod, &, iflt … as): an index name cannot be rebound; choose a new name"
def msgPatTwice (x : String) : String := s!"'{x}' is bound twice in this pattern"
def msgConstName : String := "a constant's name is a plain name, not a keyword or «…»: const ST = 688"
def msgConstTwice (x : String) (l : Nat) : String :=
  s!"'{x}' is already declared in this file (line {l}): a constant's name must be new"
def msgConstType (x : String) : String := s!"'{x}' already names a type or protocol: a constant's name must be new"
def msgConstBlock (x : String) : String :=
  s!"'{x}' names a code block (in this file or an import): a constant's name must be new"
def msgConstBound (x : String) (l : Nat) : String := s!"'{x}' is a constant (line {l}); it cannot be bound"
def msgConstVar (x : String) (l : Nat) : String :=
  s!"'{x}' is already a variable in this file (line {l}); a constant's name must be new"
def msgConstVal : String := "a constant's value is a number or an earlier constant: const ST = 688"
def msgConstItem (x : String) (l : Nat) : String :=
  s!"'{x}' is a constant (line {l}); a type, protocol or block cannot have its name"
def msgMulLit : String :=
  "`*` needs a number (or a constant) on one side: x * 4 (there is no multiplication of two variables)"
def msgMulLet : String := "`*` by a number is a whole let: write let y = x * 4, then use y"

/-- A fresh value name `base'n` (n = 1, 2, …): not a token of this file, not a block of `env.lib`, not
made before.  Never reserved (`base` is a user name or `mul`), and a valid name (`'` is an identifier character). -/
def freshName (env : Env) (base : String) : UP String := do
  let ts ← liftP (read : Syntax.P (Array Tok))
  let st ← get
  let taken (x : String) : Bool :=
    st.fresh.contains x || env.lib.any (·.name == x) ||
      ts.any fun t => match t.tk with | .id y => y == x | .qid y => y == x | _ => false
  let rec go (n fuel : Nat) : String :=
    match fuel with
    | 0 => base ++ "'" ++ toString n
    | f + 1 => if taken (base ++ "'" ++ toString n) then go (n + 1) f else base ++ "'" ++ toString n
  let x := go 1 (ts.size + st.fresh.length + env.lib.length + 1)
  set { st with fresh := x :: st.fresh }
  pure x

/-- Every whole-word occurrence (a maximal run of identifier characters) of a generated
core name in `m` is replaced by its source name, or a generated temporary by its description.  The identity when
nothing was renamed.  Used by `UDiag` for parse and checker messages. -/
def mapBack (ren : Array RenAt) (m : String) : String :=
  if ren.isEmpty then m else
  -- the first entry for a core name wins; every generated name is unique (`freshName`), so at most one entry
  -- (a renamed token, or one generated temporary's description) has it as `core` with a meaning to show
  let flush (w : String) : String :=
    if w.isEmpty then w else match ren.find? (·.core == w) with
      | some e => e.src
      | none => w
  let (acc, w) := m.toList.foldl (fun (acc, w) c =>
      if isIdChar c then (acc, w.push c) else (acc ++ flush w ++ c.toString, "")) ("", "")
  acc ++ flush w

/-- Record that token `ti` (text `src`) stands for the core name `core`. -/
def recRen (ti : Nat) (src core : String) : UP Unit := do
  let ts ← liftP (read : Syntax.P (Array Tok))
  let t := ts[ti]?.getD default
  modify fun st => { st with renAt := st.renAt.push { line := t.line, col := t.col, src, core } }

/-- The message for an unknown block name. -/
def msgUnknownBlock (f : String) (near : List String) : String :=
  s!"unknown block '{f}'" ++ (if near.isEmpty then "" else s!" (visible: {", ".intercalate near})")

/-- The last `.`-separated part of a spelling (`Ring.push` ↦ `push`). -/
def shortOf (s : String) : String := ((s.splitOn ".").getLast?).getD s

/-- (§5.5) A block name written at token `ti`: in unit mode, its core name through the file's table (an
error if it is not visible), recorded for the diagnostics' map-back; in legacy mode, itself. -/
def resolveBlock (f : String) (ti : Nat) : UP String := do
  match (← get).mods with
  | none => pure f
  | some m =>
    match m.blocks.find? (·.1 == f) with
    | some (_, c) =>
        if c != f then recRen ti f c
        pure c
    | none =>
        let near := (m.blocks.filter fun (s, _) => shortOf s == shortOf f).map (·.1)
        setPos ti
        failU (msgUnknownBlock f near)

/-- A binder may not be a constant's name. -/
def noConst (x : String) (ti : Nat) : UP Unit := do
  if let some (_, _, l) := (← get).consts.find? (·.1 == x) then
    setPos ti
    failU (msgConstBound x l)

/-- (rule R3) Bind the source binder `x` (token `ti`) on this path: unchanged if `x` is not bound
on the path; renamed to a fresh `x'n` if every binding of `x` on the path is value-only and this binder is a value
binder (`idx = false`); otherwise refused.  The core name, and the state for what follows the binder. -/
def bindU (env : Env) (es : ES) (x : String) (ti : Nat) (idx : Bool := false) : UP (String × ES) := do
  noConst x ti
  match es.ren.filter (·.src == x) with
  | [] => pure (x, { es with ren := ⟨x, x, idx⟩ :: es.ren })
  | prev =>
    if idx || prev.any (·.idx) then
      setPos ti
      failU (msgIdxRebind x)
    let x' ← freshName env x
    recRen ti x x'
    pure (x', { es with ren := ⟨x, x', false⟩ :: es.ren })

/-- A use of the source name `x` (token `ti`): its innermost binding's core name. -/
def useName (es : ES) (x : String) (ti : Nat) : UP String := do
  match es.ren.find? (·.src == x) with
  | some e =>
    if e.core != x then recRen ti x e.core
    pure e.core
  | none => pure x

/-- Does a `let` with this head bind an index name as well (T Syntax `afterOp`)? -/
def idxHead : Op → Bool
  | .nameI _ | .rem _ _ | .band _ _ => true
  | _ => false

/-- A name: not `_`, not reserved (`«%k»`), not a keyword. -/
def pNameU : Syntax.P String := do
  match (← cur).tk with
  | .id "_" => failP msgUnderscore
  | .qid s => if reserved s then failP msgReserved else bump; pure s
  | _ => pName

def sepByU {γ : Type} (p : UP γ) (sep : String) : UP (List γ) := do
  let x ← p
  let rec more (acc : List γ) (fuel : Nat) : UP (List γ) := do
    match fuel with
    | 0 => pure acc.reverse
    | f + 1 => if ← eatSymU sep then more ((← p) :: acc) f else pure acc.reverse
  more [x] 100000

/-- Read `p` at token position `pos`, then come back. -/
def reparse {γ : Type} (pos : Nat) (p : UP γ) : UP γ := do
  let save ← tokPos
  setPos pos
  let x ← p
  setPos save
  pure x

/-- The keywords that head an operation. -/
def opKeywords : List String :=
  ["inl", "inr", "new", "publish", "intoRgn", "newBuf", "bufInit", "null", "fold", "fld", "load", "store", "fence",
   "mkWord", "mkTicket", "claim", "fetch", "mkWord2", "ldp", "stp", "mkEPair", "pack", "validate", "borrow",
   "endBorrow", "freeze", "xchg", "fnptr", "callc", "nameI", "bits", "bit1", "vmatch", "zero", "cvt", "toInt",
   "asLanes", "fop", "fcmp", "fop1", "lane", "spawn", "spawnI", "isTy", "emit", "current", "exitEv", "setLane", "ldl", "stl", "ldlw",
   "stlw", "park", "unpark", "mmioRead", "mmioWrite", "regAt", "devRecv", "devWrite", "devChoice", "devIrq",
   "devOut", "devWriteE", "busWord", "devNew", "mmioReadD", "mmioWriteD", "regAtD", "devMap", "devUnmap", "counter", "devMapR", "devMapO", "lnNew", "takeBack", "lend", "lnTry", "lendTry"]

def branchKeywords : List String := ["if", "iflt", "case", "parity", "ifnull", "cas", "casp", "let"]

/-- (arrays) Does a token start an operand that `devNew[τ] h` takes as its length?  A number, `(`, a quoted name,
or a word that is not a keyword (so never an `opKeywords` word: those end the operation as today). -/
def startsOperand : Tk → Bool
  | .num _ | .qid _ | .sym "(" => true
  | .id s => !keywords.contains s
  | _ => false

/-- A binary operator next (`+ - mod & [`)? -/
def atBinOp : UP Bool := do
  match (← curU).tk with
  | .sym "+" | .sym "-" | .sym "&" | .sym "[" | .id "mod" => pure true
  | _ => pure false

/-! ## Operations -/

/-- An operation whose operands have been read (and elaborated): its head (atom positions are holes), its
operands, their atoms, and the token where its text starts. -/
structure POp where
  head  : Op
  args  : List UArg
  ats   : List At
  start : Nat

instance : Inhabited POp := ⟨{ head := .atom .unit, args := [], ats := [], start := 0 }⟩

/-- An item read but not yet placed: an atom, an operation, or (`call := true`) an operation that is a call. -/
inductive PItem
  | atom (a : At)
  | op (po : POp) (call : Bool)

instance : Inhabited PItem := ⟨.atom .unit⟩

/-- `A * c` (or `c * A`) read as a whole `let` right-hand side: the other side (unplaced), the
number, and the token where it starts. -/
structure PMul where
  side  : PItem
  c     : Nat
  start : Nat

instance : Inhabited PMul := ⟨{ side := default, c := 0, start := 0 }⟩

/-- Place an item as an operand: an operation becomes `let «%k» = …` (the next temporary). -/
def finish (env : Env) (es : ES) : PItem → UP (UArg × At × ES)
  | .atom a => pure (.at a, a, es)
  | .op po _ => do
      let x := tmp es.k
      recSpan es x po.start
      pure (.op po.head po.args, .var x, es.stepLet env x (setAts po.head po.ats) (es.k + 1))

/-- Components `(a₁, …, aₙ)` (each already placed), as right-nested pairs: the inner pairs become temporaries,
innermost first; the outer pair is returned unplaced. -/
def buildTuple (env : Env) (es : ES) (i0 : Nat) : List (UArg × At) → UP (POp × ES)
  | [(u1, a1), (u2, a2)] => pure ({ head := .pair .unit .unit, args := [u1, u2], ats := [a1, a2], start := i0 }, es)
  | (u1, a1) :: rest@(_ :: _ :: _) => do
      let (inner, es) ← buildTuple env es i0 rest
      let (ui, ai, es) ← finish env es (.op inner false)
      pure ({ head := .pair .unit .unit, args := [u1, ui], ats := [a1, ai], start := i0 }, es)
  | _ => failU "a tuple has at least two components"

def pBrTyU (env : Env) (sc : Sc) : UP Ty := liftP (pBrTy env sc)

mutual
/-- `ITEM ::= ARG | op` (a call argument, a tuple component, a `let` right-hand side): unplaced. -/
partial def pItem (env : Env) (es : ES) : UP (PItem × ES) := do
  let (it, es, _) ← pItemM env es false
  pure (it, es)

/-- `pItem`; with `allowMul` (a plain `let`'s right-hand side only) also `TARG * TARG`. -/
partial def pItemM (env : Env) (es : ES) (allowMul : Bool) : UP (PItem × ES × Option PMul) := do
  let i0 ← tokPos
  match (← curU).tk with
  | .id s =>
      if opKeywords.contains s || (← liftP (winAhead s es.sc)).isSome then
        let (po, es) ← pKwOp env es s i0
        if ← atBinOp then failU msgParen
        if ← isSymU "*" then failU msgParen
        pure (.op po false, es, none)
      else if branchKeywords.contains s then failU msgJoin
      else pBin env es i0 allowMul
  | _ => pBin env es i0 allowMul

/-- A primary (atom, parenthesised operation, tuple, or call), then possibly one binary operator, whose
operands are `TARG`s (a call may be bare: `f(x) + 1`, `b[f(x)]`). -/
partial def pBin (env : Env) (es : ES) (i0 : Nat) (allowMul : Bool := false) : UP (PItem × ES × Option PMul) := do
  let (p, es) ← pPrimary env es true
  if ← isSymU "*" then
    -- `A * c`: only as a whole plain-let right-hand side, one side a number or a constant
    if !allowMul then failU msgMulLet
    bumpU
    let (q, es) ← pPrimary env es true
    if (← atBinOp) || (← isSymU "*") then failU msgChain
    match p, q with
    | .atom (.lit a), .atom (.lit b) => pure (.atom (.lit (a * b)), es, none)
    | side, .atom (.lit c) => pure (side, es, some { side, c, start := i0 })
    | .atom (.lit c), side => pure (side, es, some { side, c, start := i0 })
    | _, _ => failU msgMulLit
  else if ← atBinOp then
    let (u1, a1, es) ← finish env es p
    let t ← curU
    bumpU
    let (u2, a2, es) ← pTOperand env es
    let head : Op ← match t.tk with
      | .sym "+" => pure (.add .unit .unit)
      | .sym "-" => pure (.sub .unit .unit)
      | .sym "&" => pure (.band .unit .unit)
      | .sym "[" => do expectSymU "]"; pure (.idx .unit .unit)
      | _ => pure (.rem .unit .unit)
    if (← atBinOp) || (← isSymU "*") then failU msgChain
    pure (.op { head, args := [u1, u2], ats := [a1, a2], start := i0 } false, es, none)
  else pure (p, es, none)

/-- A primary: an atom, `(op)`, a tuple, or (`calls`) a call. -/
partial def pPrimary (env : Env) (es : ES) (calls : Bool) : UP (PItem × ES) := do
  let i0 ← tokPos
  match (← curU).tk with
  | .num n => bumpU; pure (.atom (.lit n), es)
  | .sym "(" =>
      bumpU
      if ← eatSymU ")" then return (.atom .unit, es)
      let (it, es) ← pItem env es
      if ← isSymU "," then
        let (u1, a1, es) ← finish env es it
        let rec comps (es : ES) (acc : List (UArg × At)) (fuel : Nat) : UP (List (UArg × At) × ES) := do
          match fuel with
          | 0 => pure (acc.reverse, es)
          | f + 1 =>
            if ← eatSymU "," then
              let (it, es) ← pItem env es
              let (u, a, es) ← finish env es it
              comps es ((u, a) :: acc) f
            else pure (acc.reverse, es)
        let (cs, es) ← comps es [(u1, a1)] 100000
        expectSymU ")"
        let (po, es) ← buildTuple env es i0 cs
        pure (.op po false, es)
      else
        expectSymU ")"
        match it with
        | .op po _ => pure (.op { po with start := i0 } false, es)
        | it => pure (it, es)
  | .id s =>
      if opKeywords.contains s then failU msgParen
      else if keywords.contains s then failU s!"'{s}' cannot start an operand"
      else pNamed env es calls i0
  | .qid _ => pNamed env es calls i0
  | t => failU s!"expected an operand, found {t.show}"

/-- A name: a call (where calls are allowed and `(`, `{` or `[τ…](` follows), else a variable. -/
partial def pNamed (env : Env) (es : ES) (calls : Bool) (i0 : Nat) : UP (PItem × ES) := do
  let f ← liftP pNameU
  -- a constant is its number; a variable is its innermost binding's core name
  let atomOf : UP PItem := do
    match (← get).consts.find? (·.1 == f) with
    | some (_, n, _) => pure (.atom (.lit n))
    | none => pure (.atom (.var (← useName es f i0)))
  if !calls then return (← atomOf, es)
  let isCall ← match (← curU).tk with
    | .sym "(" | .sym "{" => pure true
    | .sym "[" =>
        let save ← tokPos
        let ok ← tryCatch (do
            bumpU
            let _ ← sepByU (liftP (pTy env es.sc)) ","
            expectSymU "]"
            pure ((← isSymU "(") || (← isSymU "{")))
          (fun _ => pure false)
        setPos save
        pure ok
    | _ => pure false
  if isCall then
    let (po, es) ← pCallRest env es f i0
    pure (.op po true, es)
  else pure (← atomOf, es)

/-- `[τ…]{r…}(ITEM, …)` after the name `f`: the call's argument is one operand (a tuple of several). -/
partial def pCallRest (env : Env) (es : ES) (f : String) (i0 : Nat) : UP (POp × ES) := do
  let f ← resolveBlock f i0   -- the callee's core name in unit mode; itself otherwise
  let tpos ← tokPos
  let hasTs ← isSymU "["
  if hasTs then
    bumpU; let _ ← sepByU (liftP (pTy env es.sc)) ","; expectSymU "]"
  let is ← if ← eatSymU "{" then do
      let is ← sepByU (liftP pNameU) ","; expectSymU "}"; pure is
    else pure []
  expectSymU "("
  let (u, a, es) ← if ← eatSymU ")" then pure (.at .unit, .unit, es) else do
    let (it, es) ← pItem env es
    let (u1, a1, es) ← finish env es it
    let rec comps (es : ES) (acc : List (UArg × At)) (fuel : Nat) : UP (List (UArg × At) × ES) := do
      match fuel with
      | 0 => pure (acc.reverse, es)
      | f + 1 =>
        if ← eatSymU "," then
          let (it, es) ← pItem env es
          let (u, a, es) ← finish env es it
          comps es ((u, a) :: acc) f
        else pure (acc.reverse, es)
    let (cs, es) ← comps es [(u1, a1)] 100000
    expectSymU ")"
    match cs with
    | [(u1, a1)] => pure (u1, a1, es)
    | _ =>
      let (po, es) ← buildTuple env es (i0 + 1) cs
      finish env es (.op po false)
  let ts ← if hasTs then reparse tpos (do
      bumpU; let ts ← sepByU (liftP (pTy env es.sc)) ","; expectSymU "]"; pure ts) else pure []
  pure ({ head := .call f is .unit ts, args := [u], ats := [a], start := i0 }, es)

/-- `ARG`, placed: the operand of an operation. -/
partial def pOperand (env : Env) (es : ES) : UP (UArg × At × ES) := do
  let (p, es) ← pPrimary env es false
  finish env es p

/-- `TARG`, placed: the operand of a term form (a call may be bare). -/
partial def pTOperand (env : Env) (es : ES) : UP (UArg × At × ES) := do
  let (p, es) ← pPrimary env es true
  finish env es p

/-- `TARG` as the operand of a term form: a binary operation after it must be parenthesised. -/
partial def pTermOperand (env : Env) (es : ES) : UP (UArg × At × ES) := do
  let r ← pTOperand env es
  if ← atBinOp then failU msgParenT
  if ← isSymU "*" then failU msgMulLet
  pure r

/-- An operation headed by the keyword `s` (the copied table of `Syntax.pOp`, operands for atoms). -/
partial def pKwOp (env : Env) (es : ES) (s : String) (i0 : Nat) : UP (POp × ES) := do
  let mk (h : Op) (us : List UArg) (as : List At) (es : ES) : UP (POp × ES) :=
    pure ({ head := h, args := us, ats := as, start := i0 }, es)
  let one (h : Op) (es : ES) : UP (POp × ES) := do
    let (u, a, es) ← pOperand env es; mk h [u] [a] es
  let two (h : Op) (es : ES) : UP (POp × ES) := do
    let (u, a, es) ← pOperand env es; let (v, b, es) ← pOperand env es; mk h [u, v] [a, b] es
  let three (h : Op) (es : ES) : UP (POp × ES) := do
    let (u, a, es) ← pOperand env es; let (v, b, es) ← pOperand env es; let (w, c, es) ← pOperand env es
    mk h [u, v, w] [a, b, c] es
  let four (h : Op) (es : ES) : UP (POp × ES) := do
    let (u, a, es) ← pOperand env es; let (v, b, es) ← pOperand env es; let (w, c, es) ← pOperand env es
    let (x, d, es) ← pOperand env es
    mk h [u, v, w, x] [a, b, c, d] es
  let word {γ : Type} (names : List (String × γ)) (what : String) : UP γ := liftP (pWordOf names what)
  let U := At.unit
  bumpU
  match s with
  | "inl" | "inr" =>
      let tpos ← tokPos
      let _ ← pBrTyU env es.sc
      let (u, a, es) ← pOperand env es
      let t ← reparse tpos (pBrTyU env es.sc)
      mk (if s == "inl" then .inl t U else .inr t U) [u] [a] es
  | "new" => let tpos ← tokPos; let _ ← pBrTyU env es.sc; let (u, a, es) ← pOperand env es; let t ← reparse tpos (pBrTyU env es.sc); mk (.new U (some t)) [u] [a] es
  | "publish" => one (.publish U) es
  | "intoRgn" => let r ← liftP pNameU; one (.intoRgn r U) es
  | "newBuf" =>
      let tpos ← tokPos
      let _ ← pBrTyU env es.sc
      let (u, a, es) ← pOperand env es
      let t ← reparse tpos (pBrTyU env es.sc)
      mk (.newBuf U t) [u] [a] es
  | "bufInit" => three (.bufInit U U U) es
  | "null" =>
      expectSymU ":"
      match ← liftP (pTy env es.sc) with
      | .ptrOpt μ t => mk (.null μ t) [] [] es
      | _ => failU "null needs a type Ptr? μ τ"
  | "fold" =>
      let (u, a, es) ← pOperand env es
      expectSymU ":"
      mk (.fold U (← liftP (pTy env es.sc))) [u] [a] es
  | "fld" => let i ← liftP pNat; one (.fld i U) es
  | "load" =>
      let acq ← eatKwU "acq"
      let (u, a, es) ← pOperand env es
      if ← isSymU "[" then
        if acq then failU "a slot load has no acq"
        bumpU
        let (v, b, es) ← pOperand env es
        expectSymU "]"
        let p ← liftP pPath
        mk (if p.isEmpty then .loadAt U U else .loadAtF U U p) [u, v] [a, b] es
      else mk (.load acq U) [u] [a] es
  | "store" =>
      let rel ← eatKwU "rel"
      let ib ← tokPos
      let (u, a, es) ← pOperand env es
      -- `store b[i] v`: the slot is `idx b i`, placed as a temporary, exactly as `(b[i])`
      let (u, a, es) ← if ← isSymU "[" then do
          bumpU
          let (ui, ai, es) ← pTOperand env es
          expectSymU "]"
          finish env es (.op { head := .idx U U, args := [u, ui], ats := [a, ai], start := ib } false)
        else pure (u, a, es)
      let (v, b, es) ← pOperand env es
      if ← eatKwU "with" then
        let (w, c, es) ← pOperand env es
        mk (.store rel U U (some U)) [u, v, w] [a, b, c] es
      else mk (.store rel U U none) [u, v] [a, b] es
  | "fence" => mk (.fence (← word fenceNames "a fence (ld, st, full)")) [] [] es
  | "mkWord" => let r ← liftP pNameU; let P ← liftP (pProto env); two (.mkWord r P U U) es
  | "mkTicket" =>
      let r ← liftP pNameU; let N ← liftP (pProto env); let P ← liftP (pProto env)
      two (.mkTicket r N P U U) es
  | "claim" =>
      let (u, a, es) ← pOperand env es
      expectKwU "with"
      let (v, b, es) ← pOperand env es
      mk (.claim U U) [u, v] [a, b] es
  | "fetch" =>
      let o ← word fetchNames "a fetch-op (add, or, and, xor)"
      let acq ← eatKwU "acq"; let rel ← eatKwU "rel"
      two (.fetch o acq rel U U) es
  | "mkWord2" =>
      let r ← liftP pNameU; let P ← liftP (pProto2 env)
      expectSymU "("; let (u, a, es) ← pOperand env es; expectSymU ","; let (v, b, es) ← pOperand env es
      expectSymU ")"
      let (w, c, es) ← pOperand env es
      mk (.mkWord2 r P U U U) [u, v, w] [a, b, c] es
  | "ldp" =>
      let acq ← eatKwU "acq"
      let (u, a, es) ← pOperand env es
      expectKwU "as"
      expectSymU "("; let n0 ← liftP pNameU; expectSymU ","; let n1 ← liftP pNameU; expectSymU ")"
      mk (.ldp acq U n0 n1) [u] [a] es
  | "stp" =>
      let rel ← eatKwU "rel"
      let (u, a, es) ← pOperand env es
      expectSymU "("; let (v, b, es) ← pOperand env es; expectSymU ","; let (w, c, es) ← pOperand env es
      expectSymU ")"
      expectKwU "with"
      let (x, d, es) ← pOperand env es
      mk (.stp rel U U U U) [u, v, w, x] [a, b, c, d] es
  | "mkEPair" =>
      let r ← liftP pNameU; let P ← liftP (pECounter env)
      expectSymU "("; let (u, a, es) ← pOperand env es; expectSymU ","; let (v, b, es) ← pOperand env es
      expectSymU ")"
      mk (.mkEPair r P U U) [u, v] [a, b] es
  | "pack" =>
      let (u, a, es) ← pOperand env es
      expectKwU "at"
      if ← eatSymU "[" then
        let σ ← liftP (pTy env es.sc); expectSymU "]"; expectSymU ":"
        mk (.packT U σ (← liftP (pTy env es.sc))) [u] [a] es
      else
        let w ← liftP pNameU; expectSymU ":"
        mk (.pack U w (← liftP (pTy env es.sc))) [u] [a] es
  | "validate" =>
      let (u, a, es) ← pOperand env es
      match a with
      | .var y => mk (.validate y) [u] [a] es
      | _ => failU "validate needs a variable (the torn read), or a nested load"
  | "borrow" => let c ← liftP pCap; one (.borrow c U) es
  | "endBorrow" => one (.endBorrow U) es
  | "freeze" => one (.freeze U) es
  | "xchg" =>
      let (u, a, es) ← pOperand env es
      if ← isSymU "[" then
        bumpU
        let (v, b, es) ← pOperand env es
        expectSymU "]"
        let p ← liftP pPath
        let (w, c, es) ← pOperand env es
        mk (if p.isEmpty then .xchgAt U U U else .xchgAtF U U p U) [u, v, w] [a, b, c] es
      else
        let (v, b, es) ← pOperand env es
        mk (.xchg U U) [u, v] [a, b] es
  | "fnptr" => let tf ← tokPos; let f ← liftP pNameU; mk (.fnptr (← resolveBlock f tf)) [] [] es
  | "callc" => two (.callc U U) es
  | "nameI" => one (.nameI U) es
  | "bits" => let o ← word bitNames "a word operation"; two (.bits o U U) es
  | "bit1" => let o ← word bit1Names "a unary word operation"; one (.bit1 o U) es
  | "vmatch" => three (.vmatch U U U) es
  | "zero" => mk (.zero (← pBrTyU env es.sc)) [] [] es
  | "cvt" => let (sg, w) ← liftP pFix; one (.cvt sg w U) es
  | "toInt" => one (.toInt U) es
  | "asLanes" => let (sg, w) ← liftP pFix; one (.asLanes sg w U) es
  | "fop" => let o ← word fopNames "a fixed-width operation"; two (.fop o U U) es
  | "fcmp" => let o ← word fcmpNames "a comparison"; two (.fcmp o U U) es
  | "fop1" => let o ← word fop1Names "a unary fixed-width operation"; one (.fop1 o U) es
  | "lane" => two (.lane U U) es
  | "spawn" =>
      let tf ← tokPos
      let f ← liftP pNameU
      let f ← resolveBlock f tf
      let tpos ← tokPos
      let hasTs ← isSymU "["
      if hasTs then
        bumpU; let _ ← sepByU (liftP (pTy env es.sc)) ","; expectSymU "]"
      let (u, a, es) ← pOperand env es
      let ts ← if hasTs then reparse tpos (do
          bumpU; let ts ← sepByU (liftP (pTy env es.sc)) ","; expectSymU "]"; pure ts) else pure []
      expectSymU ":"
      mk (.tcall .spawn f [] U (← liftP (pTy env es.sc)) ts) [u] [a] es
  | "spawnI" =>
      -- `spawnI f[ts]{is}(ITEM, …) : T`: the call form, as a call's (`pCallRest`), then the checked type
      let f ← liftP pNameU
      let (po, es) ← pCallRest env es f (i0 + 1)
      match po.head with
      | .call f is _ ts =>
          expectSymU ":"
          mk (.tcall .spawnI f is U (← liftP (pTy env es.sc)) ts) po.args po.ats es
      | _ => failU "spawnI needs a call form f(…)"
  | "isTy" =>
      let tpos ← tokPos
      let _ ← pBrTyU env es.sc
      let (u, a, es) ← pOperand env es
      let t ← reparse tpos (pBrTyU env es.sc)
      mk (.isTy U t) [u] [a] es
  | "devNew" =>
      -- (devNew operations) `Syntax.pOp`'s `devNew[τ] a` (optional length); τ is read again after the operands, as `new`'s
      let tpos ← tokPos
      let _ ← pBrTyU env es.sc
      let (u, a, es) ← pOperand env es
      -- (arrays) an optional length operand, placed like any operand (an operation is bound first: `let «%k» = …`)
      if startsOperand (← curU).tk then
        let (v, b, es) ← pOperand env es
        let t ← reparse tpos (pBrTyU env es.sc)
        mk (.devNew U (some U) t) [u, v] [a, b] es
      else
        let t ← reparse tpos (pBrTyU env es.sc)
        mk (.devNew U none t) [u] [a] es
  | "mmioReadD" | "mmioWriteD" =>
      -- (devNew operations) `Syntax.pOp`'s `mmioReadD[d, w, acc, mo] a`; the bracket is read again after the operand
      let br (sc : Sc) : UP (Idx × Wd × RegAcc × Mo) := liftP (do
        expectSym "["; let d ← pIdx sc; expectSym ","; let w ← pWd; expectSym ","; let acc ← pAcc; expectSym ","
        let mo ← pMo; expectSym "]"; pure (d, w, acc, mo))
      let tpos ← tokPos
      let _ ← br es.sc
      let (u, a, es) ← pOperand env es
      let (d, w, acc, mo) ← reparse tpos (br es.sc)
      mk (.ext (if s == "mmioReadD" then .mmioRD d w acc mo else .mmioWD d w acc mo) U) [u] [a] es
  | "regAtD" =>
      -- (devNew operations) `Syntax.pOp`'s `regAtD[k of Blk[d, …]] a`, as `regAt` below; read again after the operand
      let br (sc : Sc) : UP ExtName := liftP (do
        expectSym "["; let k ← pNat; expectKw "of"
        match ← pTyAtom env sc with
        | .opq (.blkD d n w acc st tk) => expectSym "]"; pure (ExtName.regAtD d n w acc st tk k)
        | _ => failP "regAtD: expected a device block type `Blk[d, …]` after `of`")
      let tpos ← tokPos
      let _ ← br es.sc
      let (u, a, es) ← pOperand env es
      let n ← reparse tpos (br es.sc)
      mk (.ext n U) [u] [a] es
  | "devMap" | "devMapR" | "devUnmap" =>
      -- (arrays M1) `Syntax.pOp`'s `devMap[d, τ, k] a` / `devMap[d, τ] a` / `devUnmap[d] a`; read again after the operand
      let br (sc : Sc) : UP ExtName := liftP (do
        expectSym "["; let d ← pIdx sc
        if s == "devUnmap" then do expectSym "]"; pure (ExtName.devUnmap d)
        else do
          expectSym ","; let t ← pTy env sc
          let k ← if ← eatSym "," then some <$> pIdx sc else pure none
          expectSym "]"; pure (if s == "devMapR" then ExtName.devMapR d t k else ExtName.devMap d t k))
      let tpos ← tokPos
      let _ ← br es.sc
      let (u, a, es) ← pOperand env es
      let n ← reparse tpos (br es.sc)
      mk (.ext n U) [u] [a] es
  | "lend" | "lnNew" | "lnTry" | "takeBack" | "lendTry" =>
      -- (Lend) `Syntax.pOp`'s `lend/lnNew/lnTry/takeBack[d, τ, k] a`; the bracket is read again after the operand
      let br (sc : Sc) : UP ExtName := liftP (do
        expectSym "["; let d ← pIdx sc; expectSym ","; let t ← pTy env sc; expectSym ","; let k ← pIdx sc
        expectSym "]"
        pure (if s == "lend" then ExtName.lend d t k else if s == "lnNew" then ExtName.lnNew d t k
          else if s == "lnTry" then ExtName.lnTry d t k else if s == "lendTry" then ExtName.lendTry d t k
          else ExtName.takeBack d t k))
      let tpos ← tokPos
      let _ ← br es.sc
      let (u, a, es) ← pOperand env es
      let n ← reparse tpos (br es.sc)
      mk (.ext n U) [u] [a] es
  | "devMapO" =>
      -- (devMapO) `Syntax.pOp`'s core `devMapO[d, τ, k] a`; the bracket is read again after the operand
      let br (sc : Sc) : UP ExtName := liftP (do
        expectSym "["; let d ← pIdx sc; expectSym ","; let t ← pTy env sc; expectSym ","; let k ← pIdx sc
        expectSym "]"; pure (ExtName.devMapO d t k))
      let tpos ← tokPos
      let _ ← br es.sc
      let (u, a, es) ← pOperand env es
      let n ← reparse tpos (br es.sc)
      mk (.ext n U) [u] [a] es
  | "winSplit" | "winReg" | "winSplitD" | "winReadAtD" | "winShare" | "winReadS" | "regShare" | "mmioReadS"
  | "mmioWriteS" =>
      -- (windows) `Syntax.pOp`'s `name[every index] a`; the bracket is read again after the operand
      let tpos ← tokPos
      let _ ← liftP (pWinExt s es.sc)
      let (u, a, es) ← pOperand env es
      let n ← reparse tpos (liftP (pWinExt s es.sc))
      mk (.ext n U) [u] [a] es
  | "emit" => one (.ext .emit U) es
  | "current" => one (.ext .current U) es
  | "exitEv" => one (.ext .exitEv U) es
  -- (M1, T4) the machine and device externs (TEXTS T4 surface; `regAt` spells its block type, as in `Syntax`)
  | "park" => one (.ext .park U) es
  | "unpark" => one (.ext .unpark U) es
  | "mmioRead" =>
      let (w, acc, mo) ← liftP (do
        expectSym "["; let w ← pWd; expectSym ","; let acc ← pAcc; expectSym ","; let mo ← pMo; expectSym "]"
        pure (w, acc, mo))
      one (.ext (.mmioR w acc mo) U) es
  | "mmioWrite" =>
      let (w, acc, mo) ← liftP (do
        expectSym "["; let w ← pWd; expectSym ","; let acc ← pAcc; expectSym ","; let mo ← pMo; expectSym "]"
        pure (w, acc, mo))
      one (.ext (.mmioW w acc mo) U) es
  | "regAt" =>
      let n ← liftP (do
        expectSym "["; let k ← pNat; expectKw "of"
        match ← pTyAtom env es.sc with
        | .opq (.blk n w acc st tk) => expectSym "]"; pure (ExtName.regAt n w acc st tk k)
        | _ => failP "regAt: expected a block type `Blk[…]` after `of`")
      one (.ext n U) es
  | "devRecv" => let w ← liftP pWdB; one (.ext (.devRecv w) U) es
  | "devWrite" => let w ← liftP pWdB; one (.ext (.devWrite w) U) es
  | "devWriteE" => let w ← liftP pWdB; one (.ext (.devWriteE w) U) es
  | "busWord" => one (.ext .busWord U) es
  | "counter" => one (.ext .counter U) es   -- (counter) `counter ()`
  | "devChoice" => let w ← liftP pWdB; one (.ext (.devChoice w) U) es
  | "devIrq" => one (.ext .devIrq U) es
  | "devOut" => let w ← liftP pWdB; one (.ext (.devOut w) U) es
  | "setLane" => three (.setLane U U U) es
  | "ldl" => two (.ldl U U) es
  | "stl" => three (.stl U U U) es
  | "ldlw" => three (.ldlw U U U) es
  | "stlw" => four (.stlw U U U U) es
  | _ => failU s!"'{s}' cannot start an operation"
end

/-! ## Terms -/

/-- `pat ::= x | _ | (pat, pat, …)`; `(p1, p2, p3)` is `pair p1 (pair p2 p3)`. -/
partial def pPat : Syntax.P UPat := do
  if ← eatSym "(" then
    let ps ← sepBy pPat ","
    expectSym ")"
    let rec nest : List UPat → Option UPat
      | [p, q] => some (.pair p q)
      | p :: rest@(_ :: _ :: _) => (nest rest).map (.pair p)
      | _ => none
    match nest ps with
    | some p => pure p
    | none => failP "a pattern in parentheses has at least two components: (x, y)"
  else if (← cur).tk == .id "_" then bump; pure (.bind none)
  else pure (.bind (some (← pNameU)))

/-- The core splits of a pattern-let, in `UnElab.destr`'s order, stepping the scope. -/
def destrP (env : Env) (i0 : Nat) : ES → At → UPat → UP ES
  | es, _, .bind _ => pure es
  | es, s, .pair p q => do
      let b1 := patBinder p es.k
      let b2 := patBinder q b1.2
      recSpan es "split" i0
      let es1 : ES := { es with sc := es.sc.step env.lib (.split s b1.1 b2.1 Scope.hole) 0 id, k := b2.2, path := 0 :: es.path }
      let es2 ← destrP env i0 es1 (.var b1.1) p
      destrP env i0 es2 (.var b2.1) q

/-- The name tokens (`.id`, `.qid`, `_` included) of tokens `i0 … i1 - 1`, in order. -/
def nameToksIn (i0 i1 : Nat) : UP (List (String × Nat)) := do
  let ts ← liftP (read : Syntax.P (Array Tok))
  pure ((List.range (i1 - i0)).filterMap fun j =>
    match ts[i0 + j]? with
    | some t => (match t.tk with | .id x => some (x, i0 + j) | .qid x => some (x, i0 + j) | _ => none)
    | none => none)

/-- The names of a pattern, left to right (`_` excluded). -/
def patNames : UPat → List String
  | .bind (some x) => [x]
  | .bind none => []
  | .pair p q => patNames p ++ patNames q

/-- Bind a pattern's names (value binders), left to right; `tis` are the pattern's name tokens
in the same order (`_` included). -/
def renPat (env : Env) : ES → List Nat → UPat → UP (UPat × ES × List Nat)
  | es, tis, .bind none => pure (.bind none, es, tis.drop 1)
  | es, tis, .bind (some x) => do
      let (c, es) ← bindU env es x (tis.headD 0)
      pure (.bind (some c), es, tis.drop 1)
  | es, tis, .pair p q => do
      let (p, es, tis) ← renPat env es tis p
      let (q, es, tis) ← renPat env es tis q
      pure (.pair p q, es, tis)

/-- `let x = A * c`: `A` (an operation or call) bound once by a named fresh let; then double-and-add
over `c`'s bits, most significant first, every intermediate a named fresh let; the last step binds `x`.  Each
generated node has `A * c`'s span and is recorded in `USt.gen`.  Called after the right-hand side is read. -/
partial def pMulLet (env : Env) (es : ES) (x : Option String) (ix r0 : Nat) (m : PMul) (rest : ES → UP UExpr) :
    UP UExpr := do
  let base := x.getD "mul"
  let addOp : Op := .add .unit .unit
  let ts ← liftP (read : Syntax.P (Array Tok))
  let t0 := ts[m.start]?.getD default
  let gen1 (es : ES) (t : String) (desc : String) (h : Op) (as : List At) : UP ES := do
    recSpan es t m.start
    modify fun st => { st with gen := st.gen.push (st.block, es.path.reverse),
                               renAt := st.renAt.push { line := t0.line, col := t0.col, src := desc, core := t,
                                                        tok := false } }
    pure (es.stepLet env t (setAts h as) es.k)
  -- `c = 1`: a plain `let x = A`
  let (pre, es, aAt) ← if m.c == 1 then pure (([] : List (String × Op × List UArg)), es, At.unit) else
    match m.side with
    | .atom a => pure ([], es, a)
    | .op po _ => do
        let t ← freshName env base
        let es ← gen1 es t s!"{base} (the operand of '* {m.c}')" po.head po.ats
        pure ([(t, po.head, po.args)], es, At.var t)
  -- the steps (true: double, false: add A) after the leading bit
  let ops : List Bool := (Nat.toDigits 2 m.c).tail.flatMap fun d => if d == '1' then [true, false] else [true]
  let mut esM := es
  let mut acc : At := aAt
  let mut out : Array (String × Op × List UArg) := pre.toArray
  let mut fin : Option (Op × List UArg × List At) := none
  let mut j := 0
  for dbl in ops do
    j := j + 1
    let rhs : At := if dbl then acc else aAt
    if j == ops.length then
      fin := some (addOp, [.at acc, .at rhs], [acc, rhs])
    else
      let t ← freshName env base
      esM ← gen1 esM t s!"{base} (doubling step {j} of '* {m.c}')" addOp [acc, rhs]
      out := out.push (t, addOp, [.at acc, .at rhs])
      acc := .var t
  -- the last let: `x = A` (c = 1), `x = 0` (c = 0), or the last step
  let (fh, fus, fas) : Op × List UArg × List At :=
    if m.c == 1 then (match m.side with
      | .atom a => (Op.atom .unit, [UArg.at a], [a])
      | .op po _ => (po.head, po.args, po.ats))
    else if m.c == 0 then (Op.atom .unit, [UArg.at (.lit 0)], [.lit 0])
    else fin.getD (Op.atom .unit, [UArg.at aAt], [aAt])
  let (xc, esX) ← match x with
    | some s => do let (c, e1) ← bindU env esM s ix (idxHead fh); pure (some c, e1)
    | none => pure (none, esM)
  let b := binder xc esX.k
  recSpan esX (if xc.isSome then b.1 else "_") r0
  if m.c != 1 then modify fun st => { st with gen := st.gen.push (st.block, esX.path.reverse) }
  if let some s := x then recBind s ix (0 :: esX.path)
  let esN := esX.stepLet env b.1 (setAts fh fas) b.2
  let _ ← eatSymU ";"
  let e ← rest esN
  pure (out.foldr (fun (t, h, us) e => .let_ (some t) h us e) (.let_ xc fh fus e))

partial def pExprU (env : Env) (es : ES) : UP UExpr := do
  let i0 ← tokPos
  match (← curU).tk with
  | .id "let" =>
      bumpU
      if ← isSymU "(" then
        let iP ← tokPos
        let pat ← liftP pPat
        let iEq ← tokPos
        expectSymU "="
        if (← curU).tk == .id "devMapO" then
          -- (devMapO) `Syntax.pExpr`'s lowering: p = (h, b); w = devMapO[d, τ, k] p; let (h2, b2) = p, with a fresh `p`
          let (x, y, w) ← match pat with
            | .pair (.bind (some x)) (.pair (.bind (some y)) (.bind (some w))) => pure (x, y, w)
            | _ => failU "devMapO binds three names: let (h2, b2, w) = devMapO[d, τ, k] h b"
          let nts ← nameToksIn iP iEq
          for (z, ti) in nts do
            if (nts.filter (·.1 == z)).length > 1 then
              setPos ti
              failU (msgPatTwice z)
          let (xti, yti, wti) := ((nts.getD 0 ("", 0)).2, (nts.getD 1 ("", 0)).2, (nts.getD 2 ("", 0)).2)
          bumpU
          let (d, t, k) ← liftP (do
            expectSym "["; let d ← pIdx es.sc; expectSym ","; let t ← pTy env es.sc; expectSym ","; let k ← pIdx es.sc
            expectSym "]"; pure (d, t, k))
          let (uh, ah, es) ← pOperand env es
          let (ub, ab, es) ← pOperand env es
          match uh, ub with
          | .at _, .at _ => pure ()
          | _, _ => failU "devMapO: its operands are names (bind an operation first)"
          let tp ← freshName env w
          recSpan es tp i0
          modify fun st => { st with gen := st.gen.push (st.block, es.path.reverse) }
          let es := es.stepLet env tp (.pair ah ab) es.k
          let o2 : Op := .ext (.devMapO d t k) (.var tp)
          let (wc, es) ← bindU env es w wti
          recSpan es wc i0
          recBind w wti (0 :: es.path)
          let es := es.stepLet env wc o2 es.k
          let (pat2, es, _) ← renPat env es [xti, yti] (.pair (.bind (some x)) (.bind (some y)))
          match pat2 with
          | .pair p q =>
              let es ← destrP env i0 es (.var tp) pat2
              recBind x xti es.path
              recBind y yti es.path
              let _ ← eatSymU ";"
              return .let_ (some tp) (.pair .unit .unit) [uh, ub]
                (.let_ (some wc) (.ext (.devMapO d t k) .unit) [.at (.var tp)] (.split (.at (.var tp)) p q (← pExprU env es)))
          | .bind _ => failU "devMapO binds three names: let (h2, b2, w) = devMapO[d, τ, k] h b"
        let (u, a, es) ← pTermOperand env es
        -- a name twice in one pattern is refused; then the names are bound (renamed if rebound)
        let pns := patNames pat
        let nts ← nameToksIn iP iEq
        for (x, ti) in nts do
          if x != "_" && (pns.filter (· == x)).length > 1 then
            setPos ti
            failU (msgPatTwice x)
        let (pat, es, _) ← renPat env es (nts.map (·.2)) pat
        match pat with
        | .pair p q =>
            let es ← destrP env i0 es a pat
            for (x, ti) in ← idsIn (i0 + 1) iEq do recBind x ti es.path
            let _ ← eatSymU ";"
            pure (.split u p q (← pExprU env es))
        | .bind _ => failU "a pattern in parentheses has at least two components: (x, y)"
      else if ← eatSymU "<" then
        if ← eatSymU "[" then
          let al ← liftP pNameU; expectSymU "]"; expectSymU ","; let ix ← tokPos; let x ← liftP pNameU
          expectSymU ">"; expectSymU "="; expectKwU "unpack"
          let (u, a, es) ← pTermOperand env es
          recSpan es "unpack" i0
          recBind x ix (0 :: es.path)
          let (x, es) ← bindU env es x ix
          let es := { es with sc := es.sc.pushT al }
          return .unpackT u al x (← pExprU env (es.into env (.unpackT a al x Scope.hole) 0 id))
        let iN ← tokPos
        let ns ← sepByU (liftP pNameU) ","
        let iN1 ← tokPos
        let nis := (← idsIn iN iN1).map (·.2)
        expectSymU ">"; expectSymU "="
        if ← eatKwU "unpack" then
          match ns with
          | [i, x] =>
              let (u, a, es) ← pTermOperand env es
              recSpan es "unpack" i0
              recBind x (nis.getD 1 0) (0 :: es.path)
              noConst i (nis.getD 0 0)
              let (x, es) ← bindU env es x (nis.getD 1 0)
              pure (.unpack u i x (← pExprU env (es.into env (.unpack a i x Scope.hole) 0 (·.pushI i))))
          | _ => failU "unpack binds <index, value>"
        else if ← eatKwU "region" then
          match ns with
          | [r, p, t] =>
              let (u, a, es) ← pTermOperand env es
              recSpan es "region" i0
              recBind p (nis.getD 1 0) (0 :: es.path); recBind t (nis.getD 2 0) (0 :: es.path)
              noConst r (nis.getD 0 0)
              let (p, es) ← bindU env es p (nis.getD 1 0)
              let (t, es) ← bindU env es t (nis.getD 2 0)
              pure (.region u r p t (← pExprU env (es.into env (.region a r p t Scope.hole) 0 (·.pushI r))))
          | _ => failU "region binds <region, pointer, token>"
        else if ← eatKwU "openPub" then
          match ns with
          | [r, p, c] =>
              let (u, a, es) ← pTermOperand env es
              recSpan es "openPub" i0
              recBind p (nis.getD 1 0) (0 :: es.path); recBind c (nis.getD 2 0) (0 :: es.path)
              noConst r (nis.getD 0 0)
              let (p, es) ← bindU env es p (nis.getD 1 0)
              let (c, es) ← bindU env es c (nis.getD 2 0)
              pure (.openPub u r p c (← pExprU env (es.into env (.openPub a r p c Scope.hole) 0 (·.pushI r))))
          | _ => failU "openPub binds <region, pointer, capability>"
        else failU s!"expected unpack, region or openPub, found {(← curU).tk.show}"
      else
        let ix ← tokPos
        let x ← if (← curU).tk == .id "_" then do bumpU; pure none else some <$> liftP pNameU
        expectSymU "="
        let r0 ← tokPos
        let ldB : Option (Idx × Ty) ← if (← curU).tk == .id "lend" then do
            -- (lendTry) `let p = lend[d, τ] h b n else F` (two bracket arguments; three is the core extern)
            bumpU
            let r ← liftP (do
              expectSym "["; let d ← pIdx es.sc; expectSym ","; let t ← pTy env es.sc
              if ← eatSym "]" then pure (some (d, t)) else pure none)
            if r.isNone then setPos r0
            pure r
          else pure none
        if let some (d, t) := ldB then
          -- `Syntax.pExpr`'s lowering: p%k = nameI n; p%a = (h, p%k); p%s = lendTry[d, τ, p%k] p%a;
          -- if p%s = 0 then F else (p%j = nameI p%k; p%b = (h, b); p = lend[d, τ, p%j] p%b; rest), with fresh names;
          -- `b` is not passed on the `F` path (still owned)
          if !t.lendCellOK then failU "lend: the cell type must be lendable (64-bit integers, lanes, records of them)"
          let (uh, ah, es) ← pOperand env es
          let (ub, ab, es) ← pOperand env es
          let (un, an, es) ← pOperand env es
          match uh, ub, un with
          | .at _, .at _, .at _ => pure ()
          | _, _, _ => failU "lend: its operands are names or numbers (bind an operation first)"
          expectKwU "else"
          let base := x.getD "ld"
          let gen (es : ES) (t : String) (h : Op) : UP ES := do
            recSpan es t r0
            modify fun st => { st with gen := st.gen.push (st.block, es.path.reverse) }
            pure (es.stepLet env t h es.k)
          let tk ← freshName env base
          let es ← gen es tk (.nameI an)
          let ta ← freshName env base
          let es ← gen es ta (.pair ah (.var tk))
          let tS ← freshName env base
          let o3 : Op := .ext (.lendTry (d.shift 0) t (.var 0)) (.var ta)
          let es ← gen es tS o3
          let hd : Expr := .ifeq (.var tS) (.lit 0) Scope.hole Scope.hole
          recSpan es "if" r0
          modify fun st => { st with gen := st.gen.push (st.block, es.path.reverse) }
          let fe ← pExprU env (es.into env hd 0 id)
          let es := es.into env hd 1 Sc.barrier
          let tj ← freshName env base
          let es ← gen es tj (.nameI (.var tk))
          let tb ← freshName env base
          let es ← gen es tb (.pair ah ab)
          let o6 : Op := .ext (.lend ((d.shift 0).shift 0) t (.var 0)) (.var tb)
          let (xc, es) ← match x with
            | some x => do let (c, es) ← bindU env es x ix (idxHead o6); pure (some c, es)
            | none => pure (none, es)
          let b := binder xc es.k
          recSpan es (if xc.isSome then b.1 else "_") r0
          if let some x := x then recBind x ix (0 :: es.path)
          let es := es.stepLet env b.1 o6 b.2
          let _ ← eatSymU ";"
          return .let_ (some tk) (.nameI .unit) [un] (.let_ (some ta) (.pair .unit .unit) [uh, .at (.var tk)]
            (.let_ (some tS) (.ext (.lendTry (d.shift 0) t (.var 0)) .unit) [.at (.var ta)]
              (.ifeq (.at (.var tS)) (.at (.lit 0)) fe
                (.let_ (some tj) (.nameI .unit) [.at (.var tk)] (.let_ (some tb) (.pair .unit .unit) [uh, ub]
                  (.let_ xc (.ext (.lend ((d.shift 0).shift 0) t (.var 0)) .unit) [.at (.var tb)] (← pExprU env es)))))))
        let lnB : Option (Idx × Ty) ← if (← curU).tk == .id "lnNew" then do
            -- (Lend) `let x = lnNew[d, τ] h n else F` (two bracket arguments; three is the core extern)
            bumpU
            let r ← liftP (do
              expectSym "["; let d ← pIdx es.sc; expectSym ","; let t ← pTy env es.sc
              if ← eatSym "]" then pure (some (d, t)) else pure none)
            if r.isNone then setPos r0
            pure r
          else pure none
        if let some (d, t) := lnB then
          -- `Syntax.pExpr`'s lowering: x%k = nameI n; x%a = (h, x%k); x%s = lnTry[d, τ, x%k] x%a;
          -- if x%s = 0 then F else (x%j = nameI x%k; x%b = (h, x%j); x = lnNew[d, τ, x%j] x%b; rest), with fresh names
          if !t.lendCellOK then failU "lnNew: the cell type must be lendable (64-bit integers, lanes, records of them)"
          let (uh, ah, es) ← pOperand env es
          let (un, an, es) ← pOperand env es
          match uh, un with
          | .at _, .at _ => pure ()
          | _, _ => failU "lnNew: its operands are names or numbers (bind an operation first)"
          expectKwU "else"
          let base := x.getD "ln"
          let gen (es : ES) (t : String) (h : Op) : UP ES := do
            recSpan es t r0
            modify fun st => { st with gen := st.gen.push (st.block, es.path.reverse) }
            pure (es.stepLet env t h es.k)
          let tk ← freshName env base
          let es ← gen es tk (.nameI an)
          let ta ← freshName env base
          let es ← gen es ta (.pair ah (.var tk))
          let tS ← freshName env base
          let o3 : Op := .ext (.lnTry (d.shift 0) t (.var 0)) (.var ta)
          let es ← gen es tS o3
          let hd : Expr := .ifeq (.var tS) (.lit 0) Scope.hole Scope.hole
          recSpan es "if" r0
          modify fun st => { st with gen := st.gen.push (st.block, es.path.reverse) }
          let fe ← pExprU env (es.into env hd 0 id)
          let es := es.into env hd 1 Sc.barrier
          let tj ← freshName env base
          let es ← gen es tj (.nameI (.var tk))
          let tb ← freshName env base
          let es ← gen es tb (.pair ah (.var tj))
          let o6 : Op := .ext (.lnNew ((d.shift 0).shift 0) t (.var 0)) (.var tb)
          let (xc, es) ← match x with
            | some x => do let (c, es) ← bindU env es x ix (idxHead o6); pure (some c, es)
            | none => pure (none, es)
          let b := binder xc es.k
          recSpan es (if xc.isSome then b.1 else "_") r0
          if let some x := x then recBind x ix (0 :: es.path)
          let es := es.stepLet env b.1 o6 b.2
          let _ ← eatSymU ";"
          return .let_ (some tk) (.nameI .unit) [un] (.let_ (some ta) (.pair .unit .unit) [uh, .at (.var tk)]
            (.let_ (some tS) (.ext (.lnTry (d.shift 0) t (.var 0)) .unit) [.at (.var ta)]
              (.ifeq (.at (.var tS)) (.at (.lit 0)) fe
                (.let_ (some tj) (.nameI .unit) [.at (.var tk)] (.let_ (some tb) (.pair .unit .unit) [uh, .at (.var tj)]
                  (.let_ xc (.ext (.lnNew ((d.shift 0).shift 0) t (.var 0)) .unit) [.at (.var tb)] (← pExprU env es)))))))
        let (it, es, mul) ← pItemM env es true
        if ← isSymU "(" then failU msgParen
        if let some m := mul then return (← pMulLet env es x ix r0 m (pExprU env))
        let (h, us, as) := match it with
          | .atom a => (Op.atom .unit, [UArg.at a], [a])
          | .op po _ => (po.head, po.args, po.ats)
        -- the binder, after its right-hand side (which still sees the older binding)
        let (xc, es) ← match x with
          | some x => do let (c, es) ← bindU env es x ix (idxHead h); pure (some c, es)
          | none => pure (none, es)
        let b := binder xc es.k
        recSpan es (if xc.isSome then b.1 else "_") r0   -- `_`: a discarded result, not a nested operand
        if let some x := x then recBind x ix (0 :: es.path)
        let es := es.stepLet env b.1 (setAts h as) b.2
        let _ ← eatSymU ";"
        pure (.let_ xc h us (← pExprU env es))
  | .id "case" =>
      bumpU
      let (u, a, es) ← pTermOperand env es
      recSpan es "case" i0
      expectKwU "of"; let _ ← eatSymU "|"
      expectKwU "inl"; recBind (← curName) (← tokPos) (0 :: es.path); let tx ← tokPos; let x ← liftP pNameU; expectSymU "=>"
      let (x, es₁) ← bindU env es x tx
      let e₁ ← pExprU env (es₁.into env (.case a x Scope.hole "" Scope.hole) 0 id)
      let _ ← eatSymU "|"
      expectKwU "inr"; recBind (← curName) (← tokPos) (1 :: es.path); let ty ← tokPos; let y ← liftP pNameU; expectSymU "=>"
      let (y, es₂) ← bindU env es y ty
      let e₂ ← pExprU env (es₂.into env (.case a x Scope.hole y Scope.hole) 1 id)
      pure (.case u x e₁ y e₂)
  | .id "parity" =>
      bumpU
      let (u, a, es) ← pTermOperand env es
      recSpan es "parity" i0
      expectKwU "of"; let _ ← eatSymU "|"
      let two : UP Unit := do
        match (← curU).tk with
        | .num 2 => bumpU
        | t => failU s!"expected 2k, found {t.show}"
      two; let tk ← tokPos; let k ← liftP pNameU; expectSymU "=>"
      noConst k tk
      let hd : Expr := .parity a k Scope.hole Scope.hole
      let ev ← pExprU env (es.into env hd 0 (·.pushI k))
      let _ ← eatSymU "|"
      two; let k' ← liftP pNameU
      if k' != k then failU s!"expected 2{k}+1"
      expectSymU "+"
      match (← curU).tk with
      | .num 1 => bumpU
      | t => failU s!"expected 2{k}+1, found {t.show}"
      expectSymU "=>"
      let od ← pExprU env (es.into env hd 1 (·.pushI k))
      pure (.parity u k ev od)
  | .id "if" =>
      bumpU
      let (u, a, es) ← pTermOperand env es
      expectSymU "="
      let (v, b, es) ← pTermOperand env es
      recSpan es "if" i0
      expectKwU "then"
      let hd : Expr := .ifeq a b Scope.hole Scope.hole
      let yes ← pExprU env (es.into env hd 0 id)
      expectKwU "else"
      pure (.ifeq u v yes (← pExprU env (es.into env hd 1 Sc.barrier)))
  | .id "ifnull" =>
      bumpU
      let (u, a, es) ← pTermOperand env es
      recSpan es "ifnull" i0
      expectKwU "then"
      let e₁ ← pExprU env (es.into env (.ifnull a Scope.hole "" Scope.hole) 0 id)
      expectKwU "else"; recBind (← curName) (← tokPos) (1 :: es.path); let tx ← tokPos; let x ← liftP pNameU; expectSymU "=>"
      let (x, es) ← bindU env es x tx
      pure (.ifnull u e₁ x (← pExprU env (es.into env (.ifnull a Scope.hole x Scope.hole) 1 id)))
  | .id "iflt" =>
      bumpU
      let (u, a, es) ← pTermOperand env es
      expectSymU "<"
      let (v, b, es) ← pTermOperand env es
      recSpan es "iflt" i0
      expectKwU "as"; recBind (← curName) (← tokPos) (0 :: es.path); let tx ← tokPos; let x ← liftP pNameU; expectKwU "then"
      -- an index-binding binder: never renamed; refused if `x` is bound on the path
      let (x, es) ← bindU env es x tx (idx := true)
      let hd : Expr := .iflt a b x Scope.hole Scope.hole
      let lt ← pExprU env (es.into env hd 0 fun s => (s.pushI (x ++ "_d")).pushI x)
      expectKwU "else"
      pure (.iflt u v x lt (← pExprU env (es.into env hd 1 fun s => (s.pushI (x ++ "»e")).pushI x)))
  | .id "cas" =>
      bumpU
      let acq ← eatKwU "acq"
      let rel ← eatKwU "rel"
      let (uw, w, es) ← pTermOperand env es
      let (ue, e, es) ← pTermOperand env es
      expectSymU "->"
      let (uv, v, es) ← pTermOperand env es
      recSpan es "cas" i0
      expectKwU "as"; recBind (← curName) (← tokPos) (0 :: es.path); let iT ← tokPos; let t ← liftP pNameU; expectKwU "then"
      -- `t` is bound in the success branch only (T CT :2838-2839): `fail` keeps the outer names
      let (t, esT) ← bindU env es t iT
      let hd : Expr := .cas acq rel w e v t Scope.hole Scope.hole
      let ok ← pExprU env (esT.into env hd 0 id)
      expectKwU "else"
      pure (.cas acq rel uw ue uv t ok (← pExprU env (es.into env hd 1 id)))
  | .id "casp" =>
      bumpU
      let acq ← eatKwU "acq"
      let rel ← eatKwU "rel"
      let (uw, w, es) ← pTermOperand env es
      expectSymU "("
      let (u0, e0, es) ← pTermOperand env es; expectSymU ","; let (u1, e1, es) ← pTermOperand env es
      expectSymU ")"; expectSymU "->"; expectSymU "("
      let (w0, v0, es) ← pTermOperand env es; expectSymU ","; let (w1, v1, es) ← pTermOperand env es
      expectSymU ")"
      recSpan es "casp" i0
      expectKwU "as"; recBind (← curName) (← tokPos) (0 :: es.path); let iT ← tokPos; let t ← liftP pNameU; expectKwU "then"
      -- `t` is bound in the success branch only (T CT :2895-2923): `fail` keeps the outer names
      let (t, esT) ← bindU env es t iT
      let hd : Expr := .casp acq rel w e0 e1 v0 v1 t Scope.hole Scope.hole
      let ok ← pExprU env (esT.into env hd 0 id)
      expectKwU "else"
      pure (.casp acq rel uw u0 u1 w0 w1 t ok (← pExprU env (es.into env hd 1 id)))
  | .id "ret" =>
      bumpU
      let (u, _, es) ← pTermOperand env es
      recSpan es "ret" i0
      pure (.ret u)
  | .id "tail" =>
      bumpU
      let f ← liftP pNameU
      let (po, es) ← pCallRest env es f (i0 + 1)
      recSpan es "tail" i0
      match po.head, po.args with
      | .call f is _ ts, [u] => pure (.tail f is u ts)
      | _, _ => failU "tail needs a call f(…)"
  | t => failU s!"expected a term (let, case, parity, if, ifnull, cas, casp, ret, tail), found {t.show}"

/-! ## Code blocks, signatures, units -/

/-- `def f[α : κ]{r}(x : σ) : τ`: the signature (body `Scope.hole`) and the scope for the body. -/
def pSigHead (env : Env) : UP (Decl × Sc) := do
  -- the decl kind prefix, as in `Syntax.pDecl`, with `, loop B` and `, ro`
  let kind ← if ← eatKwU "device" then pure DeclKind.device
    else if ← eatKwU "restricted" then do
      expectSymU "["; expectKwU "fuel"; let f ← liftP pNat; expectSymU ","; expectKwU "stack"; let s ← liftP pNat
      let mut lp : Option Nat := none
      let mut ro := false
      if ← eatSymU "," then
        if ← eatKwU "loop" then
          lp := some (← liftP pNat)
          if ← eatSymU "," then expectKwU "ro"; ro := true
        else
          expectKwU "ro"; ro := true
      expectSymU "]"; pure (DeclKind.restricted f s ro lp)
    else pure DeclKind.plain
  expectKwU "def"
  let iName ← tokPos
  let name ← liftP pNameU
  if let some (_, _, l) := (← get).consts.find? (·.1 == name) then
    setPos iName
    failU (msgConstItem name l)
  -- unit mode: the declared block's core name (the loader lists every own block), and its site
  let name ← match (← get).mods with
    | none => pure name
    | some m => do
        let c := ((m.own.find? (·.1 == name)).map (·.2)).getD name
        if c != name then recRen iName name c
        let ts ← liftP (read : Syntax.P (Array Tok))
        let t := ts[iName]?.getD default
        modify fun st => { st with mods := some { m with sites := m.sites ++ [(c, t.line, t.col)] } }
        pure c
  modify fun st => { st with block := name }
  let tps ← if ← eatSymU "[" then do
      let ps ← sepByU (do
        let a ← liftP pNameU
        let κ ← if ← eatSymU ":" then liftP pKind else pure {}
        pure (a, κ)) ","
      expectSymU "]"; pure ps
    else pure []
  -- index binders, as `Syntax.pDecl`: `{swap r, …}` declares `r` swap-flagged
  let ibs ← if ← eatSymU "{" then do
      let is ← sepByU (do let sw ← eatKwU "swap"; let r ← liftP pNameU; pure (r, sw)) ","; expectSymU "}"; pure is
    else pure []
  let idx := ibs.map (·.1)
  let swapIdx := (ibs.filter (·.2)).map (·.1)
  let sc : Sc := { tvs := (tps.map (·.1)).reverse, ivs := idx.reverse.map some }
  expectSymU "("; recBind (← curName) (← tokPos) []; let ix ← tokPos; let x ← liftP pNameU; expectSymU ":"
  noConst x ix
  let at_ ← liftP (pTy env sc); expectSymU ")"
  expectSymU ":"; let rt ← liftP (pTy env sc)
  pure ({ name, tparams := tps.map (·.2), idx, arg := x, argTy := at_, retTy := rt, body := Scope.hole, kind, swapIdx }, sc)

def pDeclU (env : Env) : UP UDecl := do
  let (sig, sc) ← pSigHead env
  expectSymU "="
  let body ← pExprU { env with lib := sig :: env.lib }
    { sc := { sc with cx := some (Scope.start sig) }, ren := [⟨sig.arg, sig.arg, false⟩] }
  pure { name := sig.name, tparams := sig.tparams, idx := sig.idx, arg := sig.arg, argTy := sig.argTy,
         retTy := sig.retTy, body, kind := sig.kind, swapIdx := sig.swapIdx }

/-- A scenario (data for `sce`; nothing of it reaches the `.w`). -/
structure Scenario where
  name     : String
  setup    : String × List At
  threads  : List (String × List At)
  promises : Option Nat := none
  depth    : Option Nat := none
  crash    : Option Nat := none
  live     : Nat := 0
  cert     : Option Nat := none
  deriving Repr, Inhabited

inductive UItem
  | type (n : String) (t : Ty)
  | proto (n : String) (P : Proto)
  | proto2 (n : String) (P : Proto2)
  | scenario (s : Scenario)
  /-- A code block; `live = some none`: `live def`, `some (some S)`: `live[S] def`. -/
  | decl (d : UDecl) (live : Option (Option String))
  /-- An `.i` signature (body `Scope.hole`). -/
  | sig (d : Decl) (live : Option (Option String))

structure UUnit where
  imports : List String := []
  items   : List UItem := []

def UUnit.decls (u : UUnit) : UProg :=
  u.items.filterMap fun | .decl d _ => some d | _ => none

/-- A literal argument (scenarios: literals only in v1). -/
def pLit (cs : List (String × Nat × Nat) := []) : Syntax.P At := do
  let t := (← cur).tk
  match t with
  | .num n => bump; pure (.lit n)
  | .sym "(" => bump; expectSym ")"; pure .unit
  | _ =>
    -- a constant of the file is its number
    match (match t with | .id x => cs.find? (fun (c : String × Nat × Nat) => c.1 == x) | _ => none) with
    | some (_, n, _) => bump; pure (.lit n)
    | none => failP s!"a scenario argument is a literal (a number or ()), found {t.show}"

/-- `f(lit, …)`, as a scenario names a block and its literal arguments. -/
def pLitCall (cs : List (String × Nat × Nat) := []) : Syntax.P (String × List At) := do
  let f ← pNameU
  expectSym "("
  if ← eatSym ")" then return (f, [])
  let as ← sepBy (pLit cs) ","
  expectSym ")"
  pure (f, as)

def pScenario (cs : List (String × Nat × Nat) := []) : Syntax.P Scenario := do
  let name ← pNameU
  expectSym "="; expectSym "{"
  let fields ← sepBy (do
    let k ← match (← cur).tk with
      | .id k => bump; pure k
      | t => failP s!"expected a scenario field (setup, threads, promises, depth, crash, live, cert), found {t.show}"
    expectSym "="
    match k with
    | "setup" => pure (k, some (← pLitCall cs), [], 0)
    | "threads" =>
        expectSym "["
        let ts ← if ← isSym "]" then pure [] else sepBy (pLitCall cs) ","
        expectSym "]"; pure (k, none, ts, 0)
    | "promises" | "depth" | "crash" | "live" | "cert" => pure (k, none, [], ← pNat)
    | _ => failP s!"unknown scenario field '{k}' (setup, threads, promises, depth, crash, live, cert)") ";"
  expectSym "}"
  let get (k : String) := fields.find? (·.1 == k)
  let some (_, some setup, _, _) := get "setup" | failP s!"scenario {name}: no setup = f(…)"
  let some (_, _, threads, _) := get "threads" | failP s!"scenario {name}: no threads = [g(…), …]"
  pure { name, setup, threads, promises := (get "promises").map (·.2.2.2), depth := (get "depth").map (·.2.2.2),
         crash := (get "crash").map (·.2.2.2), live := ((get "live").map (·.2.2.2)).getD 0,
         cert := (get "cert").map (·.2.2.2) }

/-- A type or protocol item may not have a constant's name. -/
def noConstItem (n : String) (ti : Nat) : UP Unit := do
  if let some (_, _, l) := (← get).consts.find? (·.1 == n) then
    setPos ti
    failU (msgConstItem n l)

/-- `const NAME = N` (after `const`): checked against the clash rule, recorded in `USt.consts`
(file-local: not in `Env`). -/
def pConstItem (env : Env) : UP Unit := do
  let ic ← tokPos
  let ts ← liftP (read : Syntax.P (Array Tok))
  let ln := (ts[ic]?.getD default).line
  let n ← match (← curU).tk with
    | .id x => if x == "_" || !validName x then failU msgConstName else do bumpU; pure x
    | _ => failU msgConstName
  let st ← get
  if let some (_, _, l) := st.consts.find? (·.1 == n) then
    setPos ic; failU (msgConstTwice n l)
  if env.lib.any (·.name == n) ||
      (st.mods.map fun m => m.blocks.any (·.1 == n) || m.own.any (·.1 == n)).getD false then
    setPos ic; failU (msgConstBlock n)
  if env.types.any (·.1 == n) || env.protos.any (·.1 == n) || env.protos2.any (·.1 == n) then
    setPos ic; failU (msgConstType n)
  if let some b := st.binds.find? (·.name == n) then
    setPos ic; failU (msgConstVar n b.line)
  expectSymU "="
  let earlier : Option Nat := match (← curU).tk with
    | .id x => (st.consts.find? (·.1 == x)).map (·.2.1)
    | _ => none
  let v ← match (← curU).tk, earlier with
    | .num v, _ => do bumpU; pure v
    | _, some v => do bumpU; pure v
    | _, none => failU msgConstVal
  modify fun st => { st with consts := st.consts ++ [(n, v, ln)] }

/-- One top-level item (`isI`: an interface file, `def` without bodies); `none` for a `const`,
which produces no item. -/
def pTopItem (env : Env) (isI : Bool) : UP (Option UItem × Env) := do
  match (← curU).tk with
  | .id "type" =>
      bumpU; let iN ← tokPos; let n ← liftP pNameU; noConstItem n iN; expectSymU "="; let t ← liftP (pTy env {})
      pure (some (.type n t), env.addType n t)
  | .id "proto" =>
      bumpU; let iN ← tokPos; let n ← liftP pNameU; noConstItem n iN; expectSymU "="
      if ← liftP (atProto2 env) then
        let P ← liftP (pProto2 env); pure (some (.proto2 n P), env.addProto2 n P)
      else
        let P ← liftP (pProto env); pure (some (.proto n P), env.addProto n P)
  | .id "scenario" => bumpU; pure (some (.scenario (← liftP (pScenario (← get).consts))), env)
  | .id "const" => bumpU; pConstItem env; pure (none, env)
  | .id "import" => failU "imports come first, before every item"
  | _ =>
      let live ← if ← eatKwU "live" then do
          if ← eatSymU "[" then
            let s ← liftP pNameU; expectSymU "]"; pure (some (some s))
          else pure (some none)
        else pure none
      unless (← curU).tk == .id "def" || (← curU).tk == .id "device" || (← curU).tk == .id "restricted" do
        failU s!"expected an item (def, live def, type, proto, scenario), found {(← curU).tk.show}"
      if isI then
        let (sig, _) ← pSigHead env
        pure (some (.sig sig live), { env with lib := sig :: env.lib })
      else
        let d ← pDeclU env
        pure (some (.decl d live), { env with lib := elabDecl d :: env.lib })

/-- Run a `UP` parser at token `pos`. -/
def runAt {γ : Type} (p : UP γ) (toks : Array Tok) (st : USt) (pos : Nat) : Except Err (γ × USt × Nat) :=
  match ((p.run st).run toks).run pos with
  | .ok ((x, st'), pos') => .ok (x, st', pos')
  | .error e => .error e

/-- Does token `t` start a top-level item (for resynchronising after an error)?  `def`, `type`, `proto` are
keywords anywhere; `live`, `scenario`, `import` and `const` only at column 1. -/
def startsItem (t : Tok) : Bool :=
  match t.tk with
  | .id "def" | .id "type" | .id "proto" => true
  | .id "live" | .id "scenario" | .id "import" | .id "const" => t.col == 1
  | .eof => true
  | _ => false

/-- A parsed unit: its items, the item start positions, the span table, every parse error (parsing resumes at
the next item after an error), and the environment its `type`/`proto` items build. -/
structure UParsed where
  unit   : UUnit
  itemAt : List (Nat × Nat)
  spans  : Array Span
  errs   : List Err
  env    : Env
  binds  : Array Bind := #[]
  /-- Renamed tokens and generated binders (`UDiag`'s map-back, `DocU`'s tooltips). -/
  renAt  : Array RenAt := #[]
  /-- The core nodes a desugaring made: (block, path). -/
  gen    : Array (String × List Nat) := #[]

/-- Parse a whole `.u` (or `.i`) file, continuing after errors. -/
def parseUnitAll (s : String) (env : Env := {}) (isI : Bool := false) : UParsed :=
  match ulex s with
  | .error e => { unit := {}, itemAt := [], spans := #[], errs := [e], env }
  | .ok (toks, ends) =>
    let tokAt (i : Nat) : Tok := toks[i]?.getD (toks.back?.getD default)
    -- imports
    let rec imps (pos : Nat) (acc : List String) (fuel : Nat) : Except Err (List String × Nat) :=
      match fuel with
      | 0 => .ok (acc.reverse, pos)
      | f + 1 =>
        if (tokAt pos).tk == .id "import" then
          match runAt (liftP pNameU) toks {} (pos + 1) with
          | .ok (n, _, pos') => imps pos' (n :: acc) f
          | .error e => .error e
        else .ok (acc.reverse, pos)
    let rec resync (i : Nat) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => i
      | f + 1 => if startsItem (tokAt i) then i else resync (i + 1) f
    let rec items (pos : Nat) (env : Env) (st : USt) (acc : List UItem) (at_ : List (Nat × Nat)) (errs : List Err)
        (fuel : Nat) : UParsed :=
      match fuel with
      | 0 => { unit := { items := acc.reverse }, itemAt := at_.reverse, spans := st.spans, errs := errs.reverse, env := env, binds := st.binds,
               renAt := st.renAt, gen := st.gen }
      | f + 1 =>
        let t := tokAt pos
        if t.tk == .eof then
          { unit := { items := acc.reverse }, itemAt := at_.reverse, spans := st.spans, errs := errs.reverse, env := env, binds := st.binds,
            renAt := st.renAt, gen := st.gen }
        else
          match runAt (pTopItem env isI) toks st pos with
          | .ok ((some it, env'), st', pos') => items pos' env' st' (it :: acc) ((t.line, t.col) :: at_) errs f
          | .ok ((none, env'), st', pos') => items pos' env' st' acc at_ errs f
          | .error e => items (resync (pos + 1) toks.size) env st acc at_ (e :: errs) f
    match imps 0 [] toks.size with
    | .error e =>
        let r := items (resync 1 toks.size) env { ends } [] [] [e] toks.size
        r
    | .ok (is, pos) =>
        let r := items pos env { ends } [] [] [] toks.size
        { r with unit := { r.unit with imports := is } }

/-- The first error, or the parsed unit. -/
def parseUnit (s : String) (env : Env := {}) (isI : Bool := false) : Except Err UParsed :=
  let r := parseUnitAll s env isI
  match r.errs with
  | e :: _ => .error e
  | [] => .ok r

/-! ## The unit mode -/

/-- A name of the mangled form's prefix (`_` then a digit), refused in unit mode (N4). -/
def mangledLike (s : String) : Bool :=
  match s.toList with
  | '_' :: c :: _ => c.isDigit
  | _ => false

def msgN4 (s : String) : String :=
  s!"'{s}': in a unit, a name may not begin with `_` and a digit, and a «…» name may not contain `.`"

/-- An interface, module or unit name: a plain identifier (§2.1, §3.1). -/
def pPlainName : Syntax.P String := do
  match (← cur).tk with
  | .id s => if validName s && !mangledLike s then do bump; pure s else failP s!"'{s}' is not a plain name"
  | t => failP s!"expected a name, found {t.show}"

/-- A `.i`/`.u` file's header and imports (§3.1). -/
structure Header where
  isI     : Bool := false
  name    : String := ""
  impls   : List String := []
  imports : List String := []
  /-- `from J import x, …` -/
  froms   : List (String × List String) := []
  deriving Repr, Inhabited, BEq

/-- `interface N` or `module N [implements I, …]`, then the import lines.  `generic` and `module N =` are reserved
(M3). -/
def pHeader : Syntax.P Header := do
  let isI ← match (← cur).tk with
    | .id "interface" => do bump; pure true
    | .id "module" => do bump; pure false
    | .id "generic" => failP "`generic` is reserved for generic modules (a later stage, M3)"
    | t => failP s!"a file of a unit begins with `interface N` or `module N`, found {t.show}"
  let name ← pPlainName
  if !isI && (← isSym "=") then failP "`module N = …` (an instance) is reserved for generic modules (M3)"
  let impls ← if !isI && (← eatKw "implements") then sepBy pPlainName "," else pure []
  let rec imps (h : Header) (fuel : Nat) : Syntax.P Header := do
    match fuel with
    | 0 => pure h
    | f + 1 =>
      match (← cur).tk with
      | .id "import" => do
          bump; let xs ← sepBy pPlainName ","; imps { h with imports := h.imports ++ xs } f
      | .id "from" => do
          bump; let j ← pPlainName; expectKw "import"; let xs ← sepBy pNameU ","
          imps { h with froms := h.froms ++ [(j, xs)] } f
      | _ => pure h
  imps { isI, name, impls } 100000

/-- The header of a source, if it has one. -/
def headerOf (s : String) : Except Err Header := do
  let (toks, _) ← ulex s
  match (pHeader.run toks).run 0 with
  | .ok (h, _) => .ok h
  | .error e => .error e

/-- (§15.1 N6) Words the type and protocol syntax reads in context (a python scan of Syntax and USyntax for
`.id "…"`, `eatKw`, `expectKw` that are not keywords; the kind flags), and the fixed-width type names. -/
def ctxWords : List String :=
  ["Array", "Blk", "Bus", "Cap", "Code", "Dev", "EPair", "Int", "Irq", "Loc", "Pair", "Ptr", "Reg", "Share",
   "ThreadId", "Tok", "Unit", "Void", "Word", "atom", "bor", "const", "copy", "dev", "device", "epoch", "from", "frz",
   "fuel", "generic", "ghost", "implements", "import", "ini", "insens", "interface", "k", "k0", "k1", "lends",
   "lendsDown", "live", "local", "loop", "module", "noOwn", "noWord", "none", "norepeat", "own", "pair", "plain",
   "private", "pub", "rd", "re", "recover", "restricted", "ro", "robust", "rw", "scenario", "share", "stack", "stride",
   "ticket", "true", "wo", "word"]

def isCtxWord (n : String) : Bool :=
  ctxWords.contains n || (fixOfName n).isSome || (n.startsWith "Lanes" && (fixOfName (n.drop 5).toString).isSome)

/-- (§5.2, §5.4) The unit-mode token pass, from token `p0` (the first item) on:
- N4: a `«…»` name containing `.`, or a name beginning `_` and a digit, is an error;
- fusion: `J.y` (no space; `J` one of `ifs`, the visible interfaces; `y` a name) becomes the one token `«J.y»`;
- the index-alias rewrite: a use `N(τ, …){i, …}` or `N{i, …}` of an index alias (`ialias`: visible spellings, plus
  the file's own, which may not be used before their `type` item) becomes `«N»»(τ, …, Int[i], …)`, every new token
  at `N`'s position.  `«N»»` cannot be written in source (a `«…»` ends at the first `»`). -/
def prepTokens (toks : Array Tok) (ends : Array (Nat × Nat)) (p0 : Nat) (ifs ialias : List String)
    (consts : List (String × Nat) := []) :
    Except Err (Array Tok × Array (Nat × Nat) × List (Nat × Nat × String × Nat) × List (String × Nat × Nat)) := do
  let tokAt (ts : Array Tok) (i : Nat) : Tok := ts[i]?.getD (ts.back?.getD default)
  let name? (t : Tok) : Option String := match t.tk with | .id n => some n | .qid n => some n | _ => none
  -- N4 and fusion
  let mut ts : Array Tok := toks.extract 0 p0
  let mut es : Array (Nat × Nat) := ends.extract 0 p0
  let mut i := p0
  for _ in [0:toks.size] do
    if i ≥ toks.size then break
    let t := tokAt toks i
    match t.tk with
    | .qid s => if s.any (· == '.') then throw ⟨t.line, t.col, msgN4 s⟩ else pure ()
    | .id s => if mangledLike s then throw ⟨t.line, t.col, msgN4 s⟩ else pure ()
    | _ => pure ()
    let t1 := tokAt toks (i + 1)
    let t2 := tokAt toks (i + 2)
    let adj (a : Nat) (b : Tok) : Bool := ends[a]? == some (b.line, b.col)
    let yname : Option String := match t2.tk with | .id y => some y | .qid y => some y | _ => none
    match t.tk, t1.tk, yname with
    | .id j, .sym ".", some y =>
        if ifs.contains j && adj i t1 && adj (i + 1) t2 then
          if y.any (· == '.') then throw ⟨t2.line, t2.col, msgN4 y⟩
          ts := ts.push ⟨.qid (j ++ "." ++ y), t.line, t.col⟩
          es := es.push (ends[i + 2]?.getD (t2.line, t2.col))
          i := i + 3
        else
          ts := ts.push t; es := es.push (ends[i]?.getD (t.line, t.col)); i := i + 1
    | _, _, _ =>
      ts := ts.push t; es := es.push (ends[i]?.getD (t.line, t.col)); i := i + 1
  -- (§15.2, S2) clause labels in `proto N = <L: c, …; …>` items: each `L :` is deleted; in the literal's
  -- transitions and `lends`/`lendsDown`/`recover`, `L` becomes the clause index; elsewhere `N.L` is a constant (the
  -- clause's value; a family label there is refused)
  let mut labels : List (String × Nat × Nat) := []     -- own label constants `N.L` (value, line), exported
  let mut famLabels : List String := []                -- `N.L` of family clauses
  let mut cs0 : List (String × Nat × Nat) := []        -- `N.L` ↦ value, from the token index after the item
  let mut ts1 : Array Tok := ts.extract 0 p0
  let mut es1 : Array (Nat × Nat) := es.extract 0 p0
  let mut q := p0
  for _ in [0:ts.size] do
    if q ≥ ts.size then break
    let t := tokAt ts q
    let isProtoItem := t.tk == .id "proto" && t.col == 1 && (tokAt ts (q + 2)).tk == .sym "=" && (tokAt ts (q + 3)).tk == .sym "<"
    if !isProtoItem then
      ts1 := ts1.push t; es1 := es1.push (es[q]?.getD (t.line, t.col)); q := q + 1
    else
      let pn := match (tokAt ts (q + 1)).tk with | .id n => n | .qid n => n | _ => ""
      for j in [q:q + 4] do
        ts1 := ts1.push (tokAt ts j); es1 := es1.push (es[j]?.getD ((tokAt ts j).line, (tokAt ts j).col))
      q := q + 4
      -- the clause part: labels, clause index, value
      let mut ci := 0
      let mut atStart := true
      let mut clause : List Tk := []
      let mut lbl : Option (String × Tok) := none
      let mut here : List (String × Nat) := []
      let finishClause (lbl : Option (String × Tok)) (clause : List Tk) (ci : Nat) :
          Option (String × Nat × Option Nat × Tok) :=
        lbl.map fun (l, lt) =>
          let body := clause.filter (· != .sym "!")
          (l, ci, (match body with | [.num n] => some n | _ => none), lt)
      let mut done := false
      for _ in [0:ts.size] do
        if done || q ≥ ts.size then break
        let t := tokAt ts q
        let t1 := tokAt ts (q + 1)
        match t.tk, t1.tk with
        | .id l, .sym ":" =>
            if atStart then
              if isCtxWord l then throw ⟨t.line, t.col, s!"'{l}' is a word the protocol syntax reads; a state label cannot have that name"⟩
              if consts.any (·.1 == l) || (List.range ts.size).any (fun j => (tokAt ts j).tk == .id "const" && (tokAt ts j).col == 1 && name? (tokAt ts (j + 1)) == some l) then
                throw ⟨t.line, t.col, s!"label {l} has the name of a constant (one short-name namespace, N1)"⟩
              lbl := some (l, t); atStart := false; q := q + 2
            else
              ts1 := ts1.push t; es1 := es1.push (es[q]?.getD (t.line, t.col)); clause := clause ++ [t.tk]; q := q + 1
        | .sym s, _ =>
            if s == "," || s == ";" || s == ">" then
              if let some (l, ix, v, lt) := finishClause lbl clause ci then
                if here.any (·.1 == l) then throw ⟨lt.line, lt.col, s!"label {l} is used twice in protocol {pn}"⟩
                here := here ++ [(l, ix)]
                match v with
                | some n => labels := labels ++ [(pn ++ "." ++ l, n, lt.line)]
                | none => famLabels := famLabels ++ [pn ++ "." ++ l]
              ci := ci + 1; clause := []; lbl := none; atStart := true
              if s != "," then done := true
            else clause := clause ++ [t.tk]
            ts1 := ts1.push t; es1 := es1.push (es[q]?.getD (t.line, t.col)); q := q + 1
        | _, _ =>
            atStart := false
            ts1 := ts1.push t; es1 := es1.push (es[q]?.getD (t.line, t.col)); clause := clause ++ [t.tk]; q := q + 1
      -- the rest of the literal (transitions and flags): a label is its clause index
      let mut d := 0
      for _ in [0:ts.size] do
        if q ≥ ts.size then break
        let t := tokAt ts q
        if (tokAt ts (q - 1)).tk == .sym ">" && d == 0 && q > 0 && (ts1.back?.map (·.tk)) == some (.sym ">") then break
        let t' : Tok := match t.tk with
          | .id l => match here.find? (·.1 == l) with
            | some (_, i) => ⟨.num i, t.line, t.col⟩
            | none => t
          | _ => t
        match t.tk with
        | .sym "<" => d := d + 1
        | .sym ">" => if d > 0 then d := d - 1
        | _ => pure ()
        ts1 := ts1.push t'; es1 := es1.push (es[q]?.getD (t.line, t.col)); q := q + 1
        if t.tk == .sym ">" && d == 0 then break
      for (l, n, _) in labels do
        if l.startsWith (pn ++ ".") then cs0 := (l, n, ts1.size) :: cs0
  ts := ts1
  es := es1
  -- (S2) `P.L` with `P` a labelled protocol (own, or visible through the constants) is one token
  let lprotos : List String := (cs0.map (·.1) ++ famLabels ++ consts.map (·.1)).filterMap fun n =>
    match n.splitOn "." with
    | [] | [_] => none
    | ps => some (".".intercalate ps.dropLast)
  let mut ts2f : Array Tok := ts.extract 0 p0
  let mut es2f : Array (Nat × Nat) := es.extract 0 p0
  let mut r := p0
  -- the new index of each old token index (fusion only shrinks), for the positions recorded in `cs0`
  let mut nidx : Array Nat := (Array.range (ts.size + 1))
  for _ in [0:ts.size] do
    if r ≥ ts.size then break
    nidx := nidx.set! r ts2f.size
    let t := tokAt ts r
    let t1 := tokAt ts (r + 1)
    let t2 := tokAt ts (r + 2)
    let adj (a : Nat) (b : Tok) : Bool := es[a]? == some (b.line, b.col)
    match name? t, t1.tk, t2.tk with
    | some pnm, .sym ".", .id l =>
        if lprotos.contains pnm && adj r t1 && adj (r + 1) t2 then
          ts2f := ts2f.push ⟨.qid (pnm ++ "." ++ l), t.line, t.col⟩
          es2f := es2f.push (es[r + 2]?.getD (t2.line, t2.col))
          nidx := (nidx.set! (r + 1) (ts2f.size - 1)).set! (r + 2) (ts2f.size - 1)
          r := r + 3
        else
          ts2f := ts2f.push t; es2f := es2f.push (es[r]?.getD (t.line, t.col)); r := r + 1
    | _, _, _ =>
      ts2f := ts2f.push t; es2f := es2f.push (es[r]?.getD (t.line, t.col)); r := r + 1
  nidx := nidx.set! ts.size ts2f.size
  cs0 := cs0.map fun (n, v, f) => (n, v, nidx[f]?.getD f)
  ts := ts2f
  es := es2f
  -- the file's own index aliases: `type N … {` before the `=`, with the index of `N`
  let mut own : List (String × Nat) := []
  for k in [p0:ts.size] do
    let t := tokAt ts k
    if t.tk == .id "type" && t.col == 1 then
      match (tokAt ts (k + 1)).tk with
      | .id n | .qid n =>
          let mut j := k + 2
          let mut idx := false
          for _ in [0:ts.size] do
            match (tokAt ts j).tk with
            | .sym "=" | .eof => break
            | .sym "{" => idx := true; break
            | _ => j := j + 1
          if idx then own := own ++ [(n, k + 1)]
      | _ => pure ()
  -- (§15.1) constants: own ones (`const N = V` at column 1) from their declaration on, and the visible imported ones
  -- everywhere, become their number, one token for one token; refused (N7) where a protocol literal takes clause
  -- indices (its transitions, `lends`, `lendsDown`, `recover`); an own constant may not be a contextual word (N6)
  -- is the `<` at `k` a protocol literal (a `;` at its level before its matching `>`)?
  let isLit (k : Nat) : Bool := Id.run do
    let mut d := 0
    let mut j := k + 1
    for _ in [0:ts.size] do
      match (tokAt ts j).tk with
      | .eof => return false
      | .sym "<" => d := d + 1
      | .sym ">" => if d == 0 then return false else d := d - 1
      | .sym ";" => if d == 0 then return true
      | _ => pure ()
      j := j + 1
    return false
  let mut cs : List (String × Nat × Nat) := consts.map (fun (n, v) => (n, v, 0)) ++ cs0
  let mut rw : List (Nat × Nat × String × Nat) := []
  let mut lit := false
  let mut part := 0
  let mut inIdx := false
  for k in [p0:ts.size] do
    let t := tokAt ts k
    match t.tk with
    | .sym "<" => if !lit && isLit k then lit := true; part := 0
    | .sym ";" => if lit && !inIdx then part := part + 1
    | .sym ">" => if lit && !inIdx then lit := false
    | .sym ")" => if inIdx then inIdx := false
    | .id w =>
        if lit && part == 2 && (w == "lends" || w == "lendsDown" || w == "recover") then inIdx := true
    | _ => pure ()
    if t.tk == .id "const" && t.col == 1 then
      match name? (tokAt ts (k + 1)), (tokAt ts (k + 2)).tk with
      | some n, .sym "=" =>
          if isCtxWord n then throw ⟨t.line, t.col, s!"'{n}' is a word the type and protocol syntax reads; a constant in a unit cannot have that name"⟩
          let v? : Option Nat := match (tokAt ts (k + 3)).tk with
            | .num v => some v
            | .id m | .qid m => (cs.find? fun (x, _, f) => x == m && f ≤ k + 3).map (·.2.1)
            | _ => none
          if let some v := v? then cs := (n, v, k + 4) :: cs
      | _, _ => pure ()
    let declName := k > 0 && (tokAt ts (k - 1)).tk == .id "const" && (tokAt ts (k - 1)).col == 1
    match name? t with
    | some n =>
        if famLabels.contains n then
          throw ⟨t.line, t.col, s!"{n} names a family of states, not one state: only a single-state clause's label is a value"⟩
        match cs.find? fun (x, _, f) => x == n && f ≤ k with
        | some (_, v, _) =>
            -- (B3) a constant or label named `Line` leaves the built-in type `Line[l]` alone
            if !declName && !((n == "Line" || n == "Lent") && (tokAt ts (k + 1)).tk == .sym "[") then
              if lit && (part == 1 || inIdx) then
                throw ⟨t.line, t.col, s!"'{n}' is a constant: transitions, lends, lendsDown and recover name families by index or by label, not by a constant"⟩
              ts := ts.set! k ⟨.num v, t.line, t.col⟩
              rw := (t.line, t.col, n, v) :: rw
        | none => pure ()
    | none => pure ()
  -- the index-alias rewrite
  -- the token groups between `o` and its matching `c` (from just after `o` at `k`), split at top-level commas
  let groups (k : Nat) (_o c : String) : Option (List (List Tok) × Nat) := Id.run do
    let mut gs : List (List Tok) := []
    let mut cur : List Tok := []
    let mut d := 0
    let mut j := k
    for _ in [0:ts.size] do
      let t := tokAt ts j
      match t.tk with
      | .eof => return none
      | .sym s =>
          if d == 0 && s == c then return some ((gs ++ [cur]).filter (fun g => !g.isEmpty), j + 1)
          else if d == 0 && s == "," then gs := gs ++ [cur]; cur := []
          else
            if s == "(" || s == "[" || s == "{" then d := d + 1
            if (s == ")" || s == "]" || s == "}") && d > 0 then d := d - 1
            cur := cur ++ [t]
      | _ => cur := cur ++ [t]
      j := j + 1
    return none
  let mut ts2 : Array Tok := ts.extract 0 p0
  let mut es2 : Array (Nat × Nat) := es.extract 0 p0
  let mut k := p0
  for _ in [0:ts.size] do
    if k ≥ ts.size then break
    let t := tokAt ts k
    let prevType := k > 0 && (tokAt ts (k - 1)).tk == .id "type"
    let isAlias : Bool := match name? t with
      | some n => !prevType && (ialias.contains n || own.any (·.1 == n))
      | none => false
    if !isAlias then
      ts2 := ts2.push t; es2 := es2.push (es[k]?.getD (t.line, t.col)); k := k + 1
    else
      let n := (name? t).getD ""
      if let some (_, d) := own.find? (·.1 == n) then
        if k < d then throw ⟨t.line, t.col, s!"'{n}' is an index alias declared later (line {(tokAt ts d).line}); declare it before its use"⟩
      let (tys, k1) ← if (tokAt ts (k + 1)).tk == .sym "(" then
          match groups (k + 2) "(" ")" with
          | some g => pure g
          | none => throw ⟨t.line, t.col, s!"'{n}(…': unbalanced brackets"⟩
        else pure ([], k + 1)
      unless (tokAt ts k1).tk == Tk.sym "{" do
        throw ⟨t.line, t.col, "'" ++ n ++ "' takes index arguments: " ++ n ++ "{…}"⟩
      let (ixs, k2) ← match groups (k1 + 1) "{" "}" with
        | some g => pure g
        | none => throw ⟨t.line, t.col, "'" ++ n ++ "{…': unbalanced brackets"⟩
      let e := es[k]?.getD (t.line, t.col)
      let at_ (tk : Tk) : Tok := ⟨tk, t.line, t.col⟩
      let mut out : List Tok := [at_ (.qid (n ++ "»")), at_ (.sym "(")]
      let args : List (List Tok) := tys ++ ixs.map fun g => [at_ (.id "Int"), at_ (.sym "[")] ++ g ++ [at_ (.sym "]")]
      let mut first := true
      for g in args do
        if !first then out := out ++ [at_ (.sym ",")]
        out := out ++ g
        first := false
      out := out ++ [at_ (.sym ")")]
      for o in out do
        ts2 := ts2.push o; es2 := es2.push e
      k := k2
  return (ts2, es2, rw, labels)

/-- `ts ++ ts.map (qualified)` for the entries `new` has beyond `old`, the short spelling first (so `showProto`
finds it first, §15.3 of the design), then everything `old` had. -/
def qualifyNew {α : Type} (self : String) (old new : List (String × α)) : List (String × α) :=
  let k := new.length - old.length
  let added := new.take k
  added ++ added.map (fun (n, x) => (self ++ "." ++ n, x)) ++ new.drop k

/-- `startsItem`, plus `private` and `from` at column 1 (unit mode). -/
def startsItemM (t : Tok) : Bool :=
  startsItem t || (match t.tk with | .id "private" | .id "from" => t.col == 1 | _ => false)

/-- (§3.3, §5.4) One top-level item in unit mode, after an optional `private` (refused in an interface). -/
def pTopItemM1 (env : Env) (m : ModCtx) : UP (Option UItem × Env) := do
  match (← curU).tk with
  | .id "type" =>
      let save ← tokPos
      bumpU
      let iN ← tokPos
      let n ← liftP pNameU
      noConstItem n iN
      if ← isSymU ":" then failU "`type N : κ` (an opaque type) is reserved for a later stage (M2)"
      if (← isSymU "(") || (← isSymU "{") then
        let tvs ← if ← eatSymU "(" then do
            let xs ← sepByU (liftP pNameU) ","; expectSymU ")"; pure xs
          else pure []
        let ivs ← if ← eatSymU "{" then do
            let xs ← sepByU (liftP pNameU) ","; expectSymU "}"; pure xs
          else pure []
        expectSymU "="
        let body ← liftP (pTy env ({ tvs := tvs.reverse, ivs := ivs.reverse.map some } : Sc))
        let nt := tvs.length
        let f : List Ty → Ty := fun ts =>
          let tys := ts.take nt
          let ixs : List Idx := (ts.drop nt).map fun t => match t with | .intS i => i | _ => .lit 0
          substTs tys.reverse 0 0 (instT ixs.reverse 0 body)
        let key := if ivs.isEmpty then n else n ++ "»"
        let ar := nt + ivs.length
        let add (e : Env) (k : String) : Env := { e with types := (k, ar, f) :: e.types }
        pure (none, add (add env (m.self ++ "." ++ key)) key)
      else
        setPos save
        let (it, env') ← pTopItem env m.isI
        pure (it, { env' with types := qualifyNew m.self env.types env'.types })
  | .id "proto" =>
      let (it, env') ← pTopItem env m.isI
      pure (it, { env' with protos := qualifyNew m.self env.protos env'.protos,
                            protos2 := qualifyNew m.self env.protos2 env'.protos2 })
  | .id "live" =>
      if m.isI then failU "an interface holds no `live` annotation: it belongs to the root module"
      pTopItem env false
  | .id "scenario" =>
      if m.isI then failU "an interface holds no scenario: scenarios belong to the root module"
      let p0 ← tokPos
      let (it, env') ← pTopItem env false
      match it with
      | some (.scenario sc) =>
          let r (f : String) : Option String := (m.blocks.find? (·.1 == f)).map (·.2)
          match r sc.setup.1, sc.threads.mapM (fun (g, xs) => (r g).map (·, xs)) with
          | some s, some ths => pure (some (.scenario { sc with setup := (s, sc.setup.2), threads := ths }), env')
          | _, _ =>
              setPos p0
              failU s!"scenario {sc.name}: a block it names is not visible here"
      | it => pure (it, env')
  | .id "def" | .id "device" | .id "restricted" =>
      if m.isI then
        -- an interface `def` is a signature, or (with `= body`) a full definition (§3.3)
        let st0 ← get
        let p0 ← tokPos
        let _ ← pSigHead env
        let body ← isSymU "="
        set st0
        setPos p0
        if body then
          let d ← pDeclU env
          pure (some (.decl d none), { env with lib := elabDecl d :: env.lib })
        else pTopItem env true
      else pTopItem env false
  | _ => pTopItem env m.isI

def pTopItemM (env : Env) : UP (Option UItem × Env) := do
  let some m := (← get).mods | pTopItem env false
  if (← curU).tk == .id "private" then
    if m.isI then failU "an interface has no private items: every item of an interface is exported"
    bumpU
    match (← curU).tk with
    | .id "def" | .id "device" | .id "restricted" | .id "type" | .id "proto" | .id "live" => pTopItemM1 env m
    | t => failU s!"expected an item after private (def, type, proto), found {t.show}"
  else pTopItemM1 env m

/-- A unit-mode parse: the header, and the items parsed with `USt.mods := some m`. -/
structure UParsedM where
  header : Header
  r      : UParsed
  /-- each own block's core name with its name token's position -/
  sites  : List (String × Nat × Nat)
  /-- the file's own constants (name, value, line) -/
  consts : List (String × Nat × Nat) := []

/-- Parse a `.i`/`.u` file of a unit: header, imports, the token pass (`ifs`: the interfaces the file
can name; `ialias`: the index-alias spellings it can use), then the items in unit mode, continuing after errors. -/
def parseFileM (s : String) (env : Env) (m : ModCtx) (ifs ialias : List String) (consts : List (String × Nat) := []) :
    UParsedM :=
  let fail (h : Header) (e : Err) : UParsedM :=
    { header := h, r := { unit := {}, itemAt := [], spans := #[], errs := [e], env }, sites := [] }
  match ulex s with
  | .error e => fail default e
  | .ok (toks0, ends0) =>
    match (pHeader.run toks0).run 0 with
    | .error e => fail default e
    | .ok (h, p0) =>
      match prepTokens toks0 ends0 p0 ifs ialias consts with
      | .error e => fail h e
      | .ok (toks, ends, rw, labels) =>
        -- a parse error at a constant's token names the constant (§15.1)
        let fixErr (e : Err) : Err := match rw.find? fun (l, c, _, _) => l == e.line && c == e.col with
          | some (_, _, n, v) => { e with msg := e.msg.replace s!"'{v}'" s!"'{n}' (a constant, {v})" }
          | none => e
        let tokAt (i : Nat) : Tok := toks[i]?.getD (toks.back?.getD default)
        let rec resync (i : Nat) (fuel : Nat) : Nat :=
          match fuel with
          | 0 => i
          | f + 1 => if startsItemM (tokAt i) then i else resync (i + 1) f
        let done (env : Env) (st : USt) (acc : List UItem) (at_ : List (Nat × Nat)) (errs : List Err) : UParsedM :=
          { header := h,
            r := { unit := { imports := h.imports, items := acc.reverse }, itemAt := at_.reverse, spans := st.spans,
                   errs := errs.reverse.map fixErr, env, binds := st.binds, renAt := st.renAt, gen := st.gen },
            sites := (st.mods.map (·.sites)).getD [], consts := st.consts ++ labels }
        let rec items (pos : Nat) (env : Env) (st : USt) (acc : List UItem) (at_ : List (Nat × Nat))
            (errs : List Err) (fuel : Nat) : UParsedM :=
          match fuel with
          | 0 => done env st acc at_ errs
          | f + 1 =>
            let t := tokAt pos
            if t.tk == .eof then done env st acc at_ errs
            else
              match runAt (pTopItemM env) toks st pos with
              | .ok ((some it, env'), st', pos') => items pos' env' st' (it :: acc) ((t.line, t.col) :: at_) errs f
              | .ok ((none, env'), st', pos') => items pos' env' st' acc at_ errs f
              | .error e => items (resync (pos + 1) toks.size) env st acc at_ (e :: errs) f
        items p0 env { ends, mods := some m } [] [] [] toks.size

/-- The blocks a unit-mode file declares, in order, each with whether it is written `private`: every
`def` token starts a block (`def` is a keyword), and it is private when the nearest column-1 token before it is
`private`.  For the loader's tables, before the file is parsed. -/
def declNamesM (s : String) : List (String × Bool) :=
  match ulex s with
  | .error _ => []
  | .ok (toks, _) =>
    let ts := toks.toList
    let rec go (l : List Tok) (lastCol1 : Option Tk) (acc : List (String × Bool)) (fuel : Nat) : List (String × Bool) :=
      match fuel, l with
      | 0, _ | _, [] => acc.reverse
      | f + 1, t :: rest =>
        let last := if t.col == 1 then some t.tk else lastCol1
        match t.tk, rest with
        | .id "def", n :: rest' =>
            let nm := match n.tk with | .id x => x | .qid x => x | _ => ""
            let priv := t.col != 1 && lastCol1 == some (.id "private")
            go rest' last (if nm.isEmpty then acc else (nm, priv) :: acc) f
        | _, _ => go rest last acc f
    go ts none [] (ts.length + 1)

/-- Run a parser on a whole string (to the end of the input). -/
def runU {γ : Type} (p : UP γ) (s : String) : Except Err (γ × USt) := do
  let (toks, ends) ← ulex s
  let q : UP γ := do
    let x ← p
    match (← curU).tk with
    | .eof => pure x
    | t => failU s!"unexpected {t.show} after the end"
  match runAt q toks { ends } 0 with
  | .ok (x, st, _) => .ok (x, st)
  | .error e => .error e

/-! ## Entry points (cldoc `syntax=u`): parse, then elaborate -/

/-- A program (code blocks, with `type`/`proto` items naming things for what follows), elaborated. -/
def parseProgE (s : String) (env : Env := {}) : Except Err Prog :=
  (parseUnit s env).map fun r => elabProg r.unit.decls

def parseProgEnvE (s : String) (env : Env := {}) : Except Err (Prog × Env) :=
  (parseUnit s env).map fun r => (elabProg r.unit.decls, r.env)

/-- One code block, elaborated. -/
def parseDeclE (s : String) (env : Env := {}) : Except Err Decl := do
  let r ← parseUnit s env
  match r.unit.decls with
  | [d] => pure (elabDecl d)
  | _ => .error ⟨1, 1, "expected exactly one code block"⟩

/-- A term (at counter 0), elaborated. -/
def parseExprU (s : String) (env : Env := {}) (idx : List String := []) : Except Err UExpr :=
  (runU (pExprU env { sc := { ivs := idx.reverse.map some } }) s).map (·.1)

def parseExprE (s : String) (env : Env := {}) (idx : List String := []) : Except Err Expr :=
  (parseExprU s env idx).map (elabT 0)

/-- An operation whose operands are atoms (`as=Op`); a nested operation is refused. -/
def parseOpE (s : String) (env : Env := {}) (idx : List String := []) : Except Err Op := do
  let ((it, _), _) ← runU (pItem env { sc := { ivs := idx.reverse.map some } }) s
  match it with
  | .atom a => pure (.atom a)
  | .op po _ =>
      if po.args.all (fun | .at _ => true | .op _ _ => false) then pure (setAts po.head po.ats)
      else .error ⟨1, 1, "type= and as=Op need an operation whose operands are atoms (a nested operation becomes a let «%k»): write a let"⟩

def parseTyE (s : String) (env : Env := {}) (idx : List String := []) : Except Err Ty := parseTy s env idx

/-! ## `--print-elab`: the elaborated `.w` with `-- line:col` on every node that has a source span -/

def spanAt (sp : List Span) (block : String) (path : List Nat) : Option Span :=
  sp.find? fun s => s.block == block && s.path == path

def posNote (sp : List Span) (block : String) (path : List Nat) : String :=
  match spanAt sp block path with
  | some s => s!"  -- {s.line}:{s.col}"
  | none => ""

/-- A copy of `Syntax.showExprLines` that also follows the node path and appends the source position. -/
def elabLines (env : Env) (sp : List Span) (blk : String) (sc : Sc) (d : Nat) (path : List Nat) :
    Expr → List (Nat × String)
  | .let_ x op e =>
      (d, "let " ++ nameStr x ++ " = " ++ showOp env sc op ++ posNote sp blk path) ::
        elabLines env sp blk (sc.step env.lib (.let_ x op e) 0 (afterOp · x op)) d (path ++ [0]) e
  | .split a x y e =>
      (d, "let (" ++ nameStr x ++ ", " ++ nameStr y ++ ") = " ++ showAt a ++ posNote sp blk path) ::
        elabLines env sp blk (sc.step env.lib (.split a x y e) 0 id) d (path ++ [0]) e
  | .unpack a i x e =>
      (d, "let <" ++ nameStr i ++ ", " ++ nameStr x ++ "> = unpack " ++ showAt a ++ posNote sp blk path) ::
        elabLines env sp blk (sc.step env.lib (.unpack a i x e) 0 (·.pushI i)) d (path ++ [0]) e
  | .unpackT a al x e =>
      (d, "let <[" ++ nameStr al ++ "], " ++ nameStr x ++ "> = unpack " ++ showAt a ++ posNote sp blk path) ::
        elabLines env sp blk ((sc.pushT al).step env.lib (.unpackT a al x e) 0 id) d (path ++ [0]) e
  | .region a r p t e =>
      (d, "let <" ++ nameStr r ++ ", " ++ nameStr p ++ ", " ++ nameStr t ++ "> = region " ++ showAt a ++
          posNote sp blk path) ::
        elabLines env sp blk (sc.step env.lib (.region a r p t e) 0 (·.pushI r)) d (path ++ [0]) e
  | .openPub a r p c e =>
      (d, "let <" ++ nameStr r ++ ", " ++ nameStr p ++ ", " ++ nameStr c ++ "> = openPub " ++ showAt a ++
          posNote sp blk path) ::
        elabLines env sp blk (sc.step env.lib (.openPub a r p c e) 0 (·.pushI r)) d (path ++ [0]) e
  | .case a x e₁ y e₂ =>
      let hd : Expr := .case a x e₁ y e₂
      [(d, "case " ++ showAt a ++ " of" ++ posNote sp blk path), (d + 1, "inl " ++ nameStr x ++ " =>")] ++
      elabLines env sp blk (sc.step env.lib hd 0 id) (d + 2) (path ++ [0]) e₁ ++
      [(d + 1, "inr " ++ nameStr y ++ " =>")] ++ elabLines env sp blk (sc.step env.lib hd 1 id) (d + 2) (path ++ [1]) e₂
  | .parity a k ev od =>
      let hd : Expr := .parity a k ev od
      [(d, "parity " ++ showAt a ++ " of" ++ posNote sp blk path), (d + 1, "2" ++ nameStr k ++ " =>")] ++
      elabLines env sp blk (sc.step env.lib hd 0 (·.pushI k)) (d + 2) (path ++ [0]) ev ++
      [(d + 1, "2" ++ nameStr k ++ "+1 =>")] ++
      elabLines env sp blk (sc.step env.lib hd 1 (·.pushI k)) (d + 2) (path ++ [1]) od
  | .ifeq a b yes no =>
      let hd : Expr := .ifeq a b yes no
      [(d, "if " ++ showAt a ++ " = " ++ showAt b ++ " then" ++ posNote sp blk path)] ++
      elabLines env sp blk (sc.step env.lib hd 0 id) (d + 1) (path ++ [0]) yes ++
      [(d, "else")] ++ elabLines env sp blk (sc.step env.lib hd 1 Sc.barrier) (d + 1) (path ++ [1]) no
  | .iflt a b x lt ge =>
      let hd : Expr := .iflt a b x lt ge
      [(d, "iflt " ++ showAt a ++ " < " ++ showAt b ++ " as " ++ nameStr x ++ " then" ++ posNote sp blk path)] ++
      elabLines env sp blk (sc.step env.lib hd 0 fun s => (s.pushI (x ++ "_d")).pushI x) (d + 1) (path ++ [0]) lt ++
      [(d, "else")] ++ elabLines env sp blk (sc.step env.lib hd 1 fun s => (s.pushI (x ++ "»e")).pushI x) (d + 1) (path ++ [1]) ge
  | .ifnull a e₁ x e₂ =>
      let hd : Expr := .ifnull a e₁ x e₂
      [(d, "ifnull " ++ showAt a ++ " then" ++ posNote sp blk path)] ++
      elabLines env sp blk (sc.step env.lib hd 0 id) (d + 1) (path ++ [0]) e₁ ++
      [(d, "else " ++ nameStr x ++ " =>")] ++ elabLines env sp blk (sc.step env.lib hd 1 id) (d + 1) (path ++ [1]) e₂
  | .cas acq rel w e v t ok fail =>
      let hd : Expr := .cas acq rel w e v t ok fail
      [(d, "cas " ++ (if acq then "acq " else "") ++ (if rel then "rel " else "") ++ showAt w ++ " " ++
           showAt e ++ " -> " ++ showAt v ++ " as " ++ nameStr t ++ " then" ++ posNote sp blk path)] ++
      elabLines env sp blk (sc.step env.lib hd 0 id) (d + 1) (path ++ [0]) ok ++ [(d, "else")] ++
      elabLines env sp blk (sc.step env.lib hd 1 id) (d + 1) (path ++ [1]) fail
  | .casp acq rel w e0 e1 v0 v1 t ok fail =>
      let hd : Expr := .casp acq rel w e0 e1 v0 v1 t ok fail
      [(d, "casp " ++ (if acq then "acq " else "") ++ (if rel then "rel " else "") ++ showAt w ++ " (" ++
           showAt e0 ++ ", " ++ showAt e1 ++ ") -> (" ++ showAt v0 ++ ", " ++ showAt v1 ++ ") as " ++
           nameStr t ++ " then" ++ posNote sp blk path)] ++
      elabLines env sp blk (sc.step env.lib hd 0 id) (d + 1) (path ++ [0]) ok ++ [(d, "else")] ++
      elabLines env sp blk (sc.step env.lib hd 1 id) (d + 1) (path ++ [1]) fail
  | .ret a => [(d, "ret " ++ showAt a ++ posNote sp blk path)]
  | .tail f is a ts => [(d, "tail " ++ showCall env sc f is a ts ++ posNote sp blk path)]

def showDeclElab (d : Decl) (sp : List Span) (env : Env := {}) : String :=
  let (sc, tns) := declSc d
  let tps := (tns.zip d.tparams).map fun (a, κ) => if κ == {} then a else a ++ " : " ++ showKind κ
  let head := "def " ++ nameStr d.name ++
    (if tps.isEmpty then "" else "[" ++ ", ".intercalate tps ++ "]") ++
    (if d.idx.isEmpty then "" else "{" ++ ", ".intercalate (d.idx.map fun r =>
      (if d.swapIdx.contains r then "swap " else "") ++ nameStr r) ++ "}") ++
    "(" ++ nameStr d.arg ++ " : " ++ showTy env sc 0 d.argTy ++ ") : " ++ showTy env sc 0 d.retTy ++ " ="
  render ((0, head) :: elabLines { env with lib := d :: env.lib } sp d.name sc 1 [] d.body)

/-- The elaborated program, each block printed knowing the blocks before it (as `Syntax.showProg`). -/
def showProgElab (p : Prog) (sp : List Span) (env : Env := {}) : String :=
  let rec go : Prog → Env → List String
    | [], _ => []
    | d :: ds, env => showDeclElab d sp env :: go ds { env with lib := d :: env.lib }
  "\n\n".intercalate (go p env)

/-- `--print-elab` of a source text: the elaborated program with source positions, or the first error. -/
def printElab (s : String) (env : Env := {}) : Except Err String :=
  (parseUnit s env).map fun r => showProgElab (elabProg r.unit.decls) r.spans.toList env

end USyntax
