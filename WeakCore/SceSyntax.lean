/-
# SceSyntax — the core text syntax with the window forms

The parts of `Syntax` that read and print types, operations and programs, copied verbatim into the namespace
`SceSyntax` (`Syntax` :649-1235, `pTy` … `parseProgEnv`, and :1403-1606, `showOp` … `roundTripReport`), with the
window forms added and nothing else changed.  Everything else is `Syntax`'s own and is used as is: tokens, the lexer,
index terms, widths, accesses, orderings, protocols, kinds, `showIdx` and `showTy` (which already prints the window
types with every index).

- **Types.**  `Win[d, n, align al, rw|ro, mw]`, `SWin[d, n, align al, rw|ro, mw]` and `SReg[d, w, acc]` are read, in
  the form `Syntax.showTy` prints them.  (`Line[l]` is read by `Syntax` already.)  `Win`, `SWin` and `SReg` are read
  as window types only where `[` follows; otherwise the word reads as before (a type or type parameter of that name).
- **Operations.**  The nine window externs print and read as their name, then every index of the constructor in the
  constructor's order inside a bracket, then the operand (the form of `mmioReadD[d, w, acc, mo] a`):

  | operation | form |
  |---|---|
  | `ExtName.winSplit`   | `winSplit[d, o, r, al, rw|ro, mw] a` |
  | `ExtName.winReg`     | `winReg[d, n, al, rw|ro, mw, w, acc] a` |
  | `ExtName.winSplitD`  | `winSplitD[d, a, al, rw|ro, mw, k] x` |
  | `ExtName.winReadAtD` | `winReadAtD[d, a, al, rw|ro, mw, w, racc, mo] x` |
  | `ExtName.winShare`   | `winShare[d, a, al, rw|ro, mw] x` |
  | `ExtName.winReadS`   | `winReadS[d, a, al, rw|ro, mw, w, racc, mo] x` |
  | `ExtName.regShare`   | `regShare[d, w, acc] x` |
  | `ExtName.mmioRS`     | `mmioReadS[d, w, acc, mo] x` |
  | `ExtName.mmioWS`     | `mmioWriteS[d, w, acc, mo] x` |

  Index terms are printed by `showIdx` (so names resolve as everywhere else), `al`, `n` and `k` as numbers, widths in
  bits.  One of the nine names in operation position is read as the operation only when a window bracket follows and
  reads; otherwise it reads as before (a name, a call, an indexed name), so no word is reserved.

So a program without window operations prints the same under `SceSyntax.showProg` and `Syntax.showProg`
(USyntaxTest), and a printed window program reads back to the same program (USyntaxTest).  The core printer and
parser are unchanged: until the next full release, which adopts these forms, the core printer prints the window
operations in its short form without all their indices, and `Syntax.parseProg` refuses window programs.  Nothing here is trusted: a parsed program is judged by the core checker.  Used by `USyntax`.
-/
import WeakCore.Syntax
open CoreLang CoreTerm Syntax

namespace SceSyntax

/-! ## The window forms -/

/-- The nine window operations, by printed name. -/
def winOpNames : List String :=
  ["winSplit", "winReg", "winSplitD", "winReadAtD", "winShare", "winReadS", "regShare", "mmioReadS", "mmioWriteS"]

/-- A window's write flag: `rw` or `ro`. -/
def pWr : P Bool := do
  if ← eatKw "rw" then pure true
  else if ← eatKw "ro" then pure false
  else failP s!"expected rw or ro, found {(← cur).tk.show}"

def showWr (wr : Bool) : String := if wr then "rw" else "ro"

/-- `, i` -/
def pIdxC (sc : Sc) : P Idx := do expectSym ","; pIdx sc

/-- `, al, rw|ro, mw`: a window's shape. -/
def pShape : P (Nat × Bool × Wd) := do
  expectSym ","; let al ← pNat; expectSym ","; let wr ← pWr; expectSym ","; let mw ← pWd; pure (al, wr, mw)

def showShape (al : Nat) (wr : Bool) (mw : Wd) : String := s!", {al}, {showWr wr}, {mw.bits}"

/-- `, w, acc`: a register's width and access. -/
def pWAcc : P (Wd × RegAcc) := do expectSym ","; let w ← pWd; expectSym ","; let acc ← pAcc; pure (w, acc)

/-- `, mo` -/
def pMoC : P Mo := do expectSym ","; pMo

/-- The bracket of a window type, `[d, n, align al, rw|ro, mw]`. -/
def pWinTyBr (sc : Sc) : P (Idx × Idx × Nat × Bool × Wd) := do
  expectSym "["; let d ← pIdx sc; let l ← pIdxC sc; expectSym ","; expectKw "align"; let al ← pNat
  expectSym ","; let wr ← pWr; expectSym ","; let mw ← pWd; expectSym "]"; pure (d, l, al, wr, mw)

/-- The bracket of the window operation `s` (its name already read): every index of the constructor, in order. -/
def pWinExt (s : String) (sc : Sc) : P ExtName := do
  expectSym "["
  let d ← pIdx sc
  let n ← match s with
    | "winSplit" => do
        let o ← pIdxC sc; let r ← pIdxC sc; let (al, wr, mw) ← pShape; pure (ExtName.winSplit d o r al wr mw)
    | "winReg" => do
        expectSym ","; let n ← pNat; let (al, wr, mw) ← pShape; let (w, acc) ← pWAcc
        pure (ExtName.winReg d n al wr mw w acc)
    | "winSplitD" => do
        let a ← pIdxC sc; let (al, wr, mw) ← pShape; expectSym ","; let k ← pNat; pure (ExtName.winSplitD d a al wr mw k)
    | "winReadAtD" => do
        let a ← pIdxC sc; let (al, wr, mw) ← pShape; let (w, racc) ← pWAcc; let mo ← pMoC
        pure (ExtName.winReadAtD d a al wr mw w racc mo)
    | "winShare" => do let a ← pIdxC sc; let (al, wr, mw) ← pShape; pure (ExtName.winShare d a al wr mw)
    | "winReadS" => do
        let a ← pIdxC sc; let (al, wr, mw) ← pShape; let (w, racc) ← pWAcc; let mo ← pMoC
        pure (ExtName.winReadS d a al wr mw w racc mo)
    | "regShare" => do let (w, acc) ← pWAcc; pure (ExtName.regShare d w acc)
    | "mmioReadS" => do let (w, acc) ← pWAcc; let mo ← pMoC; pure (ExtName.mmioRS d w acc mo)
    | "mmioWriteS" => do let (w, acc) ← pWAcc; let mo ← pMoC; pure (ExtName.mmioWS d w acc mo)
    | _ => failP s!"'{s}' is not a window operation"
  expectSym "]"; pure n

/-- (lookahead) The window operation that the name `s` and the bracket after it read as, if `s` is one of the nine and
a bracket follows that reads; nothing is consumed. -/
def winAhead (s : String) (sc : Sc) : P (Option ExtName) := do
  if !(winOpNames.contains s) || (← peekAt 1) != .sym "[" then return none
  let save ← get
  let r ← (do bump; some <$> pWinExt s sc) <|> pure none
  set save; pure r

/-- The printed head of a window operation (name and bracket); `none` for every other extern. -/
def showWinExt (sc : Sc) : ExtName → Option String
  | .winSplit d o r al wr mw =>
      some s!"winSplit[{showIdx sc 0 d}, {showIdx sc 0 o}, {showIdx sc 0 r}{showShape al wr mw}]"
  | .winReg d n al wr mw w acc => some s!"winReg[{showIdx sc 0 d}, {n}{showShape al wr mw}, {w.bits}, {acc.name}]"
  | .winSplitD d a al wr mw k => some s!"winSplitD[{showIdx sc 0 d}, {showIdx sc 0 a}{showShape al wr mw}, {k}]"
  | .winReadAtD d a al wr mw w racc mo =>
      some s!"winReadAtD[{showIdx sc 0 d}, {showIdx sc 0 a}{showShape al wr mw}, {w.bits}, {racc.name}, {mo.name}]"
  | .winShare d a al wr mw => some s!"winShare[{showIdx sc 0 d}, {showIdx sc 0 a}{showShape al wr mw}]"
  | .winReadS d a al wr mw w racc mo =>
      some s!"winReadS[{showIdx sc 0 d}, {showIdx sc 0 a}{showShape al wr mw}, {w.bits}, {racc.name}, {mo.name}]"
  | .regShare d w acc => some s!"regShare[{showIdx sc 0 d}, {w.bits}, {acc.name}]"
  | .mmioRS d w acc mo => some s!"mmioReadS[{showIdx sc 0 d}, {w.bits}, {acc.name}, {mo.name}]"
  | .mmioWS d w acc mo => some s!"mmioWriteS[{showIdx sc 0 d}, {w.bits}, {acc.name}, {mo.name}]"
  | _ => none

/-! ## The parser (copy of `Syntax` :649-1235; window arms in `pTyAtom` and `pOp`) -/

mutual
partial def pTy (env : Env) (sc : Sc) : P Ty := do
  match (← cur).tk with
  | .id "exists" =>
      bump
      if ← eatSym "(" then
        let a ← pName; expectSym ":"; let κ ← pKind; expectSym ")"; expectSym "."
        pure (.tex κ (← pTy env (sc.pushT a)))
      else
        let a ← pName; expectSym "."
        pure (.iex (← pTy env (sc.pushI a)))
  | .id "forall" => bump; let a ← pName; expectSym "."; pure (.iall (← pTy env (sc.pushI a)))
  | .id "mu" => bump; let a ← pName; expectSym "."; pure (.mu (← pTy env (sc.pushT a)))
  | _ => pTySum env sc

partial def pTySum (env : Env) (sc : Sc) : P Ty := do
  let a ← pTyProd env sc
  if ← eatSym "+" then pure (.sum a (← pTySum env sc)) else pure a

partial def pTyProd (env : Env) (sc : Sc) : P Ty := do
  let a ← pTyApp env sc
  if ← eatSym "*" then pure (.prod a (← pTyProd env sc)) else pure a

partial def pTyApp (env : Env) (sc : Sc) : P Ty := do
  match (← cur).tk with
  | .id "Ptr" => bump; let μ ← pMode sc; pure (.ptr μ (← pTyApp env sc))
  | .id "Ptr?" => bump; let μ ← pMode sc; pure (.ptrOpt μ (← pTyApp env sc))
  | .id "Loc" => bump; let μ ← pMode sc; pure (.loc μ (← pTyApp env sc))
  | .id "Array" =>
      bump; expectSym "["; let i ← pIdx sc; expectSym "]"; pure (.array i (← pTyApp env sc))
  | _ => pTyAtom env sc

partial def pTyAtom (env : Env) (sc : Sc) : P Ty := do
  match (← cur).tk with
  | .sym "(" => bump; let t ← pTy env sc; expectSym ")"; pure t
  | .sym "{" =>
      bump; let t ← pTy env sc; expectSym "|"; let ψ ← pPred sc; expectSym "}"; pure (.refine t ψ)
  | .id "Unit" => bump; pure .unit
  | .id "Void" => bump; pure .void
  | .id "ThreadId" => bump; pure .tid
  | .id "Dev" => bump; expectSym "["; let d ← pIdx sc; expectSym "]"; pure (.opq (.dev d))
  | .id "Reg" =>
      -- `Reg[w, acc]`, else the device-indexed `Reg[d, w, acc]`: the forms differ in arity, so at most one fits
      bump; expectSym "["
      let save ← get
      (do let w ← pWd; expectSym ","; let acc ← pAcc; expectSym "]"; pure (Ty.opq (.reg w acc))) <|>
        (do set save; let d ← pIdx sc; expectSym ","; let w ← pWd; expectSym ","; let acc ← pAcc; expectSym "]"
            pure (.opq (.regD d w acc)))
  | .id "Blk" =>
      -- `Blk[n, w, acc …]`, else the device-indexed `Blk[d, n, w, acc …]` (third field: an access, resp. a width)
      bump; expectSym "["
      let rest (mk : Nat → Wd → RegAcc → Nat → List Nat → Opq) : P Ty := do
        let n ← pNat; expectSym ","; let w ← pWd; expectSym ","; let acc ← pAcc
        let st ← if ← eatSym "," then do expectKw "stride"; pNat else pure (Wd.bits w / 8)
        let tk ← if ← eatSym ";" then pNatsTill "]" else pure []
        expectSym "]"; pure (.opq (mk n w acc st tk))
      let save ← get
      rest .blk <|> (do set save; let d ← pIdx sc; expectSym ","; rest (.blkD d))
  | .id "Bus" =>
      bump
      if ← eatSym "[" then let d ← pIdx sc; expectSym "]"; pure (.opq (.busD d)) else pure (.opq .bus)
  | .id "Irq" => bump; pure (.opq .irq)
  | .id "Line" => bump; expectSym "["; let l ← pIdx sc; expectSym "]"; pure (.opq (.line l))
  -- (window drop) a window type only where `[` follows; otherwise core's path for the word (`pTyName`)
  | .id "Win" =>
      if (← peekAt 1) != Tk.sym "[" then pTyName env sc
      else
        bump; let (d, l, al, wr, mw) ← pWinTyBr sc; pure (.opq (.winD d l al wr mw))
  | .id "SWin" =>
      if (← peekAt 1) != Tk.sym "[" then pTyName env sc
      else
        bump; let (d, l, al, wr, mw) ← pWinTyBr sc; pure (.opq (.swin d l al wr mw))
  | .id "SReg" =>
      if (← peekAt 1) != Tk.sym "[" then pTyName env sc
      else
        bump; expectSym "["; let d ← pIdx sc; let (w, acc) ← pWAcc; expectSym "]"; pure (.opq (.sreg d w acc))
  | .id "Int" =>
      bump
      if ← eatSym "[" then let i ← pIdx sc; expectSym "]"; pure (.intS i) else pure .int
  | .id "Code" =>
      bump; expectSym "("; let a ← pTy env sc; expectSym ","; let b ← pTy env sc
      let k ← if ← eatSym ";" then do
          expectKw "restricted"; let f ← pNat; let s ← pNat
          let ro ← eatSym ","; if ro then expectKw "ro"
          pure (CodeKind.restricted f s ro)
        else pure CodeKind.plain
      expectSym ")"
      pure (.code a b k)
  | .id "Word" =>
      bump; expectSym "["; let r ← pIdx sc; expectSym ","; let P ← pProto env; expectSym "]"
      pure (.word r P)
  | .id "Pair" =>
      bump; expectSym "["; let r ← pIdx sc; expectSym ","; let P ← pProto2 env; expectSym "]"
      pure (.word2 r P)
  | .id "EPair" =>
      bump; expectSym "["; let r ← pIdx sc; expectSym ","; let P ← pECounter env; expectSym "]"
      pure (.epair r P)
  | .id "Share" => bump; expectSym "["; let r ← pIdx sc; expectSym "]"; pure (.share r)
  | .id "Cap" =>
      bump; expectSym "["; let c ← pCap; expectSym ","; let r ← pIdx sc; expectSym "]"
      pure (.cap c r)
  | .id "Tok" =>
      bump; expectSym "["; let r ← pIdx sc
      if ← eatSym "," then
        if ← atProto2 env then
          let P ← pProto2 env; expectSym ","; let i ← pIdx sc
          if ← eatSym "," then
            let j ← pIdx sc; expectSym "]"; pure (.tok2 r P i j)
          else
            -- `Tok[r, P, e]` of an epoch pair is the epoch token.
            expectSym "]"
            if P.epoch then pure (.tokE r (.pair P) i)
            else failP "a pair token names both halves: Tok[r, P, i, j]"
        else
          let P ← pProto env; expectSym ","; let i ← pIdx sc
          expectSym "]"
          -- `Tok[r, P, e]` of an epoch protocol is the epoch token.
          pure (if P.epoch then .tokE r (.word P) i else .tok r (some (P, i)))
      else
        expectSym "]"; pure (.tok r none)
  | .id s =>
      if s.startsWith "Lanes" then
        if let some (sg, w) := fixOfName (s.drop 5).toString then bump; return .lanes sg w
      if let some (sg, w) := fixOfName s then bump; return .fix sg w
      pTyName env sc
  | .qid _ => pTyName env sc
  | t => failP s!"expected a type, found {t.show}"

partial def pTyName (env : Env) (sc : Sc) : P Ty := do
  let n ← pName
  match sc.tvs.idxOf? n with
  | some k => pure (.tvar k)
  | none =>
    match env.types.find? (·.1 == n) with
    | none => failP s!"unknown type '{n}'"
    | some (_, ar, f) =>
        if ar == 0 then pure (f [])
        else
          expectSym "("
          let ts ← sepBy (pTy env sc) ","
          expectSym ")"
          if ts.length != ar then failP s!"'{n}' takes {ar} type argument(s)"
          pure (f ts)
end

/-! ### Operations and terms -/

def pAt : P At := do
  match (← cur).tk with
  | .num n => bump; pure (.lit n)
  | .sym "(" => bump; expectSym ")"; pure .unit
  | _ => .var <$> pName

/-- (arrays) Does a token start an atom (`pAt`): a number, `()`, or a name (never a keyword)?  After an operation
the core grammar has only a term keyword or `;`, so such a token after `devNew[τ] h` can only be its length. -/
def atStartsAt : Tk → Bool
  | .num _ | .qid _ | .sym "(" => true
  | .id s => !keywords.contains s
  | _ => false

def pBrTy (env : Env) (sc : Sc) : P Ty := do
  expectSym "["; let t ← pTy env sc; expectSym "]"; pure t

def pBrAt : P At := do
  expectSym "["; let a ← pAt; expectSym "]"; pure a

/-- `.0.1` after a slot. -/
partial def pPath : P (List Nat) := do
  if ← eatSym "." then pure ((← pNat) :: (← pPath)) else pure []

/-- `f[τ…]{r…}(a)`, after the name. -/
def pCallRest (env : Env) (sc : Sc) : P (List Ty × List String × At) := do
  let ts ← if ← eatSym "[" then do let ts ← sepBy (pTy env sc) ","; expectSym "]"; pure ts else pure []
  let is ← if ← eatSym "{" then do let is ← sepBy pName ","; expectSym "}"; pure is else pure []
  expectSym "("; let a ← pAt; expectSym ")"
  pure (ts, is, a)

def pWordOf {γ : Type} (names : List (String × γ)) (what : String) : P γ := do
  match (← cur).tk with
  | .id s => match names.find? (·.1 == s) with
      | some (_, x) => bump; pure x
      | none => failP s!"unknown {what} '{s}'"
  | t => failP s!"expected {what}, found {t.show}"

def fopNames : List (String × FOp) :=
  [("add", .add), ("sub", .sub), ("mul", .mul), ("div", .div), ("rem", .rem), ("and", .and),
   ("or", .or), ("xor", .xor), ("shl", .shl), ("shr", .shr)]
def fcmpNames : List (String × FCmp) := [("eq", .eq), ("ne", .ne), ("lt", .lt), ("le", .le)]
def fop1Names : List (String × FOp1) := [("not", .not), ("neg", .neg)]
def bitNames : List (String × BitOp) :=
  [("and", .and), ("or", .or), ("xor", .xor), ("shl", .shl), ("shr", .shr), ("wadd", .wadd),
   ("wsub", .wsub), ("wmul", .wmul), ("mulhi", .mulhi), ("msb16", .msb16)]
def bit1Names : List (String × BitOp1) := [("not", .not), ("ctz", .ctz), ("popcnt", .popcnt)]
def fenceNames : List (String × Fence) := [("ld", .ld), ("st", .st), ("full", .full)]
def fetchNames : List (String × FetchOp) := [("add", .add), ("or", .or), ("and", .and), ("xor", .xor),
  ("addw32", .addW .w32), ("addw64", .addW .w64)]

def pFix : P (Bool × Wd) := do
  match (← cur).tk with
  | .id s => match fixOfName s with
      | some x => bump; pure x
      | none => failP s!"expected a width (U8 … I64), found '{s}'"
  | t => failP s!"expected a width (U8 … I64), found {t.show}"

/-- After an atom on the right of `=`: an operator, or the atom itself. -/
def pAfterAtom (a : At) : P Op := do
  if ← eatSym "+" then pure (.add a (← pAt))
  else if ← eatSym "-" then pure (.sub a (← pAt))
  else if ← eatKw "mod" then pure (.rem a (← pAt))
  else if ← eatSym "&" then pure (.band a (← pAt))
  else if ← isSym "[" then let i ← pBrAt; pure (.idx a i)
  else pure (.atom a)

def pOp (env : Env) (sc : Sc) : P Op := do
  let a1 : P At := pAt
  match (← cur).tk with
  | .sym "(" =>
      bump
      if ← eatSym ")" then return .atom .unit
      let a ← pAt; expectSym ","; let b ← pAt; expectSym ")"; pure (.pair a b)
  | .num _ => pAfterAtom (← pAt)
  | .qid _ =>
      let f ← pName
      if (← isSym "{") || (← isSym "(") then
        let (ts, is, a) ← pCallRest env sc; pure (.call f is a ts)
      else if ← isSym "[" then
        let save ← get
        (do let (ts, is, a) ← pCallRest env sc; pure (Op.call f is a ts)) <|>
          (do set save; pAfterAtom (.var f))
      else pAfterAtom (.var f)
  | .id s =>
    -- (window drop) one of the nine names, followed by a window bracket that reads: the operation; else as before
    if let some n ← winAhead s sc then bump; let _ ← pWinExt s sc; return .ext n (← a1)
    match s with
    | "inl" => bump; let t ← pBrTy env sc; pure (.inl t (← a1))
    | "inr" => bump; let t ← pBrTy env sc; pure (.inr t (← a1))
    | "new" => bump; let t ← pBrTy env sc; pure (.new (← a1) (some t))
    | "publish" => bump; pure (.publish (← a1))
    | "intoRgn" => bump; let r ← pName; pure (.intoRgn r (← a1))
    | "newBuf" => bump; let t ← pBrTy env sc; pure (.newBuf (← a1) t)
    | "bufInit" => bump; pure (.bufInit (← a1) (← a1) (← a1))
    | "null" =>
        bump; expectSym ":"
        match ← pTy env sc with
        | .ptrOpt μ t => pure (.null μ t)
        | _ => failP "null needs a type Ptr? μ τ"
    | "fold" => bump; let a ← a1; expectSym ":"; pure (.fold a (← pTy env sc))
    | "fld" => bump; let i ← pNat; pure (.fld i (← a1))
    | "load" =>
        bump
        let acq ← eatKw "acq"
        let a ← a1
        if ← isSym "[" then
          if acq then failP "a slot load has no acq"
          let i ← pBrAt
          let p ← pPath
          pure (if p.isEmpty then .loadAt a i else .loadAtF a i p)
        else pure (.load acq a)
    | "store" =>
        bump
        let rel ← eatKw "rel"
        let a ← a1; let v ← a1
        let t ← if ← eatKw "with" then some <$> a1 else pure none
        pure (.store rel a v t)
    | "fence" => bump; pure (.fence (← pWordOf fenceNames "a fence (ld, st, full)"))
    | "mkWord" => bump; let r ← pName; let P ← pProto env; pure (.mkWord r P (← a1) (← a1))
    | "mkTicket" =>
        bump; let r ← pName; let N ← pProto env; let P ← pProto env
        pure (.mkTicket r N P (← a1) (← a1))
    | "claim" => bump; let a ← a1; expectKw "with"; pure (.claim a (← a1))
    | "fetch" =>
        bump; let o ← pWordOf fetchNames "a fetch-op (add, or, and, xor)"
        let acq ← eatKw "acq"; let rel ← eatKw "rel"
        pure (.fetch o acq rel (← a1) (← a1))
    | "mkWord2" =>
        bump; let r ← pName; let P ← pProto2 env
        expectSym "("; let v0 ← a1; expectSym ","; let v1 ← a1; expectSym ")"
        pure (.mkWord2 r P v0 v1 (← a1))
    | "ldp" =>
        bump; let acq ← eatKw "acq"; let a ← a1; expectKw "as"
        expectSym "("; let n0 ← pName; expectSym ","; let n1 ← pName; expectSym ")"
        pure (.ldp acq a n0 n1)
    | "stp" =>
        bump; let rel ← eatKw "rel"; let a ← a1
        expectSym "("; let v0 ← a1; expectSym ","; let v1 ← a1; expectSym ")"
        expectKw "with"; pure (.stp rel a v0 v1 (← a1))
    | "mkEPair" =>
        bump; let r ← pName; let P ← pECounter env
        expectSym "("; let v0 ← a1; expectSym ","; let v1 ← a1; expectSym ")"
        pure (.mkEPair r P v0 v1)
    | "pack" =>
        bump; let a ← a1; expectKw "at"
        if ← eatSym "[" then
          -- A type existential: `pack a at [σ] : ∃(α:κ). τ`.
          let σ ← pTy env sc; expectSym "]"; expectSym ":"; pure (.packT a σ (← pTy env sc))
        else
          let w ← pName; expectSym ":"; pure (.pack a w (← pTy env sc))
    | "validate" => bump; pure (.validate (← pName))
    | "borrow" => bump; let c ← pCap; pure (.borrow c (← a1))
    | "endBorrow" => bump; pure (.endBorrow (← a1))
    | "freeze" => bump; pure (.freeze (← a1))
    | "xchg" =>
        bump
        let a ← a1
        if ← isSym "[" then
          let i ← pBrAt
          let p ← pPath
          let v ← a1
          pure (if p.isEmpty then .xchgAt a i v else .xchgAtF a i p v)
        else pure (.xchg a (← a1))
    | "fnptr" => bump; pure (.fnptr (← pName))
    | "callc" => bump; pure (.callc (← a1) (← a1))
    | "nameI" => bump; pure (.nameI (← a1))
    | "bits" => bump; let o ← pWordOf bitNames "a word operation"; pure (.bits o (← a1) (← a1))
    | "bit1" => bump; let o ← pWordOf bit1Names "a unary word operation"; pure (.bit1 o (← a1))
    | "vmatch" => bump; pure (.vmatch (← a1) (← a1) (← a1))
    | "zero" => bump; pure (.zero (← pBrTy env sc))
    | "cvt" => bump; let (sg, w) ← pFix; pure (.cvt sg w (← a1))
    | "toInt" => bump; pure (.toInt (← a1))
    | "asLanes" => bump; let (sg, w) ← pFix; pure (.asLanes sg w (← a1))
    | "fop" => bump; let o ← pWordOf fopNames "a fixed-width operation"; pure (.fop o (← a1) (← a1))
    | "fcmp" => bump; let o ← pWordOf fcmpNames "a comparison"; pure (.fcmp o (← a1) (← a1))
    | "fop1" => bump; let o ← pWordOf fop1Names "a unary fixed-width operation"; pure (.fop1 o (← a1))
    | "lane" => bump; pure (.lane (← a1) (← a1))
    | "spawn" =>
        -- (E1) `spawn f[ts] a : T`: the child's entry `f`, its type arguments, the argument and its checked type.
        -- `{is}` after `[ts]` is read back as `showOp` prints it; the checker refuses a non-empty `is`.
        bump; let f ← pName
        let ts ← if ← eatSym "[" then do let ts ← sepBy (pTy env sc) ","; expectSym "]"; pure ts else pure []
        let is ← if ← eatSym "{" then do let is ← sepBy pName ","; expectSym "}"; pure is else pure []
        let a ← a1; expectSym ":"; pure (.tcall .spawn f is a (← pTy env sc) ts)
    | "spawnI" =>
        -- `spawnI f[ts]{is}(a) : T`: the call form `f[ts]{is}(a)` (as `showCall` prints it), then the checked type
        bump; let f ← pName
        let (ts, is, a) ← pCallRest env sc
        expectSym ":"; pure (.tcall .spawnI f is a (← pTy env sc) ts)
    | "isTy" => bump; let t ← pBrTy env sc; pure (.isTy (← a1) t)
    | "devNew" =>
        -- `devNew[τ] h` or (arrays) `devNew[τ] h n`: the optional length, as the printer writes it
        bump; let t ← pBrTy env sc; let h ← a1
        let len ← if atStartsAt (← cur).tk then some <$> a1 else pure none
        pure (.devNew h len t)
    | "emit" => bump; pure (.ext .emit (← a1))
    | "current" => bump; pure (.ext .current (← a1))
    | "exitEv" => bump; pure (.ext .exitEv (← a1))
    | "park" => bump; pure (.ext .park (← a1))
    | "unpark" => bump; pure (.ext .unpark (← a1))
    | "mmioRead" =>
        bump; expectSym "["; let w ← pWd; expectSym ","; let acc ← pAcc; expectSym ","; let mo ← pMo; expectSym "]"
        pure (.ext (.mmioR w acc mo) (← a1))
    | "mmioWrite" =>
        bump; expectSym "["; let w ← pWd; expectSym ","; let acc ← pAcc; expectSym ","; let mo ← pMo; expectSym "]"
        pure (.ext (.mmioW w acc mo) (← a1))
    | "regAt" =>
        bump; expectSym "["; let k ← pNat; expectKw "of"
        match ← pTyAtom env sc with
        | .opq (.blk n w acc st tk) => expectSym "]"; pure (.ext (.regAt n w acc st tk k) (← a1))
        | _ => failP "regAt: expected a block type `Blk[…]` after `of`"
    | "mmioReadD" =>
        bump; expectSym "["; let d ← pIdx sc; expectSym ","; let w ← pWd; expectSym ","; let acc ← pAcc; expectSym ","
        let mo ← pMo; expectSym "]"; pure (.ext (.mmioRD d w acc mo) (← a1))
    | "mmioWriteD" =>
        bump; expectSym "["; let d ← pIdx sc; expectSym ","; let w ← pWd; expectSym ","; let acc ← pAcc; expectSym ","
        let mo ← pMo; expectSym "]"; pure (.ext (.mmioWD d w acc mo) (← a1))
    | "regAtD" =>
        bump; expectSym "["; let k ← pNat; expectKw "of"
        match ← pTyAtom env sc with
        | .opq (.blkD d n w acc st tk) => expectSym "]"; pure (.ext (.regAtD d n w acc st tk k) (← a1))
        | _ => failP "regAtD: expected a device-indexed block type `Blk[d, …]` after `of`"
    | "devRecv" => bump; let w ← pWdB; pure (.ext (.devRecv w) (← a1))
    | "devWrite" => bump; let w ← pWdB; pure (.ext (.devWrite w) (← a1))
    | "devWriteE" => bump; let w ← pWdB; pure (.ext (.devWriteE w) (← a1))
    | "busWord" => bump; pure (.ext .busWord (← a1))
    | "devChoice" => bump; let w ← pWdB; pure (.ext (.devChoice w) (← a1))
    | "devMap" =>
        -- (arrays M1) `devMap[d, τ, k] hq` (a buffer of length `k`) or `devMap[d, τ] hq` (one cell)
        bump; expectSym "["; let d ← pIdx sc; expectSym ","; let t ← pTy env sc
        let k ← if ← eatSym "," then some <$> pIdx sc else pure none
        expectSym "]"; pure (.ext (.devMap d t k) (← a1))
    | "devUnmap" =>
        bump; expectSym "["; let d ← pIdx sc; expectSym "]"; pure (.ext (.devUnmap d) (← a1))
    | "devIrq" => bump; pure (.ext .devIrq (← a1))
    | "devOut" => bump; let w ← pWdB; pure (.ext (.devOut w) (← a1))
    | "setLane" => bump; pure (.setLane (← a1) (← a1) (← a1))
    | "ldl" => bump; pure (.ldl (← a1) (← a1))
    | "stl" => bump; pure (.stl (← a1) (← a1) (← a1))
    | "ldlw" => bump; pure (.ldlw (← a1) (← a1) (← a1))
    | "stlw" => bump; pure (.stlw (← a1) (← a1) (← a1) (← a1))
    | _ =>
      if keywords.contains s then failP s!"'{s}' cannot start an operation"
      let f ← pName
      if (← isSym "{") || (← isSym "(") then
        let (ts, is, a) ← pCallRest env sc; pure (.call f is a ts)
      else if ← isSym "[" then
        let save ← get
        (do let (ts, is, a) ← pCallRest env sc; pure (Op.call f is a ts)) <|>
          (do set save; pAfterAtom (.var f))
      else pAfterAtom (.var f)
  | t => failP s!"expected an operation, found {t.show}"

/-- The index binders an operation adds (see "Index variables inside code"). -/
def afterOp (sc : Sc) (x : String) : Op → Sc
  | .load _ _ => sc.barrier
  | .ldp _ _ n0 n1 => (sc.pushI n0).pushI n1
  | .rem _ _ | .band _ _ => (sc.pushI (x ++ "_d")).pushI x
  | .nameI _ => sc.pushI x
  | _ => sc

partial def pExpr (env : Env) (sc : Sc) : P Expr := do
  match (← cur).tk with
  | .id "let" =>
      bump
      if ← eatSym "(" then
        let x ← pName; expectSym ","; let y ← pName; expectSym ")"; expectSym "="
        let a ← pAt
        pure (.split a x y (← pExpr env (sc.step env.lib (.split a x y Scope.hole) 0 id)))
      else if ← eatSym "<" then
        if ← eatSym "[" then
          -- `let <[α], x> = unpack a`: a type existential; `α` is opaque below.
          let al ← pName; expectSym "]"; expectSym ","; let x ← pName
          expectSym ">"; expectSym "="; expectKw "unpack"
          let a ← pAt
          return .unpackT a al x (← pExpr env ((sc.pushT al).step env.lib (.unpackT a al x Scope.hole) 0 id))
        let ns ← sepBy pName ","
        expectSym ">"; expectSym "="
        if ← eatKw "unpack" then
          match ns with
          | [i, x] => let a ← pAt
                      pure (.unpack a i x (← pExpr env (sc.step env.lib (.unpack a i x Scope.hole) 0 (·.pushI i))))
          | _ => failP "unpack binds <index, value>"
        else if ← eatKw "region" then
          match ns with
          | [r, p, t] => let a ← pAt
                         pure (.region a r p t (← pExpr env (sc.step env.lib (.region a r p t Scope.hole) 0 (·.pushI r))))
          | _ => failP "region binds <region, pointer, token>"
        else if ← eatKw "openPub" then
          match ns with
          | [r, p, c] => let a ← pAt
                         pure (.openPub a r p c (← pExpr env (sc.step env.lib (.openPub a r p c Scope.hole) 0 (·.pushI r))))
          | _ => failP "openPub binds <region, pointer, capability>"
        else failP s!"expected unpack, region or openPub, found {(← cur).tk.show}"
      else
        let x ← pName
        expectSym "="
        let op ← pOp env sc
        let _ ← eatSym ";"
        pure (.let_ x op (← pExpr env (sc.step env.lib (.let_ x op Scope.hole) 0 (afterOp · x op))))
  | .id "case" =>
      bump; let a ← pAt; expectKw "of"; let _ ← eatSym "|"
      expectKw "inl"; let x ← pName; expectSym "=>"
      let e₁ ← pExpr env (sc.step env.lib (.case a x Scope.hole "" Scope.hole) 0 id)
      let _ ← eatSym "|"
      expectKw "inr"; let y ← pName; expectSym "=>"
      let e₂ ← pExpr env (sc.step env.lib (.case a x Scope.hole y Scope.hole) 1 id)
      pure (.case a x e₁ y e₂)
  | .id "parity" =>
      bump; let a ← pAt; expectKw "of"; let _ ← eatSym "|"
      let two : P Unit := do
        match (← cur).tk with
        | .num 2 => bump
        | t => failP s!"expected 2k, found {t.show}"
      two; let k ← pName; expectSym "=>"
      let hd : Expr := .parity a k Scope.hole Scope.hole
      let ev ← pExpr env (sc.step env.lib hd 0 (·.pushI k))
      let _ ← eatSym "|"
      two; let k' ← pName
      if k' != k then failP s!"expected 2{k}+1"
      expectSym "+"
      match (← cur).tk with
      | .num 1 => bump
      | t => failP s!"expected 2{k}+1, found {t.show}"
      expectSym "=>"
      let od ← pExpr env (sc.step env.lib hd 1 (·.pushI k))
      pure (.parity a k ev od)
  | .id "if" =>
      bump; let a ← pAt; expectSym "="; let b ← pAt; expectKw "then"
      let hd : Expr := .ifeq a b Scope.hole Scope.hole
      let yes ← pExpr env (sc.step env.lib hd 0 id)
      expectKw "else"
      pure (.ifeq a b yes (← pExpr env (sc.step env.lib hd 1 Sc.barrier)))
  | .id "iflt" =>
      bump; let a ← pAt; expectSym "<"; let b ← pAt; expectKw "as"; let x ← pName; expectKw "then"
      let hd : Expr := .iflt a b x Scope.hole Scope.hole
      let lt ← pExpr env (sc.step env.lib hd 0 fun s => (s.pushI (x ++ "_d")).pushI x)
      expectKw "else"
      pure (.iflt a b x lt (← pExpr env (sc.step env.lib hd 1 fun s => (s.pushI (x ++ "»e")).pushI x)))
  | .id "ifnull" =>
      bump; let a ← pAt; expectKw "then"
      let e₁ ← pExpr env (sc.step env.lib (.ifnull a Scope.hole "" Scope.hole) 0 id)
      expectKw "else"; let x ← pName; expectSym "=>"
      pure (.ifnull a e₁ x (← pExpr env (sc.step env.lib (.ifnull a Scope.hole x Scope.hole) 1 id)))
  | .id "cas" =>
      bump
      let acq ← eatKw "acq"
      let rel ← eatKw "rel"
      let w ← pAt; let e ← pAt; expectSym "->"; let v ← pAt
      expectKw "as"; let t ← pName; expectKw "then"
      let hd : Expr := .cas acq rel w e v t Scope.hole Scope.hole
      let ok ← pExpr env (sc.step env.lib hd 0 id)
      expectKw "else"
      pure (.cas acq rel w e v t ok (← pExpr env (sc.step env.lib hd 1 id)))
  | .id "casp" =>
      bump
      let acq ← eatKw "acq"
      let rel ← eatKw "rel"
      let w ← pAt
      expectSym "("; let e0 ← pAt; expectSym ","; let e1 ← pAt; expectSym ")"
      expectSym "->"
      expectSym "("; let v0 ← pAt; expectSym ","; let v1 ← pAt; expectSym ")"
      expectKw "as"; let t ← pName; expectKw "then"
      let hd : Expr := .casp acq rel w e0 e1 v0 v1 t Scope.hole Scope.hole
      let ok ← pExpr env (sc.step env.lib hd 0 id)
      expectKw "else"
      pure (.casp acq rel w e0 e1 v0 v1 t ok (← pExpr env (sc.step env.lib hd 1 id)))
  | .id "ret" => bump; pure (.ret (← pAt))
  | .id "tail" =>
      bump; let f ← pName; let (ts, is, a) ← pCallRest env sc
      pure (.tail f is a ts)
  | t => failP s!"expected a term (let, case, parity, if, ifnull, cas, casp, ret, tail), found {t.show}"

/-! ### Code blocks and programs -/

def pDecl (env : Env) : P Decl := do
  -- the decl kind: `device def`, `restricted[fuel N, stack K] def`, optionally with `, loop B` (the bound of the
  -- function's one batch loop, judged by the checker) and `, ro` (read-only), in that order
  let kind ← if ← eatKw "device" then pure DeclKind.device
    else if ← eatKw "restricted" then do
      expectSym "["; expectKw "fuel"; let f ← pNat; expectSym ","; expectKw "stack"; let s ← pNat
      let mut lp : Option Nat := none
      let mut ro := false
      if ← eatSym "," then
        if ← eatKw "loop" then
          lp := some (← pNat)
          if ← eatSym "," then expectKw "ro"; ro := true
        else
          expectKw "ro"; ro := true
      expectSym "]"
      pure (DeclKind.restricted f s ro lp)
    else pure DeclKind.plain
  expectKw "def"
  let name ← pName
  let tps ← if ← eatSym "[" then do
      let ps ← sepBy (do
        let a ← pName
        let κ ← if ← eatSym ":" then pKind else pure {}
        pure (a, κ)) ","
      expectSym "]"; pure ps
    else pure []
  -- index binders `{r, …}`; `{swap r, …}` declares `r` swap-flagged (`Decl.swapIdx`, in binder order)
  let ibs ← if ← eatSym "{" then do
      let is ← sepBy (do let sw ← eatKw "swap"; let r ← pName; pure (r, sw)) ","; expectSym "}"; pure is
    else pure []
  let idx := ibs.map (·.1)
  let swapIdx := (ibs.filter (·.2)).map (·.1)
  let sc : Sc := { tvs := (tps.map (·.1)).reverse, ivs := idx.reverse.map some }
  expectSym "("; let x ← pName; expectSym ":"; let at_ ← pTy env sc; expectSym ")"
  expectSym ":"; let rt ← pTy env sc
  expectSym "="
  -- The signature, for the body's scope (and its own recursive calls).
  let sig : Decl := { name, tparams := tps.map (·.2), idx, arg := x, argTy := at_, retTy := rt,
                      body := Scope.hole, kind, swapIdx }
  let body ← pExpr { env with lib := sig :: env.lib } { sc with cx := some (Scope.start sig) }
  pure { name, tparams := tps.map (·.2), idx, arg := x, argTy := at_, retTy := rt, body, kind, swapIdx }

/-- Code blocks, with `type N = τ` and `proto N = P` naming things for what follows. -/
partial def pProg (env : Env) (acc : List Decl) : P (List Decl × Env) := do
  match (← cur).tk with
  | .eof => pure (acc.reverse, env)
  | .id "type" =>
      bump; let n ← pName; expectSym "="; let t ← pTy env {}
      pProg (env.addType n t) acc
  | .id "proto" =>
      bump; let n ← pName; expectSym "="
      if ← atProto2 env then
        let P ← pProto2 env
        pProg (env.addProto2 n P) acc
      else
        let P ← pProto env
        pProg (env.addProto n P) acc
  | _ => let d ← pDecl env; pProg { env with lib := d :: env.lib } (d :: acc)

def runP {γ : Type} (p : P γ) (s : String) : Except Err γ := do
  let toks ← lex s
  let q : P γ := do
    let x ← p
    match (← cur).tk with
    | .eof => pure x
    | t => failP s!"unexpected {t.show} after the end"
  (q.run toks |>.run 0).map (·.1)

def parseTy (s : String) (env : Env := {}) (idx : List String := []) : Except Err Ty :=
  runP (pTy env { ivs := idx.reverse.map some }) s
def parseOp (s : String) (env : Env := {}) (idx : List String := []) : Except Err Op :=
  runP (pOp env { ivs := idx.reverse.map some }) s
def parseExpr (s : String) (env : Env := {}) (idx : List String := []) : Except Err Expr :=
  runP (pExpr env { ivs := idx.reverse.map some }) s
def parseDecl (s : String) (env : Env := {}) : Except Err Decl := runP (pDecl env) s
def parseProto (s : String) (env : Env := {}) : Except Err Proto := runP (pProto env) s
def parseProto2 (s : String) (env : Env := {}) : Except Err Proto2 := runP (pProto2 env) s
def parseProg (s : String) (env : Env := {}) : Except Err Prog := (runP (pProg env []) s).map (·.1)
/-- The program and the environment extended by its `type`/`proto` lines. -/
def parseProgEnv (s : String) (env : Env := {}) : Except Err (Prog × Env) := runP (pProg env []) s

/-! ## The printer (copy of `Syntax` :1403-1606; window operations in `showOp`) -/

def showOp (env : Env) (sc : Sc) : Op → String
  | .atom a => showAt a
  | .pair a b => "(" ++ showAt a ++ ", " ++ showAt b ++ ")"
  | .inl t a => "inl[" ++ showTy env sc 0 t ++ "] " ++ showAt a
  | .inr t a => "inr[" ++ showTy env sc 0 t ++ "] " ++ showAt a
  | .add a b => showAt a ++ " + " ++ showAt b
  | .sub a b => showAt a ++ " - " ++ showAt b
  | .new a (some t) => "new[" ++ showTy env sc 0 t ++ "] " ++ showAt a | .new a none => "new " ++ showAt a
  | .null μ t => "null : " ++ showTy env sc 0 (.ptrOpt μ t)
  | .fold a t => "fold " ++ showAt a ++ " : " ++ showTy env sc 0 t
  | .publish a => "publish " ++ showAt a
  | .intoRgn r a => "intoRgn " ++ nameStr r ++ " " ++ showAt a
  | .newBuf n t => "newBuf[" ++ showTy env sc 0 t ++ "] " ++ showAt n
  | .idx b i => showAt b ++ "[" ++ showAt i ++ "]"
  | .bufInit b i v => "bufInit " ++ showAt b ++ " " ++ showAt i ++ " " ++ showAt v
  | .fld i a => "fld " ++ toString i ++ " " ++ showAt a
  | .load acq a => "load " ++ (if acq then "acq " else "") ++ showAt a
  | .store rel a v t => "store " ++ (if rel then "rel " else "") ++ showAt a ++ " " ++ showAt v ++
      (match t with | some t => " with " ++ showAt t | none => "")
  | .fence f => "fence " ++ nameOf fenceNames f
  | .mkWord r P v t => "mkWord " ++ nameStr r ++ " " ++ showProto env P ++ " " ++ showAt v ++ " " ++ showAt t
  | .mkTicket r N P v t => "mkTicket " ++ nameStr r ++ " " ++ showProto env N ++ " " ++ showProto env P ++ " " ++
      showAt v ++ " " ++ showAt t
  | .claim a t => "claim " ++ showAt a ++ " with " ++ showAt t
  | .tcall .spawn f is a T ts => "spawn " ++ nameStr f ++
      (if ts.isEmpty then "" else "[" ++ ", ".intercalate (ts.map (showTy env sc 0)) ++ "]") ++
      (if is.isEmpty then "" else "{" ++ ", ".intercalate (is.map nameStr) ++ "}") ++
      " " ++ showAt a ++ " : " ++ showTy env sc 0 T
  | .tcall .spawnI f is a T ts => "spawnI " ++ showCall env sc f is a ts ++ " : " ++ showTy env sc 0 T
  | .ext (.regAt n w acc st tk k) a =>
      "regAt[" ++ toString k ++ " of " ++ showTy env sc 0 (.opq (.blk n w acc st tk)) ++ "] " ++ showAt a
  | .ext (.mmioRD d w acc mo) a =>
      "mmioReadD[" ++ showIdx sc 0 d ++ s!", {w.bits}, {acc.name}, {mo.name}] " ++ showAt a
  | .ext (.mmioWD d w acc mo) a =>
      "mmioWriteD[" ++ showIdx sc 0 d ++ s!", {w.bits}, {acc.name}, {mo.name}] " ++ showAt a
  | .ext (.regAtD d n w acc st tk k) a =>
      "regAtD[" ++ toString k ++ " of " ++ showTy env sc 0 (.opq (.blkD d n w acc st tk)) ++ "] " ++ showAt a
  | .ext (.devMap d τ k) a =>
      "devMap[" ++ showIdx sc 0 d ++ ", " ++ showTy env sc 0 τ ++
        (match k with | some k => ", " ++ showIdx sc 0 k | none => "") ++ "] " ++ showAt a
  | .ext (.devUnmap d) a => "devUnmap[" ++ showIdx sc 0 d ++ "] " ++ showAt a
  | .ext n a => (showWinExt sc n).getD n.name ++ " " ++ showAt a
  | .isTy a τ => "isTy[" ++ showTy env sc 0 τ ++ "] " ++ showAt a
  | .devNew hd len τ => "devNew[" ++ showTy env sc 0 τ ++ "] " ++ showAt hd ++
      (match len with | some l => " " ++ showAt l | none => "")
  | .fetch o acq rel a v => "fetch " ++ nameOf fetchNames o ++ " " ++ (if acq then "acq " else "") ++
      (if rel then "rel " else "") ++ showAt a ++ " " ++ showAt v
  | .mkWord2 r P v0 v1 t => "mkWord2 " ++ nameStr r ++ " " ++ showProto2 env P ++ " (" ++ showAt v0 ++ ", " ++
      showAt v1 ++ ") " ++ showAt t
  | .ldp acq a n0 n1 => "ldp " ++ (if acq then "acq " else "") ++ showAt a ++ " as (" ++ nameStr n0 ++ ", " ++
      nameStr n1 ++ ")"
  | .stp rel a v0 v1 t => "stp " ++ (if rel then "rel " else "") ++ showAt a ++ " (" ++ showAt v0 ++ ", " ++
      showAt v1 ++ ") with " ++ showAt t
  | .mkEPair r P v0 v1 => "mkEPair " ++ nameStr r ++ " " ++ showEC env P ++ " (" ++ showAt v0 ++ ", " ++
      showAt v1 ++ ")"
  | .pack a w t => "pack " ++ showAt a ++ " at " ++ nameStr w ++ " : " ++ showTy env sc 0 t
  | .packT a σ t => "pack " ++ showAt a ++ " at [" ++ showTy env sc 0 σ ++ "] : " ++ showTy env sc 0 t
  | .validate x => "validate " ++ nameStr x
  | .call f is a ts => showCall env sc f is a ts
  | .borrow c t => "borrow " ++ showCap c ++ " " ++ showAt t
  | .endBorrow t => "endBorrow " ++ showAt t
  | .xchg a v => "xchg " ++ showAt a ++ " " ++ showAt v
  | .fnptr f => "fnptr " ++ nameStr f
  | .callc f a => "callc " ++ showAt f ++ " " ++ showAt a
  | .rem a n => showAt a ++ " mod " ++ showAt n
  | .nameI a => "nameI " ++ showAt a
  | .xchgAt b i v => "xchg " ++ showAt b ++ "[" ++ showAt i ++ "] " ++ showAt v
  | .loadAt b i => "load " ++ showAt b ++ "[" ++ showAt i ++ "]"
  | .bits o a b => "bits " ++ nameOf bitNames o ++ " " ++ showAt a ++ " " ++ showAt b
  | .bit1 o a => "bit1 " ++ nameOf bit1Names o ++ " " ++ showAt a
  | .vmatch lo hi b => "vmatch " ++ showAt lo ++ " " ++ showAt hi ++ " " ++ showAt b
  | .band a m => showAt a ++ " & " ++ showAt m
  | .zero t => "zero[" ++ showTy env sc 0 t ++ "]"
  | .loadAtF b i p => "load " ++ showAt b ++ "[" ++ showAt i ++ "]" ++ showPath p
  | .xchgAtF b i p v => "xchg " ++ showAt b ++ "[" ++ showAt i ++ "]" ++ showPath p ++ " " ++ showAt v
  | .freeze t => "freeze " ++ showAt t
  | .cvt sg w a => "cvt " ++ fixName sg w ++ " " ++ showAt a
  | .toInt a => "toInt " ++ showAt a
  | .asLanes sg w a => "asLanes " ++ fixName sg w ++ " " ++ showAt a
  | .fop o a b => "fop " ++ nameOf fopNames o ++ " " ++ showAt a ++ " " ++ showAt b
  | .fcmp o a b => "fcmp " ++ nameOf fcmpNames o ++ " " ++ showAt a ++ " " ++ showAt b
  | .fop1 o a => "fop1 " ++ nameOf fop1Names o ++ " " ++ showAt a
  | .lane a j => "lane " ++ showAt a ++ " " ++ showAt j
  | .setLane a j v => "setLane " ++ showAt a ++ " " ++ showAt j ++ " " ++ showAt v
  | .ldl b i => "ldl " ++ showAt b ++ " " ++ showAt i
  | .stl b i v => "stl " ++ showAt b ++ " " ++ showAt i ++ " " ++ showAt v
  | .ldlw b i j => "ldlw " ++ showAt b ++ " " ++ showAt i ++ " " ++ showAt j
  | .stlw b i j v => "stlw " ++ showAt b ++ " " ++ showAt i ++ " " ++ showAt j ++ " " ++ showAt v

def showExprLines (env : Env) (sc : Sc) (d : Nat) : Expr → List (Nat × String)
  | .let_ x op e =>
      (d, "let " ++ nameStr x ++ " = " ++ showOp env sc op) ::
        showExprLines env (sc.step env.lib (.let_ x op e) 0 (afterOp · x op)) d e
  | .split a x y e =>
      (d, "let (" ++ nameStr x ++ ", " ++ nameStr y ++ ") = " ++ showAt a) ::
        showExprLines env (sc.step env.lib (.split a x y e) 0 id) d e
  | .unpack a i x e =>
      (d, "let <" ++ nameStr i ++ ", " ++ nameStr x ++ "> = unpack " ++ showAt a) ::
        showExprLines env (sc.step env.lib (.unpack a i x e) 0 (·.pushI i)) d e
  | .unpackT a al x e =>
      (d, "let <[" ++ nameStr al ++ "], " ++ nameStr x ++ "> = unpack " ++ showAt a) ::
        showExprLines env ((sc.pushT al).step env.lib (.unpackT a al x e) 0 id) d e
  | .region a r p t e =>
      (d, "let <" ++ nameStr r ++ ", " ++ nameStr p ++ ", " ++ nameStr t ++ "> = region " ++ showAt a) ::
        showExprLines env (sc.step env.lib (.region a r p t e) 0 (·.pushI r)) d e
  | .openPub a r p c e =>
      (d, "let <" ++ nameStr r ++ ", " ++ nameStr p ++ ", " ++ nameStr c ++ "> = openPub " ++ showAt a) ::
        showExprLines env (sc.step env.lib (.openPub a r p c e) 0 (·.pushI r)) d e
  | .case a x e₁ y e₂ =>
      let hd : Expr := .case a x e₁ y e₂
      [(d, "case " ++ showAt a ++ " of"), (d + 1, "inl " ++ nameStr x ++ " =>")] ++
      showExprLines env (sc.step env.lib hd 0 id) (d + 2) e₁ ++
      [(d + 1, "inr " ++ nameStr y ++ " =>")] ++ showExprLines env (sc.step env.lib hd 1 id) (d + 2) e₂
  | .parity a k ev od =>
      let hd : Expr := .parity a k ev od
      [(d, "parity " ++ showAt a ++ " of"), (d + 1, "2" ++ nameStr k ++ " =>")] ++
      showExprLines env (sc.step env.lib hd 0 (·.pushI k)) (d + 2) ev ++
      [(d + 1, "2" ++ nameStr k ++ "+1 =>")] ++ showExprLines env (sc.step env.lib hd 1 (·.pushI k)) (d + 2) od
  | .ifeq a b yes no =>
      let hd : Expr := .ifeq a b yes no
      [(d, "if " ++ showAt a ++ " = " ++ showAt b ++ " then")] ++
      showExprLines env (sc.step env.lib hd 0 id) (d + 1) yes ++
      [(d, "else")] ++ showExprLines env (sc.step env.lib hd 1 Sc.barrier) (d + 1) no
  | .iflt a b x lt ge =>
      let hd : Expr := .iflt a b x lt ge
      [(d, "iflt " ++ showAt a ++ " < " ++ showAt b ++ " as " ++ nameStr x ++ " then")] ++
      showExprLines env (sc.step env.lib hd 0 fun s => (s.pushI (x ++ "_d")).pushI x) (d + 1) lt ++
      [(d, "else")] ++ showExprLines env (sc.step env.lib hd 1 fun s => (s.pushI (x ++ "»e")).pushI x) (d + 1) ge
  | .ifnull a e₁ x e₂ =>
      let hd : Expr := .ifnull a e₁ x e₂
      [(d, "ifnull " ++ showAt a ++ " then")] ++ showExprLines env (sc.step env.lib hd 0 id) (d + 1) e₁ ++
      [(d, "else " ++ nameStr x ++ " =>")] ++ showExprLines env (sc.step env.lib hd 1 id) (d + 1) e₂
  | .cas acq rel w e v t ok fail =>
      let hd : Expr := .cas acq rel w e v t ok fail
      [(d, "cas " ++ (if acq then "acq " else "") ++ (if rel then "rel " else "") ++ showAt w ++ " " ++
           showAt e ++ " -> " ++ showAt v ++ " as " ++ nameStr t ++ " then")] ++
      showExprLines env (sc.step env.lib hd 0 id) (d + 1) ok ++ [(d, "else")] ++
      showExprLines env (sc.step env.lib hd 1 id) (d + 1) fail
  | .casp acq rel w e0 e1 v0 v1 t ok fail =>
      let hd : Expr := .casp acq rel w e0 e1 v0 v1 t ok fail
      [(d, "casp " ++ (if acq then "acq " else "") ++ (if rel then "rel " else "") ++ showAt w ++ " (" ++
           showAt e0 ++ ", " ++ showAt e1 ++ ") -> (" ++ showAt v0 ++ ", " ++ showAt v1 ++ ") as " ++
           nameStr t ++ " then")] ++
      showExprLines env (sc.step env.lib hd 0 id) (d + 1) ok ++ [(d, "else")] ++
      showExprLines env (sc.step env.lib hd 1 id) (d + 1) fail
  | .ret a => [(d, "ret " ++ showAt a)]
  | .tail f is a ts => [(d, "tail " ++ showCall env sc f is a ts)]

def render (ls : List (Nat × String)) : String :=
  "\n".intercalate (ls.map fun (i, s) => String.join (List.replicate i "  ") ++ s)

def declSc (d : Decl) : Sc × List String :=
  let rec names : List Kind → List String → List String
    | [], acc => acc.reverse
    | _ :: ks, acc => names ks (freshIn tvPool acc "t" :: acc)
  let tns := names d.tparams []
  ({ tvs := tns.reverse, ivs := d.idx.reverse.map some, cx := some (Scope.start d) }, tns)

def showDecl (d : Decl) (env : Env := {}) : String :=
  let (sc, tns) := declSc d
  let tps := (tns.zip d.tparams).map fun (a, κ) => if κ == {} then a else a ++ " : " ++ showKind κ
  let head := (match d.kind with
      | .plain => "" | .device => "device "
      | .restricted f s ro lp => s!"restricted[fuel {f}, stack {s}" ++
          (match lp with | some B => s!", loop {B}" | none => "") ++ (if ro then ", ro" else "") ++ "] ") ++
    "def " ++ nameStr d.name ++
    (if tps.isEmpty then "" else "[" ++ ", ".intercalate tps ++ "]") ++
    (if d.idx.isEmpty then "" else "{" ++ ", ".intercalate (d.idx.map fun r =>
      (if d.swapIdx.contains r then "swap " else "") ++ nameStr r) ++ "}") ++
    "(" ++ nameStr d.arg ++ " : " ++ showTy env sc 0 d.argTy ++ ") : " ++ showTy env sc 0 d.retTy ++ " ="
  render ((0, head) :: showExprLines { env with lib := d :: env.lib } sc 1 d.body)

/-- Each block printed knowing the blocks before it, as `parseProg` reads them. -/
def showProg (p : Prog) (env : Env := {}) : String :=
  let rec go : Prog → Env → List String
    | [], _ => []
    | d :: ds, env => showDecl d env :: go ds { env with lib := d :: env.lib }
  "\n\n".intercalate (go p env)
def showType (t : Ty) (env : Env := {}) (idx : List String := []) : String :=
  showTy env { ivs := idx.reverse.map some } 0 t
def showExpr (e : Expr) (env : Env := {}) (idx : List String := []) : String :=
  render (showExprLines env { ivs := idx.reverse.map some } 0 e)

/-! ## Equality, for the round-trip tests -/

def sameExpr (a b : Expr) : Bool := toString (repr a) == toString (repr b)
def sameOp (a b : Op) : Bool := toString (repr a) == toString (repr b)
def sameDecl (a b : Decl) : Bool :=
  a.name == b.name && a.kind == b.kind && a.tparams == b.tparams && a.idx == b.idx && a.swapIdx == b.swapIdx &&
  a.arg == b.arg &&
  a.argTy == b.argTy && a.retTy == b.retTy && sameExpr a.body b.body

/-- `parse (show d) = d`. -/
def roundTrips (d : Decl) (env : Env := {}) : Bool :=
  match parseDecl (showDecl d env) env with
  | .ok d' => sameDecl d d'
  | .error _ => false

/-- For a failing round trip: what went wrong. -/
def roundTripReport (d : Decl) (env : Env := {}) : String :=
  let s := showDecl d env
  match parseDecl s env with
  | .ok d' => if sameDecl d d' then "ok" else s!"{d.name}: reparsed to a different AST\n{s}"
  | .error e => s!"{d.name}: {e}\n{s}"

end SceSyntax
