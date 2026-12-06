import WeakCore.TermStartDI
import WeakCore.BindDecls
import WeakCore.BindRules
/-! TermStartL: the binding start.
One package per line, `∃l. Line[l] * Line[l]`, right-nested, in the wrapper's second variable `ln` beside the start
argument `a`. The wrapper (`boardTermL`) runs `setup`, then per line `k` opens the package, makes the line's slot
(`mkSlot`, with one `Line[l]` and a fresh thread-id cell), spawns `lineForever` on it (`spawnI`) and stores the line
thread's id; then it spawns the device thread on `(da, ids)`, `ids` the line threads' ids in `ln` order (`da` alone
when there are no lines, as `boardTermI`), and hands `main` the device and, per line, the slot package with the other
`Line[l]` (no line thread's id). The program is `progL p F S = p ++ BindDecls.bindDecls F S` (user `p`).
No slot-privacy claim is made here or by any field of `BoardOKL`: the slot rule is a checker rule (`checkDecl`), and
`Opq.line` takes the default arm of the opaque-value rules. -/
namespace TermStartL
open CoreLang CoreTerm CoreTyping TermRun TermSound TermCut TermScope TermInit TermStartW TermMain TermExtStep
open TermSys TermMem TermStep TermSpawn TermStartD TermStartDI
open WeakMem (Arch Ts)

def lineP : Ty := .iex (.prod (.opq (.line (.var 0))) (.opq (.line (.var 0))))

def lineTy : Nat → Ty
  | 0 => .unit
  | 1 => lineP
  | n + 2 => .prod lineP (lineTy (n + 1))

def isNumW (w : Word) : Bool := match w.val with | .num _ => true | _ => false

/-- The line component's shape check: the type is the generated constant and the words are `2 * L` number words
at view 0 and read timestamp 0 (their values are never read). -/
def lineArgOK (L : Nat) (t : Ty) (ws : List Word) : Bool :=
  t == lineTy L && ws.length == 2 * L && ws.all (fun w => w.view == 0 && w.rts == 0 && isNumW w)

structure BoardL where
  b : Board
  nLines : Nat
  lineArgs : List Word

def bcxL (bl : BoardL) : Cx := { vars := [("a", bl.b.argTy, true), ("ln", lineTy bl.nLines, true)], ret := .unit }

/-- The binding start's program: the user program, then the six binding routines at handler budgets `F S`. -/
abbrev progL (p : Prog) (F S : Nat) : Prog := p ++ BindDecls.bindDecls F S

/-- The slot type `Sl{r, l}` at handler budgets `F S` (lineRun's and lineForever's argument type), as source. -/
def slSrc (F S : Nat) : String :=
  "Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++
  toString F ++ " " ++ toString S ++ ") * Ptr pub E) * (Ptr pub ThreadId * Line[l])))"

/-- The slot word's protocol `<0!, 1 ; 0->1, 1->0>`, as `slSrc` spells it. -/
def slProto : CoreLang.Proto := { clauses := [⟨0, 0, true⟩, ⟨0, 1, false⟩], trans := [(0, 1, 0), (1, 0, 0)] }

/-- The handler package `∃(E : {share, noOwn}). Code(Ptr pub E, Unit; restricted F S) * Ptr pub E`. -/
def slHTy (F S : Nat) : Ty :=
  .tex { share := true, noOwn := true } (.prod (.code (.ptr .pub (.tvar 0)) .unit (.restricted F S false)) (.ptr .pub (.tvar 0)))

/-- `Sl{r, l}` (the type `slSrc` spells) with `r` the innermost index (`.var 0`) and `l` the next (`.var 1`): the
wrapper's scope just after opening line `k`'s package and then its slot package. A closed term, so the start does not
depend on the parser; the `#guard`s below check it equals the parse of `slSrc`. -/
def slTy (F S : Nat) : Ty :=
  .ptr .pub (.prod (.word (.var 0) slProto)
    (.prod (.ptr (.rgn (.var 0)) (slHTy F S)) (.prod (.ptr .pub .tid) (.opq (.line (.var 1))))))

/-- What `main` receives per line: `∃l. (∃r. Sl{r, l}) * Line[l]`. -/
def linePkgTy (F S : Nat) : Ty := .iex (.prod (.iex (slTy F S)) (.opq (.line (.var 0))))

-- The closed terms are today's parse of the source texts, at small (8 4) and release (2048 1024) budgets.
#guard slTy 8 4 == ((Syntax.parseTy (slSrc 8 4) {} ["l", "r"]).toOption).getD .unit
#guard slTy 2048 1024 == ((Syntax.parseTy (slSrc 2048 1024) {} ["l", "r"]).toOption).getD .unit
#guard linePkgTy 8 4 == ((Syntax.parseTy ("exists l. (exists r. " ++ slSrc 8 4 ++ ") * Line[l]") {} []).toOption).getD .unit
#guard linePkgTy 2048 1024 ==
  ((Syntax.parseTy ("exists l. (exists r. " ++ slSrc 2048 1024 ++ ") * Line[l]") {} []).toOption).getD .unit

/-- The wrapper's binder `x` of line `k`. -/
def blN (x : String) (k : Nat) : String := "bl_" ++ x ++ toString k

/-- Line `k` of the wrapper, its package in `pk`. -/
def lineSeg (F S k : Nat) (pk : String) (rest : Expr) : Expr :=
  .unpack (.var pk) (blN "l" k) (blN "g" k) <|
  .split (.var (blN "g" k)) (blN "g1" k) (blN "g2" k) <|
  .let_ (blN "c" k) (.new (.var "bl_me") (some .tid)) <|
  .let_ (blN "tc" k) (.publish (.var (blN "c" k))) <|
  .let_ (blN "a" k) (.pair (.var (blN "tc" k)) (.var (blN "g1" k))) <|
  .let_ (blN "b" k) (.call "mkSlot" [blN "l" k] (.var (blN "a" k))) <|
  .unpack (.var (blN "b" k)) (blN "r" k) (blN "s" k) <|
  .let_ (blN "t" k) (.tcall .spawnI "lineForever" [blN "r" k, blN "l" k] (.var (blN "s" k)) (slTy F S)) <|
  .let_ (blN "x" k) (.store false (.var (blN "tc" k)) (.var (blN "t" k)) none) <|
  .let_ (blN "q" k) (.pair (.var (blN "b" k)) (.var (blN "g2" k))) <|
  .let_ (blN "P" k) (.pack (.var (blN "q" k)) (blN "l" k) (linePkgTy F S)) rest

/-- Lines `k … k + n - 1`, the remaining packages in `cur` (right-nested), then `body`. -/
def linesGo (F S : Nat) (body : Expr) : Nat → Nat → String → Expr
  | _, 0, _ => body
  | k, 1, cur => lineSeg F S k cur body
  | k, n + 2, cur =>
      .split (.var cur) (blN "p" k) (blN "n" k) (lineSeg F S k (blN "p" k) (linesGo F S body (k + 1) (n + 1) (blN "n" k)))

/-- The binder holding lines `k … L`'s packages for `main`. -/
def zName (L k : Nat) : String := if k = L then blN "P" k else blN "z" k

/-- `z_k = (P_k, z_{k+1})` for `k = L - 1` down to `1`, then `e`. -/
def zLets (L : Nat) (e : Expr) : Expr :=
  ((List.range (L - 1)).reverse).foldr
    (fun i acc => .let_ (blN "z" (i + 1)) (.pair (.var (blN "P" (i + 1))) (.var (zName L (i + 2)))) acc) e

/-- The binder holding the ids of lines `k … L`'s threads for the device. -/
def idName (L k : Nat) : String := if k = L then blN "t" k else blN "i" k

/-- `i_k = (t_k, i_{k+1})` for `k = L - 1` down to `1`, then `e` (as `zLets`): the line threads' ids right-nested in
`ln` order. -/
def idLets (L : Nat) (e : Expr) : Expr :=
  ((List.range (L - 1)).reverse).foldr
    (fun i acc => .let_ (blN "i" (i + 1)) (.pair (.var (blN "t" (i + 1))) (.var (idName L (i + 2)))) acc) e

/-- **The binding start's wrapper body** at `L` lines and handler budgets `F S`. Setup, then the `L` lines (`lineSeg`),
then the device on `(da, ids)` with `ids` the line threads' ids in `ln` order (`da` alone when `L = 0`), then `main`
on `(ca, d)` (`L = 0`) or `(ca, (d, z))`, `z` the line packages right-nested (the shape of main's argument).
At `L = 0` the term is `boardTermI`'s (`boardTermL dev T rt 0 F S = boardTermI dev T rt` by rfl). -/
def boardTermL (dev : String) (T : Ty) (rt : Option Ty) (L F S : Nat) : Expr :=
  .let_ "s" (.call "setup" [] (.var "a")) <|
  .split (.var "s") "ca" "da" <|
  if L = 0 then
    .let_ "d" (.tcall .spawnI dev [] (.var "da") T) <|
    .let_ "m" (.pair (.var "ca") (.var "d")) (.let_ "r" (.call "main" [] (.var "m")) (exitTail rt))
  else
    .let_ "bl_me" (.ext .current .unit) <|
    linesGo F S
      (idLets L <|
        .let_ "bl_da" (.pair (.var "da") (.var (idName L 1))) <|
        .let_ "d" (.tcall .spawnI dev [] (.var "bl_da") T) <|
        zLets L <|
        .let_ "bl_dl" (.pair (.var "d") (.var (zName L 1))) <|
        .let_ "m" (.pair (.var "ca") (.var "bl_dl")) (.let_ "r" (.call "main" [] (.var "m")) (exitTail rt)))
      1 L "ln"

/-- The wrapper thread of the binding start (`p` is already `progL`). -/
def boardThL (p : Prog) (bl : BoardL) (F S : Nat) : TTh :=
  { term := boardTermL bl.b.dev bl.b.devTy (mainRet p) bl.nLines F S,
    env := [("a", bl.b.argTy, bl.b.args), ("ln", lineTy bl.nLines, bl.lineArgs)] }

/-- **The binding start** for the user program `p`: its wrapper thread alone, empty memory, empty trace. -/
def startDL (p : Prog) (bl : BoardL) (F S : Nat) : Cfg :=
  { mem := #[], ths := #[boardThL (progL p F S) bl F S], devLo := bl.b.devLo, nDev := bl.b.nDev,
    lbase := max (progL p F S).length (bl.b.devLo + bl.b.nDev) }

/-- **The binding start's conditions.** The `BoardOKI` fields over `progL p F S`, `bcxL` and `boardTermL`, and the
line fields. Shape checks, decidable at compile time: `checked`, `scope`, `devKind`, `wrap`, `wrapW`, `wrapScope`,
`wrapScan`, `argDrf`, `argTv`, `regsNodup`, `devCode`, `reserved`, `lines`, `noLineArg`, `devCells`, `lineDrf`,
`lineTv`, `noWinArg`. Word premises the runtime vouches for (as `arg`): `arg`, `lineArg`, `regsIn`. No field states or implies
that a line's slot is private. -/
structure BoardOKL (p : Prog) (bl : BoardL) (F S : Nat) : Prop where
  checked : checkProg (progL p F S) = .ok ()
  scope : ProgScopeOKW (progL p F S) = true
  devKind : (((progL p F S).find? (·.name == bl.b.dev)).map (·.kind == .device)).getD false = true
  wrap : check (progL p F S) (bcxL bl) (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S) = .ok ()
  wrapW : checkW (progL p F S) (bcxL bl) (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S) = .ok ()
  wrapScope : allOK (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S) = true
  /-- The wrapper allocates no refused type and makes no tainted call (`scan_boardI_clean`'s pair; for `boardTermL`
  it is a checked field, not a lemma). -/
  wrapScan : (scan annNew (progTgts (progL p F S)) [] (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S)).1 = [] ∧
    ∀ c ∈ (scan annNew (progTgts (progL p F S)) [] (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S)).2, c.2 = []
  argDrf : drf bl.b.argTy = true
  argTv : (TermClose.tb 0 bl.b.argTy && TermTv.mg bl.b.argTy && wrapOK bl.b.argTy) = true
  arg : BoardArgOK (progL p F S) bl.b
  /-- (Dev) every register names a device label of the start's range. -/
  regsIn : ∀ r v, bl.b.devOf r = some v → bl.b.devLo ≤ v ∧ v < bl.b.devLo + bl.b.nDev
  /-- (Dev) no register is listed twice. -/
  regsNodup : (bl.b.regs.map Prod.fst).Nodup
  /-- (Dev) the device labels lie above the code labels. -/
  devCode : bl.b.nDev = 0 ∨ (progL p F S).length ≤ bl.b.devLo
  /-- (Bind, I3) no user declaration calls, tail-calls, spawns or takes `fnptr` of lineRun, lineForever or mkSlot. -/
  reserved : BindRules.bindReservedOK p = true
  /-- the line words: `2 * L` number words at view 0 and read timestamp 0. -/
  lines : bl.lineArgs.length = 2 * bl.nLines ∧ bl.lineArgs.all (fun w => w.view == 0 && w.rts == 0 && isNumW w) = true
  /-- (Bind, I6) `Line[_]` enters only through `ln`: not in the start argument's type nor the device's. -/
  noLineArg : (BindRules.noLine bl.b.argTy && BindRules.noLine bl.b.devTy) = true
  /-- (T6) every cell the device argument hands to the device is one the device may hold. -/
  devCells : (CoreTerm.devCells bl.b.devTy).all devCellOK = true
  lineDrf : drf (lineTy bl.nLines) = true
  lineTv : (TermClose.tb 0 (lineTy bl.nLines) && TermTv.mg (lineTy bl.nLines) && wrapOK (lineTy bl.nLines)) = true
  /-- The line words form a resource-free value of `lineTy L`, laid out as it (`BoardArgOK`'s clauses 2–3). -/
  lineArg : (∀ i, VRR (fun _ => 0) (Cut (Eg0 (progL p F S) bl.b.devLo bl.b.nDev bl.b.devOf) i S0) (lineTy bl.nLines)
      (shp (lineTy bl.nLines)) bl.lineArgs .zero) ∧ Lay [] (lineTy bl.nLines) (lineTy bl.nLines) bl.lineArgs
  /-- (as `BoardOK`/`BoardOKI`) no window type in the start argument's type: window programs
  start at the window start (`TermStartP`). -/
  noWinArg : noWin bl.b.argTy = true

end TermStartL

open TermRun in
#guard TermStartL.lineArgOK 2 (TermStartL.lineTy 2) [cst (.num 1), cst (.num 2), cst (.num 3), cst (.num 4)]
open TermRun in
#guard !TermStartL.lineArgOK 2 (TermStartL.lineTy 2) [cst (.num 1), cst (.num 2), cst (.num 3)]
open TermRun in
#guard !TermStartL.lineArgOK 1 (TermStartL.lineTy 1) [cst (.num 1), cst (.loc ⟨0, 0⟩ 0)]
open TermRun in
#guard !TermStartL.lineArgOK 2 (TermStartL.lineTy 1) [cst (.num 1), cst (.num 2), cst (.num 3), cst (.num 4)]
open TermRun in
#guard !TermStartL.lineArgOK 1 (TermStartL.lineTy 1) [cst (.num 1), (⟨.num 2, 1, 0⟩ : Word)]
