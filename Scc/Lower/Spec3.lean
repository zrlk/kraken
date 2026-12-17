import Scc.Lower.Spec2

/-!
# The fragment `Accepted3a`: `Accepted2` with tail calls between ordinary blocks

`Accepted3a` widens `Accepted2` (`Scc/Lower/Spec2.lean`) by one terminator:
in an ordinary block (`plain2`'s `f(x : Int) : Int`), a body may end, on any
path, in a **tail call** `tail g(a)` of an ordinary block `g`, declared
anywhere in the program (before, after, or the block itself), so tail calls
may form cycles (loops and mutual recursion). The lowering emits
`tail g [w]` (`Scc/Lower/Term.lean`): the argument's word into the first
argument register, the frame's teardown and a jump, so a tail call does not
grow the stack.

* **Where**: only in ordinary blocks; `main`, the setup block, the extern and
  its loop keep `Accepted2`'s bodies (`decls3` checks `main` with `main2` and
  the setup block with `setup2`, unchanged).
* **The callee** (`body3`'s `tail` arm): one of the program's ordinary
  blocks (`plainNames`: not `main`, not the setup block, not the extern or
  its loop), no index or type arguments, its operand an atom in scope.
* **Layouts** (`tailsOk3`): at every tail call, the operand's word layout is
  the callee's parameter layout and the callee's result type is the
  caller's, literals dropped (ordinary blocks are `Int` to `Int`, so the
  operand is one word: `maxArgs` and the argument registers are never
  exceeded, and no argument is passed on the stack).
* **Plain calls stay acyclic** (`decls3`, as `decls2`: a plain call names a
  block declared earlier), and **the call ranks are finite** (`rankOk3`):
  the least solution of `rank f = max (rank g + 1 over f's plain callees g)
  (rank g over f's tail callees g)` is reached within `|p| + 1` rounds from
  zero, which fails exactly when a cycle of the call graph passes through a
  plain call (the stack would grow without bound; `Scc.Lower.stackNeed`
  refuses such programs too). Every cycle is then made of tail calls only.
* **Bounded blocks** (`blocksOk3`): as `blocksOk2`, a tail call of one word
  weighing `Scc.IR.termWeight (.tail g [w]) = 2`.
* The other checks are `Accepted2`'s, unchanged (their walkers treat a tail
  call as a leaf: `litWalk2` records the point, and `termKey2` gives it its
  catch-all key `(10, "", 0)`, the same for every tail call whatever its
  callee or operand. Points sharing a key share `imms2Of`'s entry, so
  `immsCoherent2` refuses a program in which a variable of the same name is
  bound to different literals at two tail-call points, whether or not it is
  the operand; literal operands themselves do not matter (`tail g(3)` and
  `tail g(4)` in two blocks are accepted). `ret` points with equal operands
  behave the same way in `Accepted2`. The check only refuses more).

Not in the fragment, beyond `Accepted2`'s list: tail calls in `main` or the
setup block, tail calls of the extern, its loop, `main` or the setup block,
tail calls with index or type arguments, and tail calls whose operand is not
one word.
-/

open CoreLang CoreTerm

namespace Scc.Lower

open Scc.Frontend (printLoopD printExtD declIs)

/-- What an `Accepted3a` body may use: `Accepted2`'s (`Cx2`) and the blocks
it may tail-call (`tails`). -/
structure Cx3 extends Cx2 where
  tails : List String

/-- **An `Accepted3a` body**: `body2`, and a tail call `tail g(a)` of a
block of `tails`, with no index or type arguments, `a` an atom in scope. -/
def body3 (cx : Cx3) (cs bufs : List (String × Nat)) (scope : List String) : Expr → Bool
  | .let_ x (.atom a) e => atom1 scope a && body3 cx (bindC x (constOf cs a) cs) (unbuf x bufs) (x :: scope) e
  | .let_ x (.add a b) e => atom1 scope a && atom1 scope b && body3 cx (unbuf x cs) (unbuf x bufs) (x :: scope) e
  | .let_ x (.sub a b) e => atom1 scope a && atom1 scope b && body3 cx (unbuf x cs) (unbuf x bufs) (x :: scope) e
  | .let_ x (.call g is a ts) e =>
      (if cx.ext && g == "print" then cx.earlier.contains "print" && is.length == 1 && ts.isEmpty
        else callee2 cx.toCx2 g && is.isEmpty && ts.isEmpty) &&
        atom1 scope a && body3 cx (unbuf x cs) (unbuf x bufs) (x :: scope) e
  | .let_ x (.nameI a) e => atom1 scope a && body3 cx (bindC x (constOf cs a) cs) (unbuf x bufs) (x :: scope) e
  | .let_ x (.newBuf n τ) e =>
      cx.alloc && atom1 scope n && elem2 τ &&
        (match constOf cs n with
          | some k => decide (1 ≤ k) && decide (k < 2 ^ 28) &&
              body3 cx (unbuf x cs) ((x, k) :: unbuf x bufs) (x :: scope) e
          | none => false)
  | .let_ x (.asLanes _ _ a) e => atom1 scope a && body3 cx (unbuf x cs) (unbuf x bufs) (x :: scope) e
  | .let_ x (.xchgAt (.var b) (.lit i) v) e =>
      cx.alloc && (match bufs.lookup b with | some n => decide (i < n) | none => false) && atom1 scope v &&
        body3 cx (unbuf x cs) (unbuf x bufs) (x :: scope) e
  | .let_ x (.pair a b) e => atom1 scope a && atom1 scope b && body3 cx (unbuf x cs) (unbuf x bufs) (x :: scope) e
  | .let_ x (.pack a _ _) e => atom1 scope a && body3 cx (unbuf x cs) (unbuf x bufs) (x :: scope) e
  | .split a x y e =>
      atom1 scope a && body3 cx (unbuf y (unbuf x cs)) (unbuf y (unbuf x bufs)) (y :: x :: scope) e
  | .unpack a i x e =>
      atom1 scope a && body3 cx (unbuf x (unbuf i cs)) (unbuf x (unbuf i bufs)) (x :: scope) e
  | .ifeq a b yes no =>
      atom1 scope a && atom1 scope b && body3 cx cs bufs scope yes && body3 cx cs bufs scope no
  | .iflt .. => false
  | .ret a => atom1 scope a
  | .tail g is a ts => cx.tails.contains g && is.isEmpty && ts.isEmpty && atom1 scope a
  | _ => false

/-- An ordinary block `f(x : Int) : Int`, an `Accepted3a` body without
buffers, tail-calling blocks of `tails`. -/
def plain3 (earlier : List String) (excl : List String) (ext : Bool) (tails : List String) (d : Decl) : Bool :=
  d.tparams.isEmpty && d.idx.isEmpty && d.retTy == .int && d.argTy == .int &&
    body3 ⟨⟨false, earlier, excl, ext⟩, tails⟩ [] [] (params2 d) d.body

/-- **An `Accepted3a` block**: `decl2`, with `plain3` for an ordinary block. -/
def decl3 (earlier : List String) (setup : Option Ty) (ext : Bool) (tails : List String) (d : Decl) : Bool :=
  let excl := reserved setup ext
  if isPrintExt d then declIs d printExtD && earlier.contains "printL"
  else if ext && d.name == "printL" then declIs d printLoopD
  else if d.name == "main" then main2 earlier excl ext setup d
  else match setup with
    | some s => if d.name == "rodata" then setup2 earlier excl ext s d else plain3 earlier excl ext tails d
    | none => plain3 earlier excl ext tails d

/-- The blocks of `p` in order, each `decl3` with the blocks before it. -/
def decls3 (earlier : List String) (setup : Option Ty) (ext : Bool) (tails : List String) : Prog → Bool
  | [] => true
  | d :: ds => decl3 earlier setup ext tails d && decls3 (d.name :: earlier) setup ext tails ds

/-- **The ordinary blocks** of `p` (those `decl3` checks with `plain3`):
not the extern, not its loop, not `main`, not the setup block. -/
def plainNames (p : Prog) : List String :=
  (p.filter fun d => !isPrintExt d && !(hasPrint p && d.name == "printL") && d.name != "main" &&
    !((setupOf p).isSome && d.name == "rodata")).map (·.name)

/-- **Tail calls agree with the walk**: at every tail call of every block,
the operand has the callee's parameter layout and the callee's result type
is the block's, literals dropped. -/
def tailsOk3 (p : Prog) : Bool :=
  p.all fun d => (litWalk2 p ((params2 d).map (·, shapeOf d.argTy)) d.body).all fun q =>
    match q.1 with
    | .tail g _ a _ => (litAt q.2 a).erase == argShape p g && (p.find? (·.name == g)).map (·.retTy) == some d.retTy
    | _ => true

/-! ## Call ranks -/

/-- The blocks a body calls (plain calls, the extern's included). -/
def plainCalls : Expr → List String
  | .let_ _ (.call g _ _ _) e => g :: plainCalls e
  | .let_ _ _ e => plainCalls e
  | .split _ _ _ e => plainCalls e
  | .unpack _ _ _ e => plainCalls e
  | .ifeq _ _ y n => plainCalls y ++ plainCalls n
  | _ => []

/-- The blocks a body tail-calls. -/
def tailCalls : Expr → List String
  | .let_ _ _ e => tailCalls e
  | .split _ _ _ e => tailCalls e
  | .unpack _ _ _ e => tailCalls e
  | .ifeq _ _ y n => tailCalls y ++ tailCalls n
  | .tail g _ _ _ => [g]
  | _ => []

/-- A block's rank in `m` (`0` if it has none). -/
def rankIn (m : List (String × Nat)) (g : String) : Nat := (m.lookup g).getD 0

/-- **One round of the ranks**: each block's rank is the most of its plain
callees' ranks plus one and its tail callees' ranks. -/
def rankStep (p : Prog) (m : List (String × Nat)) : List (String × Nat) :=
  p.map fun d => (d.name, max ((plainCalls d.body).foldl (fun a g => max a (rankIn m g + 1)) 0)
    ((tailCalls d.body).foldl (fun a g => max a (rankIn m g)) 0))

/-- The ranks after `|p| + 1` rounds from zero. -/
def ranks (p : Prog) : List (String × Nat) :=
  (List.range (p.length + 1)).foldl (fun m _ => rankStep p m) (p.map (·.name, 0))

/-- **The call ranks are finite** (see the module docstring): the ranks
after `|p| + 1` rounds are a solution. -/
def rankOk3 (p : Prog) : Bool := rankStep p (ranks p) == ranks p

/-! ## Bounded blocks -/

/-- **The weight of the block starting at `e`** (`openW2`), a tail call of
one word weighing `2` (`Scc.IR.termWeight`). -/
def openW3 (ext : Bool) (rw : Nat) : Expr → Nat
  | .let_ _ (.add _ _) e => openW3 ext rw e + 1
  | .let_ _ (.sub _ _) e => openW3 ext rw e + 1
  | .let_ _ (.call g ..) e => openW3 ext rw e + (if ext && g == "print" then 8 else 3)
  | .let_ _ (.newBuf ..) e => openW3 ext rw e + 5
  | .let_ _ (.xchgAt ..) e => openW3 ext rw e + 2
  | .let_ _ _ e => openW3 ext rw e
  | .split _ _ _ e => openW3 ext rw e
  | .unpack _ _ _ e => openW3 ext rw e
  | .ifeq .. => 1
  | .ret _ => 1 + rw
  | .tail .. => 2
  | _ => 0

/-- **The heaviest block started inside `e`** (`armsW2`, with `openW3`). -/
def armsW3 (ext : Bool) (rw : Nat) : Expr → Nat
  | .let_ _ _ e => armsW3 ext rw e
  | .split _ _ _ e => armsW3 ext rw e
  | .unpack _ _ _ e => armsW3 ext rw e
  | .ifeq _ _ y n =>
      max (max (openW3 ext rw y) (armsW3 ext rw y)) (max (openW3 ext rw n) (armsW3 ext rw n))
  | _ => 0

/-- **Bounded blocks** (`blocksOk2`, with `openW3` and `armsW3`). -/
def blocksOk3 (p : Prog) : Bool :=
  p.all fun d => isPrintExt d || (hasPrint p && d.name == "printL") ||
    (decide ((Scc.Obj.valWords d.argTy).getD 0 +
        openW3 (hasPrint p) ((Scc.Obj.valWords d.retTy).getD 0) d.body ≤ Scc.IR.maxBlockLen) &&
      decide (armsW3 (hasPrint p) ((Scc.Obj.valWords d.retTy).getD 0) d.body ≤ Scc.IR.maxBlockLen))

/-! ## The fragment -/

/-- **The fragment `Accepted3a`** (see the module docstring): `Accepted2`'s
checks with `decls3` (tail calls between ordinary blocks) and `blocksOk3`,
tail calls that agree with the walk (`tailsOk3`), and finite call ranks
(`rankOk3`). -/
def Accepted3a (p : Prog) : Bool :=
  blocksOk3 p && (p.map (·.name)).Nodup && p.any (·.name == "main") &&
    decls3 [] (setupOf p) (hasPrint p) (plainNames p) p &&
    setupPresent p && immsCoherent2 p && layoutOk2 p && refOk2 p && callsOk2 p && tailsOk3 p &&
    countsOk2 p && setupArgOk2 p && rankOk3 p

/-! ## Examples -/

/-- `even`/`odd` by mutual tail calls (a countdown with the saturating `-`),
`main` calling `even`. -/
private def evenOdd : Prog :=
  [{ name := "even", idx := [], arg := "n", argTy := .int, retTy := .int,
     body := .ifeq (.var "n") (.lit 0) (.ret (.lit 1))
       (.let_ "m" (.sub (.var "n") (.lit 1)) (.tail "odd" [] (.var "m"))) },
   { name := "odd", idx := [], arg := "n", argTy := .int, retTy := .int,
     body := .ifeq (.var "n") (.lit 0) (.ret (.lit 0))
       (.let_ "m" (.sub (.var "n") (.lit 1)) (.tail "even" [] (.var "m"))) },
   { name := "main", idx := [], arg := "u", argTy := .unit, retTy := .int,
     body := .let_ "r" (.call "even" [] (.lit 10) []) (.ret (.var "r")) }]

#guard Accepted3a evenOdd
#guard !Accepted2 evenOdd
#guard ranks evenOdd == [("even", 0), ("odd", 0), ("main", 1)]

/-- A tail call from `main` is not in the fragment. -/
private def mainTail : Prog :=
  [{ name := "f", idx := [], arg := "n", argTy := .int, retTy := .int, body := .ret (.var "n") },
   { name := "main", idx := [], arg := "u", argTy := .unit, retTy := .int, body := .tail "f" [] (.lit 3) }]

#guard !Accepted3a mainTail

/-- A cycle through a plain call: `f` tail-calls `g`, `g` calls `f` (declared
earlier). The ranks diverge. -/
private def plainCycle : Prog :=
  [{ name := "f", idx := [], arg := "n", argTy := .int, retTy := .int, body := .tail "g" [] (.var "n") },
   { name := "g", idx := [], arg := "n", argTy := .int, retTy := .int,
     body := .let_ "r" (.call "f" [] (.var "n") []) (.ret (.var "r")) },
   { name := "main", idx := [], arg := "u", argTy := .unit, retTy := .int,
     body := .let_ "r" (.call "g" [] (.lit 1) []) (.ret (.var "r")) }]

#guard !rankOk3 plainCycle
#guard !Accepted3a plainCycle

/-- A countdown by a self tail call, `main` calling it. -/
private def countdown : Prog :=
  [{ name := "cd", idx := [], arg := "n", argTy := .int, retTy := .int,
     body := .ifeq (.var "n") (.lit 0) (.ret (.lit 0)) (.let_ "m" (.sub (.var "n") (.lit 1)) (.tail "cd" [] (.var "m"))) },
   { name := "main", idx := [], arg := "u", argTy := .unit, retTy := .int,
     body := .let_ "r" (.call "cd" [] (.lit 10) []) (.ret (.var "r")) }]

#guard Accepted3a countdown
#guard !Accepted2 countdown
#guard ranks countdown == [("cd", 0), ("main", 1)]

/-- An ordinary block `f` with body `b`. -/
private def blockF (b : Expr) : Decl :=
  { name := "f", idx := [], arg := "n", argTy := .int, retTy := .int, body := b }

/-- `main(u : Unit) : Int` calling `f`. -/
private def mainF : Decl :=
  { name := "main", idx := [], arg := "u", argTy := .unit, retTy := .int,
    body := .let_ "r" (.call "f" [] (.lit 10) []) (.ret (.var "r")) }

/-- With the extern: `f` returns, or tail-calls the extern or its loop. -/
private def withExt (b : Expr) : Prog := [printLoopD, printExtD, blockF b, mainF]

#guard Accepted3a (withExt (.ret (.var "n")))
#guard !Accepted3a (withExt (.tail "print" [] (.var "n") []))
#guard !Accepted3a (withExt (.tail "printL" [] (.var "n") []))

/-- With the setup block `rodata`: `f` returns, or tail-calls `rodata`. -/
private def withSetup (b : Expr) : Prog :=
  [{ name := "rodata", idx := [], arg := "u", argTy := .unit, retTy := .int, body := .ret (.lit 5) },
   blockF b,
   { name := "main", idx := [], arg := "a", argTy := .prod .int (.ptr .pub .void), retTy := .int,
     body := .split (.var "a") "s" "t" (.let_ "r" (.call "f" [] (.var "s") []) (.ret (.var "r"))) }]

#guard Accepted3a (withSetup (.ret (.var "n")))
#guard !Accepted3a (withSetup (.tail "rodata" [] (.var "n") []))

-- A tail call of `main` is not in the fragment.
#guard Accepted3a [blockF (.ret (.var "n")), mainF]
#guard !Accepted3a [blockF (.tail "main" [] (.var "n") []), mainF]

/-- The block `g(n : Int) : Int` returning `n`. -/
private def blockG : Decl :=
  { name := "g", idx := [], arg := "n", argTy := .int, retTy := .int, body := .ret (.var "n") }

/-- `f`'s body `b` with `g` and `main` calling `f`. -/
private def withG (b : Expr) : Prog := [blockG, blockF b, mainF]

#guard Accepted3a (withG (.tail "g" [] (.var "n") []))
-- `()` is not an atom a tail call may pass (`atom1`).
#guard !Accepted3a (withG (.tail "g" [] .unit []))
-- An index argument, a type argument, an undeclared callee: refused.
#guard !Accepted3a (withG (.tail "g" ["n"] (.var "n") []))
#guard !Accepted3a (withG (.tail "g" [] (.var "n") [.int]))
#guard !Accepted3a (withG (.tail "zz" [] (.var "n") []))

/-- A two-word operand for `g`'s one-word parameter: `body3` accepts it,
`tailsOk3` (the layouts) refuses it. -/
private def pairOpd : Prog := withG (.let_ "x" (.pair (.var "n") (.var "n")) (.tail "g" [] (.var "x") []))

#guard decls3 [] (setupOf pairOpd) (hasPrint pairOpd) (plainNames pairOpd) pairOpd
#guard !tailsOk3 pairOpd
#guard !Accepted3a pairOpd

/-- `f` and `h` ending in tail calls of `g` (bodies `bf`, `bh`), `main`
calling both. -/
private def twoTails (bf bh : Expr) : Prog :=
  [blockG, blockF bf, { name := "h", idx := [], arg := "n", argTy := .int, retTy := .int, body := bh },
   { name := "main", idx := [], arg := "u", argTy := .unit, retTy := .int,
     body := .let_ "r" (.call "f" [] (.lit 10) []) (.let_ "s" (.call "h" [] (.var "r") []) (.ret (.var "s"))) }]

-- Different literal operands at two tail-call points: accepted.
#guard Accepted3a (twoTails (.tail "g" [] (.lit 3) []) (.tail "g" [] (.lit 4) []))
-- `c` bound to different literals at two tail-call points: refused by
-- `immsCoherent2` alone, whether `c` is the operand or not.
#guard !Accepted3a (twoTails (.let_ "c" (.atom (.lit 1)) (.tail "g" [] (.var "c") []))
  (.let_ "c" (.atom (.lit 2)) (.tail "g" [] (.var "c") [])))
#guard !immsCoherent2 (twoTails (.let_ "c" (.atom (.lit 1)) (.tail "g" [] (.var "c") []))
  (.let_ "c" (.atom (.lit 2)) (.tail "g" [] (.var "c") [])))
#guard !Accepted3a (twoTails (.let_ "c" (.atom (.lit 1)) (.tail "g" [] (.var "n") []))
  (.let_ "c" (.atom (.lit 2)) (.tail "g" [] (.var "n") [])))
#guard Accepted3a (twoTails (.let_ "c" (.atom (.lit 1)) (.tail "g" [] (.var "c") []))
  (.let_ "c" (.atom (.lit 1)) (.tail "g" [] (.var "c") [])))

/-- The setup block with body `b`, `main` passing its result to `g`. -/
private def setupG (b : Expr) : Prog :=
  [blockG, { name := "rodata", idx := [], arg := "u", argTy := .unit, retTy := .int, body := b },
   { name := "main", idx := [], arg := "a", argTy := .prod .int (.ptr .pub .void), retTy := .int,
     body := .split (.var "a") "s" "t" (.let_ "r" (.call "g" [] (.var "s") []) (.ret (.var "r"))) }]

-- A tail call in the setup block: refused.
#guard Accepted3a (setupG (.ret (.lit 5)))
#guard !Accepted3a (setupG (.tail "g" [] (.lit 5) []))

end Scc.Lower
