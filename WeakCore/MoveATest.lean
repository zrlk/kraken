/-
# MoveATest — `nameI` on a plain `Int` and the index comparison `iflt` (the Lean constructor `iflt a b x lt ge`), checked

A driver-shaped program: read a size from memory (a plain `Int`), refuse zero with `ifeq`, name it with
`nameI` (a fresh index, no fact), compare it with the bound by `iflt` and index a buffer in the `lt`
branch.  Both bound forms: `n` (the `lt` branch records `n := i + d + 1`) and `n + 1` (records `n := i + d`).
Negatives pin the off-by-one cases and the refused shapes, each with its message.

Build: LEAN_PATH=… lean MoveATest.lean   (after BufSmoke.olean and Syntax.olean)
-/
import WeakCore.BufSmoke
import WeakCore.Syntax
open CoreLang CoreTerm TermRun TermSmoke

namespace MoveATest

def dcl (name : String) (argTy retTy : Ty) (body : Expr) (idx : List String := []) : Decl :=
  { name := name, idx := idx, arg := "a", argTy := argTy, retTy := retTy, body := body }

/-- The index parameter `n` (the only one: `var 0` in the block's context) and `n + 1`. -/
def nI : Idx := .var 0
def n1 : Idx := .add (.var 0) (.lit 1)

/-- A fully initialised `pub` buffer of `Int` with capacity `cap`. -/
def Bf (cap : Idx) : Ty := CoreLang.buf .pub .int cap cap

/-- Read slot `j` of `bf`. -/
def readAt (j : At) : Expr := lets [("l", .idx (v "bf") j), ("y", .load false (v "l"))] (.ret (v "y"))

/-- `drv{n}(c, (bf, k))`: `s = load c; if s = 0 then 0 else m = nameI s; iflt m < k as i then LT else GE`,
with `k : Int[bound]` and `bf` of capacity `cap`. -/
def drv (bound cap : Idx) (lt : Expr) (ge : Expr := .ret (.lit 0)) : Decl :=
  dcl "drv" (.prod (.ptr .pub .int) (.prod (Bf cap) (.intS bound))) .int
    (.split (v "a") "c" "r" (.split (v "r") "bf" "k"
      (lets [("s", .load false (v "c"))]
        (.ifeq (v "s") (.lit 0) (.ret (.lit 0))
          (lets [("m", .nameI (v "s"))]
            (.iflt (v "m") (v "k") "i" lt ge))))))
    ["n"]

/-! ### Accepted: both bound forms -/

-- bound `n + 1`, capacity `n + 1`: under `lt`, `i ≤ n`, so `i < n + 1`.
#guard accepts (checkDecl [] (drv n1 n1 (readAt (v "i"))))
-- bound `n`, capacity `n`: under `lt`, `n = i + d + 1`, so `i < n` (no nonzero premise: `n ≥ 1` follows).
#guard accepts (checkDecl [] (drv nI nI (readAt (v "i"))))
-- bound `n`, capacity `n + 1`: weaker use, still accepted.
#guard accepts (checkDecl [] (drv nI n1 (readAt (v "i"))))

/-! ### Refused: the off-by-one cases -/

-- index `= n` under bound `n` (capacity `n`).
#guard rejects (checkDecl [] (drv nI nI (readAt (v "k")))) "not provably below the capacity"
-- index `= n + 1` under bound `n + 1` (capacity `n + 1`).
#guard rejects (checkDecl [] (drv n1 n1 (readAt (v "k")))) "not provably below the capacity"
-- bound `n + 1` but capacity `n`: `i ≤ n` does not give `i < n`.
#guard rejects (checkDecl [] (drv n1 nI (readAt (v "i")))) "not provably below the capacity"
-- the `ge` branch learns nothing: `i` is not below the bound there.
#guard rejects (checkDecl [] (drv nI nI (.ret (.lit 0)) (readAt (v "i")))) "not provably below the capacity"
-- without the comparison, the `nameI` name is not below anything.
#guard rejects (checkDecl [] (dcl "noCmp" (.prod (.ptr .pub .int) (.prod (Bf n1) (.intS n1))) .int
    (.split (v "a") "c" "r" (.split (v "r") "bf" "k"
      (lets [("s", .load false (v "c")), ("i", .nameI (v "s"))] (readAt (v "i"))))) ["n"]))
  "not provably below the capacity"

/-! ### Refused: shapes and operand types -/

-- one comparison per hidden size per block: inside `lt` the size is defined, so a second `iflt` on the same bound is refused.
#guard rejects (checkDecl [] (drv nI nI (.iflt (v "m") (v "k") "i2" (readAt (v "i2")) (.ret (.lit 0)))))
  "iflt: the bound must be v or v + 1"
-- bound `n + 2` is neither `v` nor `v + 1`.
#guard rejects (checkDecl [] (drv (.add (.var 0) (.lit 2)) (.add (.var 0) (.lit 2)) (readAt (v "i"))))
  "iflt: the bound must be v or v + 1"

-- a literal bound, and `2·n`, are not `v` or `v + 1` for an undetermined `v`.
#guard rejects (checkDecl [] (drv (.lit 5) (.lit 5) (readAt (v "i")))) "iflt: the bound must be v or v + 1"
#guard rejects (checkDecl [] (drv (.smul 2 nI) (.smul 2 nI) (readAt (v "i")))) "iflt: the bound must be v or v + 1"
-- `iflt` and `nameI` on a non-integer.
#guard rejects (checkDecl [] (dcl "ltPtr" (.prod (.ptr .pub .int) (.intS nI)) .int
    (.split (v "a") "c" "k" (.iflt (v "c") (v "k") "i" (.ret (.lit 0)) (.ret (.lit 0)))) ["n"]))
  "iflt needs an integer"
#guard rejects (checkDecl [] (dcl "nmPtr" (.ptr .pub .int) .int (lets [("m", .nameI (v "a"))] (.ret (.lit 0)))))
  "nameI needs an integer"

/-! ### `nameI` keeps the known-index path: `nameI` of `Int[n]` is defined as `n` -/

#guard accepts (checkDecl [] (dcl "known" (.prod (Bf n1) (.intS nI)) .int
    (.split (v "a") "bf" "k" (lets [("i", .nameI (v "k"))] (readAt (v "i")))) ["n"]))

/-! ### Concrete syntax: print → parse, and the checker on the parsed text -/

def src : String := "
def f{n}(a : Int * Int[n + 1]) : Int =
  let (s, k) = a
  let m = nameI s
  iflt m < k as i then ret i else ret 0
"

#guard match Syntax.parseProg src with
  | .ok p => (checkProg p).isOk && ((Syntax.showProg p).splitOn "iflt m < k as i").length > 1 &&
      (match Syntax.parseProg (Syntax.showProg p) with
       | .ok p' => Syntax.showProg p' == Syntax.showProg p
       | .error _ => false)
  | .error _ => false

end MoveATest
