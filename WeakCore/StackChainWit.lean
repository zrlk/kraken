import WeakCore.StackChain

/-!
# StackChainWit — `stack_chain` is not vacuous

A two-function program the checker accepts (kernel decision): `g` (stack 2) adds one to its argument, and `h`
(stack 6) calls `g` and adds.  It has a `Chain` of 4 cells (`h`'s frame: 1 cell + 1 live word at the call; then
`g`'s frame: 1 cell + 1 live word), so `stack_chain` gives `4 ≤ declCells p "h" = 6`.  The `g`/`h` shape follows
SyntaxTest's worked example (there `h` loads from a pointer first).
-/

namespace StackChainWit

open CoreLang CoreTerm CoreTyping StackChain

def gD : Decl :=
  { name := "g", idx := [], arg := "k", argTy := .int, retTy := .int,
    body := .let_ "m" (.add (.var "k") (.lit 1)) (.ret (.var "m")), kind := .restricted 8 2 false none }

def hD : Decl :=
  { name := "h", idx := [], arg := "a", argTy := .int, retTy := .int,
    body := .let_ "y" (.call "g" [] (.var "a") []) (.let_ "z" (.add (.var "a") (.var "y")) (.ret (.var "z"))),
    kind := .restricted 14 6 false none }

def pW : Prog := [gD, hD]

theorem pW_ok : checkProg pW = .ok () := ok_of_accepts (by decide +kernel)

theorem rfind_g : RFind pW gD 2 := ⟨rfl, 8, false, none, rfl⟩
theorem rfind_h : RFind pW hD 6 := ⟨rfl, 14, false, none, rfl⟩

theorem live_g : liveWords (wsOf gD (tblOf pW gD)) [gD.arg] gD.body = 1 := by decide +kernel
theorem live_h : liveWords (wsOf hD (tblOf pW hD)) [hD.arg] hD.body = 1 := by decide +kernel

/-- `h` calling `g`: a chain of 4 cells. -/
theorem chain_h : Chain pW "h" 4 := by
  have hg : Chain pW "g" 2 := by
    have := Chain.here (p := pW) rfind_g (Sub.refl [gD.arg] gD.body)
    rwa [live_g] at this
  have := Chain.call (p := pW) (d := hD) (vs := [hD.arg]) rfind_h (Sub.refl _ _) hg
  rwa [show liveWords (wsOf hD (tblOf pW hD)) [hD.arg]
      (.let_ "y" (.call "g" [] (.var "a") []) (.let_ "z" (.add (.var "a") (.var "y")) (.ret (.var "z")))) = 1
      from live_h] at this

/-- The main theorem on the witness: the chain fits `h`'s declared budget. -/
theorem chain_h_fits : 4 ≤ declCells pW "h" := stack_chain pW_ok chain_h
theorem declCells_h : declCells pW "h" = 6 := rfl

end StackChainWit

#print axioms StackChainWit.chain_h_fits
