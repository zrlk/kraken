import WeakCore.CoreTyping

/-! # S4Core: a restricted function with no index parameters is not a `loop` function

From the typing obligation (`ProgT`, carried by `ObligationsFX.typed`) and `RestrictedProg`; no `checkProg`. -/

namespace S4Core
open CoreLang CoreTerm CoreTyping

/-- A merge is `bounded q j` only if one side is. -/
theorem merge_bounded {a b : Tail} {q : Pos} {j : Nat} (h : a.merge b = .bounded q j) :
    a = .bounded q j ∨ b = .bounded q j := by
  cases a <;> cases b <;> simp_all [Tail.merge] <;> (split at h <;> simp_all)

/-- Every `bounded q j` verdict of `selfBoundW` passed the tail arm's type test at `q`. -/
theorem selfBoundW_bounded (d : Decl) (vs : List (String × Pos)) (dec nam : List (String × String))
    (tup : List (String × List (Option Pos) × List String)) (guard : List String) (e : Expr) {q : Pos} {j : Nat}
    (h : selfBoundW d vs dec nam tup guard e = .bounded q j) :
    tyAt d.argTy q = some (.intS (.var (d.idx.length - 1 - j))) := by
  fun_induction selfBoundW d vs dec nam tup guard e
  all_goals first
    | (cases h; done)
    | exact ‹selfBoundW _ _ _ _ _ _ _ = _ → _› h
    | (rcases merge_bounded h with h | h
       · exact ‹selfBoundW _ _ _ _ _ _ _ = _ → _› h
       · exact ‹selfBoundW _ _ _ _ _ _ _ = _ → _› h)
    | (simp (config := { zetaDelta := true }) only at h
       split at h
       · split at h
         · cases h; simp_all
         · cases h
       · cases h)

/-- `tyAt` reads a well-formed component of a well-formed type. -/
theorem tyAt_wf {nt ni : Nat} (t : Ty) (q : Pos) {u : Ty} (hw : t.wf nt ni = true) (h : tyAt t q = some u) :
    u.wf nt ni = true := by
  induction t, q using tyAt.induct generalizing u with
  | case1 t => simp only [tyAt, Option.some.injEq] at h; exact h ▸ hw
  | case2 a b q ih => simp only [Ty.wf, Bool.and_eq_true] at hw; simp only [tyAt] at h; exact ih hw.1 h
  | case3 a b q ih => simp only [Ty.wf, Bool.and_eq_true] at hw; simp only [tyAt] at h; exact ih hw.2 h
  | case4 t ψ q hq ih =>
    simp only [Ty.wf, Bool.and_eq_true] at hw
    have h' : tyAt t q = some u := by
      cases q with
      | nil => exact absurd rfl hq
      | cons n q => rcases n with _ | _ | n <;> simpa only [tyAt] using h
    exact ih hw.2 h'
  | case5 => simp_all [tyAt]

/-- The facts of the restricted rules the loop lemmas read: unique declaration names, and every `loop B` declaration
binds distinct names (`noShadow`) and has a `bounded` self tail. Both the base layer's `RestrictedProg` and the handler theorems'
`RestrictedCoreProg` give it (`RestrictedProg.shape`, `S4Run.restrictedCoreProg_shape`). -/
def LoopShapeOK (p : Prog) : Prop :=
  (p.map (·.name)).Nodup ∧ ∀ d ∈ p, ∀ fu st ro B, d.kind = .restricted fu st ro (some B) →
    noShadow d = true ∧ ∃ q j, selfBound d d.body = .bounded q j

/-- The base layer's restricted-function premise gives the shape facts. -/
theorem RestrictedProg.shape {p : Prog} (hR : RestrictedProg p) : LoopShapeOK p := by
  refine ⟨hR.1, fun d hd fu st ro B hk => ?_⟩
  have hok := (hR.2 d hd).1
  simp only [restrictedDeclOK, restrictedCoreDeclOK, hk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨h0, hsb⟩, -⟩, -⟩, -⟩, -⟩ := hok
  refine ⟨h0, ?_⟩
  cases hb : selfBound d d.body with
  | bounded q j => exact ⟨q, j, rfl⟩
  | _ => simp [hb] at hsb

/-- **A restricted function with no index parameters is not a `loop` function** (at a typed program obeying the
restricted-function rules; no `checkProg`). `restrictedDeclOK` makes a `loop` function's self tails `bounded`, whose type
test puts `Int[var (d.idx.length - 1 - j)]` in the argument type; with no index parameters that index is out of scope. -/
theorem not_loop_of_idx_nil {p : Prog} (hT : ProgT p) (hR : LoopShapeOK p) {d : Decl} (hd : d ∈ p)
    (hidx : d.idx = []) : ∀ fu s ro B, d.kind ≠ .restricted fu s ro (some B) := by
  intro fu s ro B hk
  obtain ⟨-, q, j, hb⟩ := hR.2 d hd fu s ro B hk
  have hty := selfBoundW_bounded d _ _ _ _ _ _ hb
  have hw := tyAt_wf d.argTy q (hT d hd).1 hty
  simp [Ty.wf, Idx.inScope, hidx] at hw

end S4Core

#print axioms S4Core.not_loop_of_idx_nil
