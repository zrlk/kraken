/-
**`Expands` at a kept cell** (untrusted; ISA-neutral): a kept cell of
the expanded list is a cell of the original, with the lists after them
related at the flow state after it (`expands_at`), and at flow state
`false` the expanded list starts as the original does
(`expands_false_head`).
-/
import Scc.Cert.GranuleExpands

namespace Spike.Lib.Granule

open Scc.Cert.Granule (Expands Cells)

variable {β : Type}

/-- **A kept cell of the expanded list is a cell of the original**, and the
lists after them are related at the flow state after it. -/
theorem expands_at {C : Cells β} {pt : Bool} {pi pf : List β} (h : Expands C pt pi pf) :
    ∀ {j : Nat} {c : β}, pf[j]? = some c → C.own c = false →
      ∃ j' pt', pi[j']? = some c ∧ Expands C (C.next pt' c) (pi.drop (j' + 1)) (pf.drop (j + 1)) := by
  induction h with
  | nil => intro j c hj; simp at hj
  | keep pt c0 _ hrest ih =>
    intro j c hj hc
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨0, pt, by simp, by simpa using hrest⟩
    | succ k =>
      obtain ⟨j', pt', h1, h2⟩ := ih (by simpa using hj) hc
      exact ⟨j' + 1, pt', by simpa using h1, by simpa using h2⟩
  | ins pt o ho _ _ ih =>
    intro j c hj hc
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      rw [ho] at hc
      cases hc
    | succ k =>
      obtain ⟨j', pt', h1, h2⟩ := ih (by simpa using hj) hc
      exact ⟨j', pt', h1, by simpa using h2⟩

/-- **At flow state `false` nothing is inserted first.** -/
theorem expands_false_head {C : Cells β} {pi pf : List β} (h : Expands C false pi pf) : pf[0]? = pi[0]? := by
  cases h with
  | nil => rfl
  | keep _ _ _ _ => rfl
  | ins _ _ _ hpt _ => cases hpt

end Spike.Lib.Granule
