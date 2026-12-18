import Binman.DevStep
import Binman.Theorems

/-! # Facts about single steps of the cycle model used by the second device model -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-- The epoch moves only by one: at H1 (from `done`) or at H3 (from `chosen`). -/
theorem Step.ep_cases {s s' : St} {l : Lbl} (hst : Step C D s l s') :
    s'.ep = s.ep ∨ (s'.ep = s.ep + 1 ∧
      ((s.cp = .done ∧ s'.cp = .h1wait) ∨ (s.cp = .chosen ∧ s'.cp = .h3wait))) := by
  cases hst
  case h1 hcp _ _ => exact .inr ⟨rfl, .inl ⟨hcp, rfl⟩⟩
  case h3 hcp _ => exact .inr ⟨rfl, .inr ⟨hcp, rfl⟩⟩
  all_goals first
    | ((exact .inl rfl) <;> done)
    | ((exact .inl (ldSt_ep ..)) <;> done)
    | ((exact .inl (ckSt_ep ..)) <;> done)
    | ((exact .inl (ackSt_ep ..)) <;> done)
    | ((simp only [trSt]; split <;> exact .inl rfl) <;> done)
    | ((exact .inl (scC_ep ..)) <;> done)
    | ((left; split <;> rfl) <;> done)
    | ((left; split <;> simp only [ckSt_ep, ackSt_ep]) <;> done)

/-- Marking ends only by entering `ended` (from `trace`). -/
theorem Step.enterPost {s s' : St} {l : Lbl} (hst : Step C D s l s') (h' : postMark s')
    (hn : ¬ postMark s) : s'.cp = .ended := by
  have hcpS : ∀ (_c : CP), s'.cp = s.cp → False := fun _ he => hn (by unfold postMark at h' ⊢; rw [← he]; exact h')
  cases hst
  case rE5 => rfl
  case rE0 => rfl
  case ch hcp _ _ => exact absurd (Or.inl hcp) hn
  case h3 hcp _ => exact absurd (Or.inr (Or.inl hcp)) hn
  case h3c hcp _ => exact absurd (Or.inr (Or.inr (Or.inl hcp))) hn
  case rd hcp _ _ => exact absurd (Or.inr (Or.inr (Or.inr (Or.inl hcp)))) hn
  case h1 => simp [postMark] at h'
  case h1c => simp [postMark] at h'
  case res t c Dp _ _ _ _ _ _ _ =>
    refine (hcpS .done ?_).elim
    by_cases hlt : s.seen t < s.ep <;> simp [hlt]
  all_goals first
    | ((exact (hcpS .done rfl).elim) <;> done)
    | ((exact (hcpS .done (ldSt_cp ..)).elim) <;> done)
    | ((exact (hcpS .done (ckSt_cp ..)).elim) <;> done)
    | ((exact (hcpS .done (ackSt_cp ..)).elim) <;> done)
    | ((exact (hcpS .done (by simp [alSt])).elim) <;> done)
    | ((exact (hcpS .done (by simp [spSt, alSt])).elim) <;> done)
    | ((exact (hcpS .done (by simp only [trSt]; split <;> rfl)).elim) <;> done)
    | ((exact (hcpS .done (scC_cp ..)).elim) <;> done)
    | ((exact (hcpS .done (by split <;> rfl)).elim) <;> done)
    | ((exact (hcpS .done (by split <;> simp only [ckSt_cp, ackSt_cp])).elim) <;> done)

end Binman
