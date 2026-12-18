import Binman.Lemmas
import Binman.Dev

/-! # Facts about single steps of the cycle model used by the device-buffer invariant -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

section ld
variable (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref)
theorem ldSt_mark : (ldSt s t h a f j sr).mark = s.mark := by
  simp only [ldSt]; split <;> rfl
theorem ldSt_young : (ldSt s t h a f j sr).young = s.young := by
  simp only [ldSt]; split <;> rfl
theorem ldSt_live : (ldSt s t h a f j sr).live = s.live := by
  simp only [ldSt]; split <;> rfl
theorem ldSt_ep : (ldSt s t h a f j sr).ep = s.ep := by
  simp only [ldSt]; split <;> rfl
theorem ldSt_cp : (ldSt s t h a f j sr).cp = s.cp := by
  simp only [ldSt]; split <;> rfl
theorem ldSt_ev : (ldSt s t h a f j sr).ev = s.ev := by
  simp only [ldSt]; split <;> rfl
theorem ldSt_cl : (ldSt s t h a f j sr).cl = s.cl := by
  simp only [ldSt]; split <;> rfl
theorem ldSt_fld : (ldSt s t h a f j sr).fld = s.fld := by
  simp only [ldSt]; split <;> rfl
theorem ldSt_oid : (ldSt s t h a f j sr).oid = s.oid := by
  simp only [ldSt]; split <;> rfl
theorem ldSt_nid : (ldSt s t h a f j sr).nid = s.nid := by
  simp only [ldSt]; split <;> rfl
end ld

section scc
variable (s : St) (x f : Nat) (v : Ref)
theorem scC_mark : (scC s x f v).mark = s.mark := by
  unfold scC; split <;> rfl
theorem scC_young : (scC s x f v).young = s.young := by
  unfold scC; split <;> rfl
theorem scC_live : (scC s x f v).live = s.live := by
  unfold scC; split <;> rfl
theorem scC_ep : (scC s x f v).ep = s.ep := by
  unfold scC; split <;> rfl
theorem scC_cp : (scC s x f v).cp = s.cp := by
  unfold scC; split <;> rfl
theorem scC_nid : (scC s x f v).nid = s.nid := by
  unfold scC; split <;> rfl
theorem scC_oid : (scC s x f v).oid = s.oid := by
  unfold scC; split <;> rfl
end scc

/-- Mark bits only grow, except at H1. -/
theorem Step.mark_mono {s s' : St} {l : Lbl} (hst : Step C D s l s') (hcp : s'.cp ≠ .h1wait)
    {a : Nat} (hm : s.mark a) : s'.mark a := by
  cases hst
  all_goals first
    | ((rw [scC_mark]; exact hm) <;> done)
    | ((rw [scC_young]; exact hy) <;> done)
    | ((rw [scC_young] at hy; exact absurd hy hn) <;> done)
    | ((rw [scC_cp] at hin; exact absurd hin hn) <;> done)
    | ((exact .inl (scC_ep ..)) <;> done)
    | ((exact hm) <;> done)
    | ((exact absurd rfl hcp) <;> done)
    | (((simp only [ckSt_mark]; exact hm)) <;> done)
    | (((rw [ldSt_mark]; exact hm)) <;> done)
    | (((simp only [alSt]; split <;> simp_all [upd])) <;> done)
    | (((simp only [spSt, alSt]; split <;> simp_all [upd])) <;> done)
    | (((simp only [trSt]; split <;> simp_all [upd])) <;> done)
    | (((simp [upd, hm])) <;> done)
    | (((split <;> simp_all)) <;> done)

/-- Young bits only grow, except at H1. -/
theorem Step.young_mono {s s' : St} {l : Lbl} (hst : Step C D s l s') (hcp : s'.cp ≠ .h1wait)
    {r : Nat} (hy : s.young r) : s'.young r := by
  cases hst
  all_goals first
    | ((rw [scC_mark]; exact hm) <;> done)
    | ((rw [scC_young]; exact hy) <;> done)
    | ((rw [scC_young] at hy; exact absurd hy hn) <;> done)
    | ((rw [scC_cp] at hin; exact absurd hin hn) <;> done)
    | ((exact .inl (scC_ep ..)) <;> done)
    | ((exact hy) <;> done)
    | ((exact absurd rfl hcp) <;> done)
    | (((simp only [ckSt_young]; exact hy)) <;> done)
    | (((simp only [ackSt_young]; exact hy)) <;> done)
    | (((rw [ldSt_young]; exact hy)) <;> done)
    | (((simp [alSt, upd, hy])) <;> done)
    | (((simp [spSt, alSt, upd, hy])) <;> done)
    | (((simp only [trSt]; split <;> exact hy)) <;> done)
    | (((split <;> simp_all)) <;> done)
    | (((split <;> simp only [ckSt_young, ackSt_young] <;> exact hy)) <;> done)

/-- A region becomes young only by an allocation into it. -/
theorem Step.young_new {s s' : St} {l : Lbl} (hst : Step C D s l s') {r : Nat}
    (hy : s'.young r) (hn : ¬ s.young r) : ∃ b, C.reg b = r ∧ s'.live b ∧ ¬ s.live b := by
  cases hst
  case al t j b _ _ hav _ =>
    refine ⟨b, ?_, ?_, hav.1⟩
    · refine Classical.byContradiction fun hne => ?_
      apply hn
      have hr : r ≠ C.reg b := fun h => hne h.symm
      simpa [alSt, upd, hr] using hy
    · simp [alSt, upd]
  case sp t u c j A arg _ _ _ _ _ _ hav _ =>
    refine ⟨C.tid u, ?_, ?_, hav.1⟩
    · refine Classical.byContradiction fun hne => ?_
      apply hn
      have hr : r ≠ C.reg (C.tid u) := fun h => hne h.symm
      simpa [spSt, alSt, upd, hr] using hy
    · simp [spSt, alSt, upd]
  all_goals first
    | ((rw [scC_mark]; exact hm) <;> done)
    | ((rw [scC_young]; exact hy) <;> done)
    | ((rw [scC_young] at hy; exact absurd hy hn) <;> done)
    | ((rw [scC_cp] at hin; exact absurd hin hn) <;> done)
    | ((exact .inl (scC_ep ..)) <;> done)
    | ((exact absurd hy hn) <;> done)
    | ((exact False.elim hy) <;> done)
    | (((simp only [ckSt_young] at hy; exact absurd hy hn)) <;> done)
    | (((simp only [ackSt_young] at hy; exact absurd hy hn)) <;> done)
    | (((rw [ldSt_young] at hy; exact absurd hy hn)) <;> done)
    | (((simp only [trSt] at hy; split at hy <;> exact absurd hy hn)) <;> done)
    | (((split at hy <;> simp_all)) <;> done)
    | (((split at hy <;> exact absurd hy hn)) <;> done)
    | (((split at hy <;> simp only [ckSt_young, ackSt_young] at hy <;> exact absurd hy hn)) <;> done)

/-- Entering the phases after choose happens only at choose, which keeps exactly the regions
that are young or hold a mark bit. -/
theorem Step.enterS {s s' : St} {l : Lbl} (hst : Step C D s l s') (hin : inS s'.cp)
    (hn : ¬ inS s.cp) : ∀ a, s'.live a → s'.young (C.reg a) ∨
      ∃ a', C.reg a' = C.reg a ∧ s'.mark a' := by
  cases hst
  case ch E hcp _ =>
    intro a ha
    simp only [chSt] at ha ⊢
    by_cases hy : s.young (C.reg a)
    · exact .inl hy
    · right
      refine Classical.byContradiction fun hne => ?_
      exact ha.2 ⟨hy, fun a' ha' hm => hne ⟨a', ha', hm⟩⟩
  case h3 hcp _ => exact absurd (Or.inl hcp) hn
  case h3c hcp _ => exact absurd (Or.inr (Or.inl hcp)) hn
  case rd hcp _ _ => exact absurd (Or.inr (Or.inr (Or.inl hcp))) hn
  all_goals first
    | ((rw [scC_mark]; exact hm) <;> done)
    | ((rw [scC_young]; exact hy) <;> done)
    | ((rw [scC_young] at hy; exact absurd hy hn) <;> done)
    | ((rw [scC_cp] at hin; exact absurd hin hn) <;> done)
    | ((exact .inl (scC_ep ..)) <;> done)
    | ((exact absurd hin hn) <;> done)
    | (((simp only [ckSt_cp] at hin; exact absurd hin hn)) <;> done)
    | (((rw [ldSt_cp] at hin; exact absurd hin hn)) <;> done)
    | (((simp only [trSt] at hin; split at hin <;> exact absurd hin hn)) <;> done)
    | (((simp only [alSt] at hin; exact absurd hin hn)) <;> done)
    | (((simp only [inS] at hin; simp at hin)) <;> done)
    | (((simp_all [inS])) <;> done)
    | (((split at hin <;> simp_all)) <;> done)
    | (((simp only [ackSt_cp] at hin; exact absurd hin hn)) <;> done)
    | (((split at hin <;> exact absurd hin hn)) <;> done)
    | (((split at hin <;> simp only [ckSt_cp, ackSt_cp] at hin <;> exact absurd hin hn)) <;> done)

/-- The epoch moves only by one, at H1 (young bits cleared) or at H3 (from choose). -/
theorem Step.ep_step {s s' : St} {l : Lbl} (hst : Step C D s l s') :
    s'.ep = s.ep ∨ (s'.ep = s.ep + 1 ∧ ((∀ r, ¬ s'.young r) ∨ s.cp = .chosen)) := by
  cases hst
  case h1 => exact .inr ⟨rfl, .inl fun _ h => h⟩
  case h3 hcp _ => exact .inr ⟨rfl, .inr hcp⟩
  all_goals first
    | ((rw [scC_mark]; exact hm) <;> done)
    | ((rw [scC_young]; exact hy) <;> done)
    | ((rw [scC_young] at hy; exact absurd hy hn) <;> done)
    | ((rw [scC_cp] at hin; exact absurd hin hn) <;> done)
    | ((exact .inl (scC_ep ..)) <;> done)
    | ((exact .inl rfl) <;> done)
    | ((exact .inl (ldSt_ep ..)) <;> done)
    | ((exact .inl (ckSt_ep ..)) <;> done)
    | ((exact .inl (ackSt_ep ..)) <;> done)
    | (((simp only [trSt]; split <;> exact .inl rfl)) <;> done)
    | (((left; split <;> simp)) <;> done)
    | (((left; split <;> rfl)) <;> done)
    | (((left; split <;> simp only [ckSt_ep, ackSt_ep])) <;> done)

/-- The next fresh identity only grows. -/
theorem Step.nid_mono {s s' : St} {l : Lbl} (hst : Step C D s l s') : s.nid ≤ s'.nid := by
  cases hst
  all_goals first
    | ((rw [scC_mark]; exact hm) <;> done)
    | ((rw [scC_young]; exact hy) <;> done)
    | ((rw [scC_young] at hy; exact absurd hy hn) <;> done)
    | ((rw [scC_cp] at hin; exact absurd hin hn) <;> done)
    | ((exact .inl (scC_ep ..)) <;> done)
    | ((exact Nat.le_refl _) <;> done)
    | ((rw [ldSt_nid]; exact Nat.le_refl _) <;> done)
    | ((simp only [ckSt_nid, ackSt_nid]; exact Nat.le_refl _) <;> done)
    | ((simp [alSt]) <;> done)
    | ((simp [spSt, alSt]) <;> done)
    | ((simp only [trSt]; split <;> exact Nat.le_refl _) <;> done)
    | ((rw [scC_nid]; exact Nat.le_refl _) <;> done)
    | ((split <;> exact Nat.le_refl _) <;> done)
    | ((split <;> simp only [ckSt_nid, ackSt_nid] <;> exact Nat.le_refl _) <;> done)

/-- The identity at an address changes only when an object is put at a free address. -/
theorem Step.oid_change {s s' : St} {l : Lbl} (hst : Step C D s l s') {a : Nat}
    (ho : s'.oid a ≠ s.oid a) : s'.live a ∧ ¬ s.live a := by
  cases hst
  case al t j b _ _ hav _ =>
    by_cases hab : a = b
    · subst hab; exact ⟨by simp [alSt, upd], hav.1⟩
    · exact absurd (by simp [alSt, upd, hab]) ho
  case sp t u c j A arg _ _ _ _ _ _ hav _ =>
    by_cases hab : a = C.tid u
    · subst hab; exact ⟨by simp [spSt, alSt, upd], hav.1⟩
    · exact absurd (by simp [spSt, alSt, upd, hab]) ho
  case cpy x b _ _ _ _ _ hav _ =>
    by_cases hab : a = b
    · subst hab; exact ⟨by simp [upd], hav.1⟩
    · exact absurd (by simp [upd, hab]) ho
  all_goals first
    | ((rw [scC_mark]; exact hm) <;> done)
    | ((rw [scC_young]; exact hy) <;> done)
    | ((rw [scC_young] at hy; exact absurd hy hn) <;> done)
    | ((rw [scC_cp] at hin; exact absurd hin hn) <;> done)
    | ((exact .inl (scC_ep ..)) <;> done)
    | ((exact absurd rfl ho) <;> done)
    | ((rw [ldSt_oid] at ho; exact absurd rfl ho) <;> done)
    | ((simp only [ckSt_oid, ackSt_oid] at ho; exact absurd rfl ho) <;> done)
    | ((simp only [trSt] at ho; split at ho <;> exact absurd rfl ho) <;> done)
    | ((rw [scC_oid] at ho; exact absurd rfl ho) <;> done)
    | ((split at ho <;> exact absurd rfl ho) <;> done)
    | ((split at ho <;> simp only [ckSt_oid, ackSt_oid] at ho <;> exact absurd rfl ho) <;> done)

end Binman
