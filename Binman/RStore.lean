import Binman.RHl

/-! # Group 2: stores and allocation -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {s : St}

namespace RInv

theorem st (E : EpInv C s) (I : RInv C s) {t : Nat} {h : Bool} {i f j a e o : Nat}
    (hc : s.ctxOK C t h) (hi : ¬ s.deep t i) (hj : ¬ s.deep t j) (hs : s.slot t i = .ptr a e o) :
    RInv C { s with fld := upd s.fld a (upd (s.fld a) f (s.slot t j)) } := by
  have hr := hc.1
  obtain ⟨hal, haf, haR, hse, hes⟩ := slot_cur E I hr hi hs
  have hwroot : Root C s (s.slot t j) := .inl ⟨t, j, hr.1, rfl⟩
  have hwR : ∀ a' e' o', s.slot t j = .ptr a' e' o' → Rch C s (s.fwdA a') := fun _ _ _ he =>
    Rch.ofRoot hwroot he
  have hfd : ∀ x f', upd s.fld a (upd (s.fld a) f (s.slot t j)) x f' = s.fld x f' ∨
      (x = a ∧ upd s.fld a (upd (s.fld a) f (s.slot t j)) x f' = s.slot t j) := by
    intro x f'
    by_cases hh : x = a ∧ f' = f
    · right; refine ⟨hh.1, ?_⟩; rw [upd2_eq, ite_eq_left hh]
    · left; rw [upd2_eq, ite_eq_right hh]
  have hfdx : ∀ z, z ≠ a → upd s.fld a (upd (s.fld a) f (s.slot t j)) z = s.fld z := by
    intro z hz; funext f'; simp [upd, hz]
  have hR : ∀ y, Rch C { s with fld := upd s.fld a (upd (s.fld a) f (s.slot t j)) } y →
      Rch C s y := by
    intro y hy
    refine (rch_mono (s := s) (fun _ => False) ?_ ?_ ?_ y hy).elim id False.elim
    · intro r a' e' o' hr' he; exact .inl (Rch.ofRoot hr' he)
    · intro x hx; exact .inl (Rch.ofEntry hx)
    · intro x f' a' e' o' hx hf
      rcases hx with hx | hx
      · rcases hfd x f' with h' | ⟨_, h'⟩ <;> (dsimp only at hf; rw [h'] at hf)
        · exact .inl (RchG.fld x f' a' e' o' hx hf)
        · exact .inl (hwR a' e' o' hf)
      · exact hx.elim
  have hL : ∀ r, LRef C { s with fld := upd s.fld a (upd (s.fld a) f (s.slot t j)) } r →
      LRef C s r := by
    intro r hr'
    rcases hr' with h' | ⟨x, f', hx, hf⟩
    · exact .inl h'
    · rcases hfd x f' with h'' | ⟨_, h''⟩ <;> (dsimp only at hf; rw [h''] at hf)
      · exact .inr ⟨x, f', hR x hx, hf⟩
      · subst hf; exact .inl hwroot
  have hAll : ∀ Q : Ref → Prop, AllRefs s Q → Q (s.slot t j) →
      AllRefs { s with fld := upd s.fld a (upd (s.fld a) f (s.slot t j)) } Q := by
    intro Q hA hw
    refine ⟨fun x f' => ?_, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
    dsimp only
    rcases hfd x f' with h' | ⟨_, h'⟩ <;> rw [h']
    · exact hA.1 x f'
    · exact hw
  have hwge := I.fslot t j hj
  exact
  { I with
    le := hAll _ I.le (I.le.2.1 t j)
    ok := hAll _ I.ok (I.ok.2.1 t j)
    win := fun r hr' => I.win r (hL r hr')
    black := fun hm z hz hmz f' => by
      dsimp only
      rcases hfd z f' with h' | ⟨_, h'⟩ <;> rw [h']
      · exact I.black hm z (hR z hz) hmz f'
      · by_cases hst : s.seen t = s.ep
        · rw [hst] at hwge; exact hwge
        · rcases unflipped E hr hst with hcp | hcp
          · exact absurd hmz (I.nomark hcp z)
          · have := E.parity.2 hm; simp [hcp] at this
    cop := fun x' b hcb => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x' b hcb
      have hb : s.fwdA b = b := by unfold St.fwdA fwdR; rw [I.rsun b c5]
      have hab : b ≠ a := fun h' => c14 (h' ▸ haR)
      refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, fun hu => ?_, c10, c11,
        hAll _ c12 (fun e' o' he => absurd (hb ▸ hwR b e' o' he) c14),
        fun r hr' => c13 r (hL r hr'), fun hb' => c14 (hR b hb')⟩
      have hxa : x' ≠ a := by
        intro hxa; subst hxa
        have hsd := E.hs (by simp [c1])
        have hst : s.seen t = s.ep := hsd.1 t hr.1 hr.2.1
        have h2 := I.ok.2.1 t i
        rw [hs] at h2
        have hnm : ¬ isMark s.ep := fun hm => by have := E.parity.2 hm; simp [c1] at this
        have := (h2.1 (by omega)).2.2.2 hnm c2
        have hu : s.rs x' = .untouched := hu
        rw [this] at hu; cases hu
      show upd s.fld a (upd (s.fld a) f (s.slot t j)) b =
        upd s.fld a (upd (s.fld a) f (s.slot t j)) x'
      rw [hfdx b hab, hfdx x' hxa]; exact c9 hu
    post := fun hpm z hz => I.post hpm z (hR z hz)
    live := fun z hz => I.live z (hR z hz)
    oidref := fun r hr' a' e' o' he => I.oidref r (hL r hr') a' e' o' he
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

end RInv

end Binman
