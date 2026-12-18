import Binman.RHeal

/-! # Group 2: the heal compare-and-swap and delivery -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

namespace RInv

theorem hl (E : EpInv C s) (I : RInv C s) {t : Nat} {h : Bool} {a f j : Nat} {sr v w : Ref}
    (hp : s.pc t h = .heal a f j sr v w) : RInv C (hlSt s t h a f j v w) := by
  obtain ⟨hr, hal, haf, haR⟩ := src_cur E I (.inr ⟨v, w, hp⟩)
  have hwroot : Root C s w := .inr (.inr (.inr ⟨t, h, a, f, j, sr, v, w, hr.1, hp, .inr rfl⟩))
  have hwR : ∀ a' e' o', w = .ptr a' e' o' → Rch C s (s.fwdA a') := fun _ _ _ he =>
    Rch.ofRoot hwroot he
  have hfd : ∀ x f', (hlSt s t h a f j v w).fld x f' = s.fld x f' ∨
      (x = a ∧ (hlSt s t h a f j v w).fld x f' = w) := by
    intro x f'
    unfold hlSt; dsimp only; split
    · by_cases hh : x = a ∧ f' = f
      · right; refine ⟨hh.1, ?_⟩; rw [upd2_eq, ite_eq_left hh]
      · left; rw [upd2_eq, ite_eq_right hh]
    · exact .inl rfl
  have hfdx : ∀ z, z ≠ a → (hlSt s t h a f j v w).fld z = s.fld z := by
    intro z hz
    unfold hlSt; dsimp only; split
    · funext f'; simp [upd, hz]
    · rfl
  have hsl : ∀ u k, (hlSt s t h a f j v w).slot u k = s.slot u k ∨
      (u = t ∧ k = j ∧ (hlSt s t h a f j v w).slot u k = w) := by
    intro u k
    show upd s.slot t (upd (s.slot t) j w) u k = _ ∨
      (u = t ∧ k = j ∧ upd s.slot t (upd (s.slot t) j w) u k = w)
    by_cases hh : u = t ∧ k = j
    · right; refine ⟨hh.1, hh.2, ?_⟩; rw [upd2_eq, ite_eq_left hh]
    · left; rw [upd2_eq, ite_eq_right hh]
  have hpc : (hlSt s t h a f j v w).pc = upd s.pc t (upd (s.pc t) h .idle) := rfl
  have hroot' : ∀ r, Root C (hlSt s t h a f j v w) r → Root C s r := by
    intro r hr'
    rcases hr' with ⟨u, k, hu, h'⟩ | ⟨c, k, hc, h'⟩ | ⟨u, k, a', f', j', sr', v', hu, hp', hrr⟩ |
        ⟨u, k, a', f', j', sr', v', w', hu, hp', hrr⟩
    · rcases hsl u k with h'' | ⟨_, _, h''⟩ <;> rw [h''] at h'
      · exact .inl ⟨u, k, hu, h'⟩
      · subst h'; exact hwroot
    · exact .inr (.inl ⟨c, k, hc, h'⟩)
    · rw [hpc, upd2_eq] at hp'; split at hp'
      · cases hp'
      · exact .inr (.inr (.inl ⟨u, k, a', f', j', sr', v', hu, hp', hrr⟩))
    · rw [hpc, upd2_eq] at hp'; split at hp'
      · cases hp'
      · exact .inr (.inr (.inr ⟨u, k, a', f', j', sr', v', w', hu, hp', hrr⟩))
  have hR : ∀ y, Rch C (hlSt s t h a f j v w) y → Rch C s y := by
    intro y hy
    refine (rch_mono (s := s) (fun _ => False) ?_ ?_ ?_ y hy).elim id False.elim
    · intro r a' e' o' hr' he; exact .inl (Rch.ofRoot (hroot' r hr') he)
    · intro x hx; exact .inl (Rch.ofEntry hx)
    · intro x f' a' e' o' hx hf
      rcases hx with hx | hx
      · rcases hfd x f' with h' | ⟨_, h'⟩ <;> rw [h'] at hf
        · exact .inl (RchG.fld x f' a' e' o' hx hf)
        · exact .inl (hwR a' e' o' hf)
      · exact hx.elim
  have hL : ∀ r, LRef C (hlSt s t h a f j v w) r → LRef C s r := by
    intro r hr'
    rcases hr' with h' | ⟨x, f', hx, hf⟩
    · exact .inl (hroot' r h')
    · rcases hfd x f' with h'' | ⟨_, h''⟩ <;> rw [h''] at hf
      · exact .inr ⟨x, f', hR x hx, hf⟩
      · subst hf; exact .inl hwroot
  have hAll : ∀ Q : Ref → Prop, AllRefs s Q → Q w → AllRefs (hlSt s t h a f j v w) Q := by
    intro Q hA hw
    refine ⟨fun x f' => ?_, fun u k => ?_, fun c k => hA.2.2.1 c k,
      fun u k a' f' j' sr' v' hp' => ?_, fun u k a' f' j' sr' v' w' hp' => ?_⟩
    · rcases hfd x f' with h' | ⟨_, h'⟩ <;> rw [h']
      · exact hA.1 x f'
      · exact hw
    · rcases hsl u k with h' | ⟨_, _, h'⟩ <;> rw [h']
      · exact hA.2.1 u k
      · exact hw
    · rw [hpc, upd2_eq] at hp'; split at hp'
      · cases hp'
      · exact hA.2.2.2.1 u k a' f' j' sr' v' hp'
    · rw [hpc, upd2_eq] at hp'; split at hp'
      · cases hp'
      · exact hA.2.2.2.2 u k a' f' j' sr' v' w' hp'
  have hwge := (I.fheal t h a f j sr v w hp).2
  exact
  { I with
    le := hAll _ I.le (I.le.2.2.2.2 t h a f j sr v w hp).2
    ok := hAll _ I.ok (I.ok.2.2.2.2 t h a f j sr v w hp).2
    win := fun r hr' => I.win r (hL r hr')
    fslot := fun u k hd => by
      rcases hsl u k with h' | ⟨hu, _, h'⟩ <;> rw [h']
      · exact I.fslot u k hd
      · subst hu; exact hwge
    fslow := fun u k a' f' j' sr' v' hp' => by
      rw [hpc, upd2_eq] at hp'; split at hp'
      · cases hp'
      · exact I.fslow u k a' f' j' sr' v' hp'
    fheal := fun u k a' f' j' sr' v' w' hp' => by
      rw [hpc, upd2_eq] at hp'; split at hp'
      · cases hp'
      · exact I.fheal u k a' f' j' sr' v' w' hp'
    psrc := ⟨fun u k a' f' j' sr' v' hp' => by
        rw [hpc, upd2_eq] at hp'; split at hp'
        · cases hp'
        · exact I.psrc.1 u k a' f' j' sr' v' hp',
      fun u k a' f' j' sr' v' w' hp' => by
        rw [hpc, upd2_eq] at hp'; split at hp'
        · cases hp'
        · exact I.psrc.2 u k a' f' j' sr' v' w' hp'⟩
    black := fun hm z hz hmz f' => by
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
        obtain ⟨e', o', hsr⟩ := I.psrc.2 t h x' f j sr v w hp
        have h1 := (I.le.2.2.2.2 t h x' f j sr v w hp).1
        have h2 := (I.ok.2.2.2.2 t h x' f j sr v w hp).1
        have h3 := (I.fheal t h x' f j sr v w hp).1
        rw [hsr] at h1 h2 h3; simp only [EpLe, EpGe] at h1 h3
        have hnm : ¬ isMark s.ep := fun hm => by have := E.parity.2 hm; simp [c1] at this
        have := (h2.1 (by omega)).2.2.2 hnm c2
        have hu : s.rs x' = .untouched := hu
        rw [this] at hu; cases hu
      rw [hfdx b hab, hfdx x' hxa]; exact c9 hu
    r2 := fun h2 => by
      rcases I.r2 h2 with hd | ⟨he, hs⟩
      · exact .inl hd
      · refine .inr ⟨he, fun u k a' f' j' sr' v' hp' => ?_⟩
        rw [hpc, upd2_eq] at hp'; split at hp'
        · cases hp'
        · exact hs u k a' f' j' sr' v' hp'
    fin := fun hcp => by
      have h0 := I.fin hcp
      refine ⟨h0.1, fun u k a' f' j' sr' v' hp' => ?_⟩
      rw [hpc, upd2_eq] at hp'; split at hp'
      · cases hp'
      · exact h0.2 u k a' f' j' sr' v' hp'
    post := fun hpm z hz => I.post hpm z (hR z hz)
    live := fun z hz => I.live z (hR z hz)
    oidref := fun r hr' a' e' o' he => I.oidref r (hL r hr') a' e' o' he
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

end RInv

end Binman
