import Binman.RCopy

/-! # Group 2: spawn -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

theorem EpGe.mono {k m : Nat} {r : Ref} (h : EpGe k r) (hm : m ≤ k) : EpGe m r := by
  cases r with
  | null => trivial
  | ptr a e o => simp only [EpGe] at h ⊢; omega

theorem spSt_slot (t u c : Nat) (A : Nat → Prop) (arg : Nat → Nat) (t' i : Nat) :
    (spSt s t u c A arg).slot t' i = s.slot t' i ∨
      (t' = u ∧ A i ∧ (spSt s t u c A arg).slot t' i = s.slot t (arg i)) ∨
      (spSt s t u c A arg).slot t' i = .null := by
  by_cases h : t' = u
  · subst h
    by_cases hA : A i
    · exact .inr (.inl ⟨rfl, hA, by simp [spSt, upd, hA]⟩)
    · exact .inr (.inr (by simp [spSt, upd, hA]))
  · exact .inl (by simp [spSt, upd, h])

namespace RInv

theorem sp (E : EpInv C s) (I : RInv C s) {t u c : Nat} {A : Nat → Prop} {arg : Nat → Nat}
    (hc : s.ctxOK C t false) (hpu : s.parked u) (hcn : c < C.nc)
    (hA : ∀ i, A i → ¬ s.deep t (arg i)) : RInv C (spSt s t u c A arg) := by
  have hsl := spSt_slot (s := s) t u c A arg
  have ht : t < C.nt := hc.1.1
  have hroot : ∀ r, Root C (spSt s t u c A arg) r → Root C s r ∨ r = .null := by
    rintro r (⟨t', i, ht', h⟩ | h | h | h)
    · rcases hsl t' i with h1 | ⟨_, _, h1⟩ | h1 <;> rw [h1] at h
      · exact .inl (.inl ⟨t', i, ht', h⟩)
      · exact .inl (.inl ⟨t, arg i, ht, h⟩)
      · exact .inr h.symm
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr h)))
  have hR : ∀ y, Rch C (spSt s t u c A arg) y → Rch C s y :=
    rch_sub (fun _ => rfl) rfl (fun z hz => Rch.ofEntry hz)
      (fun r a e o hr he => (hroot r hr).elim (fun h => Rch.ofRoot h he)
        (fun h => by rw [h] at he; cases he))
  have hL : ∀ r, LRef C (spSt s t u c A arg) r → LRef C s r ∨ r = .null := by
    rintro r (h | ⟨x, f, hx, hf⟩)
    · exact (hroot r h).elim (fun h => .inl (.inl h)) .inr
    · exact .inl (.inr ⟨x, f, hR x hx, hf⟩)
  have hslP : ∀ (P : Ref → Prop), P .null → (∀ t' i, P (s.slot t' i)) →
      ∀ t' i, P ((spSt s t u c A arg).slot t' i) := by
    intro P hn hs t' i
    rcases hsl t' i with h | ⟨_, _, h⟩ | h <;> rw [h]
    · exact hs _ _
    · exact hs _ _
    · exact hn
  have hidle : ∀ h, s.pc u h = .idle := E.idle_of_parked hpu
  exact
  { I with
    le := ⟨I.le.1, hslP _ trivial I.le.2.1, I.le.2.2.1, I.le.2.2.2.1, I.le.2.2.2.2⟩
    ok := ⟨I.ok.1, hslP _ trivial I.ok.2.1, I.ok.2.2.1, I.ok.2.2.2.1, I.ok.2.2.2.2⟩
    win := fun r hr => (hL r hr).elim (I.win r) (fun h => by subst h; exact ⟨trivial, trivial⟩)
    fslot := fun t' i hd => by
      by_cases htu : t' = u
      · subst htu
        by_cases hA' : A i
        · have hst : s.seen t = s.ep := Classical.byContradiction fun hne =>
            hd (by simp [spSt, upd, hA', hne])
          have h1 := I.fslot t (arg i) (hA i hA')
          rw [hst] at h1
          have h2 : (spSt s t t' c A arg).slot t' i = s.slot t (arg i) := by simp [spSt, upd, hA']
          have h3 : (spSt s t t' c A arg).seen t' = s.cseen c := by simp [spSt, upd]
          rw [h2, h3]; exact h1.mono (E.cseen_le c)
        · have h2 : (spSt s t t' c A arg).slot t' i = .null := by simp [spSt, upd, hA']
          rw [h2]; trivial
      · have h1 := I.fslot t' i (by simpa [spSt, upd, htu] using hd)
        simpa [spSt, upd, htu] using h1
    fslow := fun t' h a f j sr v hp => by
      by_cases htu : t' = u
      · subst htu; have hp' : s.pc t' h = _ := hp; rw [hidle h] at hp'; cases hp'
      · simpa [spSt, upd, htu] using I.fslow t' h a f j sr v hp
    fheal := fun t' h a f j sr v w hp => by
      by_cases htu : t' = u
      · subst htu; have hp' : s.pc t' h = _ := hp; rw [hidle h] at hp'; cases hp'
      · simpa [spSt, upd, htu] using I.fheal t' h a f j sr v w hp
    black := fun hm x hx hmx f => I.black hm x (hR x hx) hmx f
    cop := fun x b h => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x b h
      refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ⟨c12.1,
        hslP (fun r => ∀ e o, r = .ptr b e o → e ≠ s.ep) (fun _ _ h => by cases h) c12.2.1,
        c12.2.2.1, c12.2.2.2.1, c12.2.2.2.2⟩,
        fun r hr e o => ?_, fun hb' => c14 (hR b hb')⟩
      rcases hL r hr with h | h
      · exact c13 r h e o
      · subst h; exact fun h => by cases h
    post := fun hp x hx => I.post hp x (hR x hx)
    live := fun x hx => I.live x (hR x hx)
    oidref := fun r hr a e o he => (hL r hr).elim (fun h => I.oidref r h a e o he)
      (fun h => by subst h; cases he)
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

end RInv

end Binman
