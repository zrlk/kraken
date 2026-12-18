import Binman.RSpawn

/-! # Group 2: parking in `park` and waking (threads as collected objects) -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

namespace RInv

/-- Parking in `park`: the stack moves from the thread's slots into the fields of its object. -/
theorem pkP (E : EpInv C s) (I : RInv C s) {t k e o : Nat} (hc : s.ctxOK C t false)
    (hd : ∀ i, ¬ s.deep t i) (hk : s.slot t k = .ptr (C.tid t) e o)
    (hev : ∀ x b, s.cop x = some b → x ≠ C.tid t) : RInv C (pkPSt C s t) := by
  have hr := hc.1
  have ht : t < C.nt := hr.1
  have hcur := slot_cur E I hr (hd k) hk
  have hfa : ∀ x f, (pkPSt C s t).fld x f = if x = C.tid t then s.slot t f else s.fld x f := by
    intro x f; show upd s.fld (C.tid t) (s.slot t) x f = _; unfold upd; split <;> rfl
  have hsl : ∀ u i, (pkPSt C s t).slot u i = if u = t then .null else s.slot u i := by
    intro u i; show upd s.slot t (fun _ => .null) u i = _; unfold upd; split <;> rfl
  have hroot : ∀ r, Root C (pkPSt C s t) r → Root C s r ∨ r = .null := by
    rintro r (⟨u, i, hu, h⟩ | h | h | h)
    · rw [hsl] at h; split at h
      · exact .inr h.symm
      · exact .inl (.inl ⟨u, i, hu, h⟩)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr h)))
  have hR : ∀ y, Rch C (pkPSt C s t) y → Rch C s y := by
    intro y hy
    refine (rch_mono (s := s) (s' := pkPSt C s t) (fun _ => False) ?_ ?_ ?_ y hy).elim id
      False.elim
    · intro r a e o hr' he
      rcases hroot r hr' with h | h
      · exact .inl (Rch.ofRoot h he)
      · rw [h] at he; cases he
    · intro x hx; exact .inl (Rch.ofEntry hx)
    · intro x f a e o hx hf
      rcases hx with hx | hx
      · rw [hfa] at hf; split at hf
        · exact .inl (Rch.ofRoot (.inl ⟨t, f, ht, hf⟩) rfl)
        · exact .inl (RchG.fld x f a e o hx hf)
      · exact hx.elim
  have hL : ∀ r, LRef C (pkPSt C s t) r → LRef C s r ∨ r = .null := by
    rintro r (h | ⟨x, f, hx, hf⟩)
    · exact (hroot r h).elim (fun h => .inl (.inl h)) .inr
    · rw [hfa] at hf; split at hf
      · exact .inl (.inl (.inl ⟨t, f, ht, hf⟩))
      · exact .inl (.inr ⟨x, f, hR x hx, hf⟩)
  have hfP : ∀ (P : Ref → Prop), P .null → (∀ t' i, P (s.slot t' i)) → (∀ x f, P (s.fld x f)) →
      (∀ x f, P ((pkPSt C s t).fld x f)) ∧ ∀ u i, P ((pkPSt C s t).slot u i) := by
    intro P hn hs hf
    refine ⟨fun x f => ?_, fun u i => ?_⟩
    · rw [hfa]; split
      · exact hs _ _
      · exact hf _ _
    · rw [hsl]; split
      · exact hn
      · exact hs _ _
  have hle := hfP _ trivial I.le.2.1 I.le.1
  have hok := hfP _ trivial I.ok.2.1 I.ok.1
  exact
  { I with
    le := ⟨hle.1, hle.2, I.le.2.2.1, I.le.2.2.2.1, I.le.2.2.2.2⟩
    ok := ⟨hok.1, hok.2, I.ok.2.2.1, I.ok.2.2.2.1, I.ok.2.2.2.2⟩
    win := fun r hr' => (hL r hr').elim (I.win r) (fun h => by subst h; exact ⟨trivial, trivial⟩)
    fslot := fun u i hdi => by
      show EpGe (s.seen u) ((pkPSt C s t).slot u i)
      rw [hsl]; split
      · trivial
      · exact I.fslot u i (by simpa [pkPSt, upd, *] using hdi)
    black := fun hm x hx hmx f => by
      show EpGe s.ep ((pkPSt C s t).fld x f)
      rw [hfa]; split
      · have hcp : s.cp = .h1wait ∨ s.cp = .trace ∨ s.cp = .ended ∨ s.cp = .chosen :=
          E.parity.2 hm
        have hseen : s.seen t = s.ep := by
          rcases hcp with h | h | h | h
          · rename_i hx'; subst hx'; exact absurd hmx (I.nomark h _)
          · exact (E.hs (by simp [h])).1 t ht hr.2.1
          · exact (E.hs (by simp [h])).1 t ht hr.2.1
          · exact (E.hs (by simp [h])).1 t ht hr.2.1
        have := I.fslot t f (hd f); rwa [hseen] at this
      · exact I.black hm x (hR x hx) hmx f
    cop := fun x b h => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x b h
      have hxa : x ≠ C.tid t := hev x b h
      have hba : b ≠ C.tid t := fun hb => c14 (hb ▸ hcur.2.2.1)
      have hrefs := hfP (fun r => ∀ e o, r = .ptr b e o → e ≠ s.ep) (fun _ _ h => by cases h)
        c12.2.1 c12.1
      refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, fun hu => ?_, c10, c11,
        ⟨hrefs.1, hrefs.2, c12.2.2.1, c12.2.2.2.1, c12.2.2.2.2⟩, fun r hr' e o => ?_,
        fun hb' => c14 (hR b hb')⟩
      · funext f
        show upd s.fld (C.tid t) (s.slot t) b f = upd s.fld (C.tid t) (s.slot t) x f
        rw [upd_ne _ _ hba, upd_ne _ _ hxa, c9 hu]
      · rcases hL r hr' with h | h
        · exact c13 r h e o
        · subst h; exact fun h => by cases h
    post := fun hp x hx => I.post hp x (hR x hx)
    live := fun x hx => I.live x (hR x hx)
    oidref := fun r hr' a e o he => (hL r hr').elim (fun h => I.oidref r h a e o he)
      (fun h => by subst h; cases he)
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

/-- Waking a thread parked in `park`: its stack is restored from its object and healed. -/
theorem wk (E : EpInv C s) (I : RInv C s) {t w k e o : Nat} (ht : t < C.nt) (hp : s.parked t)
    (hw : s.runs C w) (hdk : ¬ s.deep w k) (hk : s.slot w k = .ptr (C.tid t) e o) :
    RInv C (wkSt C s t) := by
  have hcur := slot_cur E I hw hdk hk
  have hRa : Rch C s (C.tid t) := hcur.2.2.1
  exact RInv.healL (R := fun r => ∃ i, s.fld (C.tid t) i = r) I
    (fun r ⟨i, hi⟩ => .inr ⟨C.tid t, i, hRa, hi⟩)
    (fun hcp hm a e o ⟨i, hi⟩ => by
      have h0 := I.fin hcp
      exact I.rch_marked hm h0.1 h0.2 (E.flipped hcp) (fun c' hc' => E.cs_fin hc' hcp) _
        (RchG.fld _ i a e o hRa hi))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (htq_ps (s := s) (fun r => ∃ i, s.fld (C.tid t) i = r))
    (htq_pin (C := C) (s := s) (fun r => ∃ i, s.fld (C.tid t) i = r))
    (htq_ent (s := s) (fun r => ∃ i, s.fld (C.tid t) i = r))
    (fun u k' => by
      show upd s.slot t (fun i => s.healR (s.fld (C.tid t) i)) u k' = _ ∨ _
      by_cases hu : u = t
      · subst hu; exact .inr ⟨_, ⟨k', rfl⟩, by simp [wkSt, healToQ, upd]⟩
      · left; simp [wkSt, healToQ, upd, hu])
    (fun c k' => .inl rfl)
    (fun u hne h => by
      by_cases hu : u = t
      · subst hu; exact E.idle_of_parked hp h
      · exact absurd (by show upd s.seen t s.ep u = s.seen u; simp [upd, hu]) hne)
    (fun u k' hd => by
      show EpGe (upd s.seen t s.ep u) (upd s.slot t (fun i => s.healR (s.fld (C.tid t) i)) u k')
      by_cases hu : u = t
      · subst hu; simp only [upd_same]; exact EpGe_healR (Nat.le_refl _) _
      · simp only [upd, hu, ite_false]
        exact I.fslot u k' (by simpa [wkSt, healToQ, upd, hu] using hd))
    (fun c k' => I.fcl c k')
    I.r1
    (htq_rm (fun r => ∃ i, s.fld (C.tid t) i = r) I)
    (htq_r2 (fun r => ∃ i, s.fld (C.tid t) i = r) I E.m2)

/-- Exit: the thread's slots are released (emptied) and the descriptor is parked. -/
theorem ex (I : RInv C s) (t : Nat) : RInv C (exSt s t) := by
  have hsl : ∀ u i, (exSt s t).slot u i = if u = t then .null else s.slot u i := by
    intro u i; show upd s.slot t (fun _ => .null) u i = _; unfold upd; split <;> rfl
  have hroot : ∀ r, Root C (exSt s t) r → Root C s r ∨ r = .null := by
    rintro r (⟨u, i, hu, h⟩ | h | h | h)
    · rw [hsl] at h; split at h
      · exact .inr h.symm
      · exact .inl (.inl ⟨u, i, hu, h⟩)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr h)))
  have hR : ∀ y, Rch C (exSt s t) y → Rch C s y := by
    intro y hy
    refine (rch_mono (s := s) (s' := exSt s t) (fun _ => False) ?_ ?_ ?_ y hy).elim id
      False.elim
    · intro r a e o hr' he
      rcases hroot r hr' with h | h
      · exact .inl (Rch.ofRoot h he)
      · rw [h] at he; cases he
    · intro x hx; exact .inl (Rch.ofEntry hx)
    · intro x f a e o hx hf
      rcases hx with hx | hx
      · exact .inl (RchG.fld x f a e o hx hf)
      · exact hx.elim
  have hL : ∀ r, LRef C (exSt s t) r → LRef C s r ∨ r = .null := by
    rintro r (h | ⟨x, f, hx, hf⟩)
    · exact (hroot r h).elim (fun h => .inl (.inl h)) .inr
    · exact .inl (.inr ⟨x, f, hR x hx, hf⟩)
  have hsP : ∀ (P : Ref → Prop), P .null → (∀ t' i, P (s.slot t' i)) →
      ∀ u i, P ((exSt s t).slot u i) := by
    intro P hn hs u i
    rw [hsl]; split
    · exact hn
    · exact hs _ _
  exact
  { I with
    le := ⟨I.le.1, hsP _ trivial I.le.2.1, I.le.2.2.1, I.le.2.2.2.1, I.le.2.2.2.2⟩
    ok := ⟨I.ok.1, hsP _ trivial I.ok.2.1, I.ok.2.2.1, I.ok.2.2.2.1, I.ok.2.2.2.2⟩
    win := fun r hr' => (hL r hr').elim (I.win r) (fun h => by subst h; exact ⟨trivial, trivial⟩)
    fslot := fun u i hdi => by
      show EpGe (s.seen u) ((exSt s t).slot u i)
      rw [hsl]; split
      · trivial
      · exact I.fslot u i hdi
    black := fun hm x hx hmx f => I.black hm x (hR x hx) hmx f
    cop := fun x b h => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x b h
      refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
        ⟨c12.1, hsP (fun r => ∀ e o, r = .ptr b e o → e ≠ s.ep) (fun _ _ h => by cases h)
          c12.2.1, c12.2.2.1, c12.2.2.2.1, c12.2.2.2.2⟩, fun r hr' e o => ?_,
        fun hb' => c14 (hR b hb')⟩
      rcases hL r hr' with h | h
      · exact c13 r h e o
      · subst h; exact fun h => by cases h
    post := fun hp x hx => I.post hp x (hR x hx)
    live := fun x hx => I.live x (hR x hx)
    oidref := fun r hr' a e o he => (hL r hr').elim (fun h => I.oidref r h a e o he)
      (fun h => by subst h; cases he)
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

end RInv

end Binman
