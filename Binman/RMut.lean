import Binman.RSimple

/-! # Group 2: mutator steps that only move references between slots, and loads -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

theorem upd2_eq {α β : Sort _} [DecidableEq β] (f : Nat → β → α) (t : Nat) (j : β) (v : α)
    (u : Nat) (k : β) : upd f t (upd (f t) j v) u k = if u = t ∧ k = j then v else f u k := by
  by_cases hu : u = t
  · subst hu; by_cases hk : k = j
    · subst hk; simp [upd]
    · simp [upd, hk]
  · simp [upd, hu]

/-- A runnable context whose mask is not the current one: a handshake is in progress. -/
theorem unflipped (E : EpInv C s) {t : Nat} (hr : s.runs C t) (hne : s.seen t ≠ s.ep) :
    s.cp = .h1wait ∨ s.cp = .h3wait := by
  cases hcp : s.cp <;>
    first
    | exact .inl rfl
    | exact .inr rfl
    | exact absurd ((E.hs (by simp [hcp])).1 t hr.1 hr.2.1) hne

/-- The non-deep slots of a runnable context name live, unmoved, reachable objects. -/
theorem slot_cur (E : EpInv C s) (I : RInv C s) {t i a e o : Nat} (hr : s.runs C t)
    (hd : ¬ s.deep t i) (hs : s.slot t i = .ptr a e o) :
    s.live a ∧ s.fwdA a = a ∧ Rch C s a ∧ s.seen t ≤ e ∧ e ≤ s.ep := by
  have h1 := I.le.2.1 t i; have h2 := I.ok.2.1 t i; have h3 := I.fslot t i hd
  rw [hs] at h1 h2 h3
  simp only [EpLe, EpGe] at h1 h3
  have h4 := E.seen_ge t hr.1 hr.2.1
  have hlm : s.live a ∧ ¬ s.moved a := by
    by_cases he : e = s.ep
    · exact ⟨(h2.1 he).1, (h2.1 he).2.1⟩
    · apply h2.2 (by omega)
      have hne : s.seen t ≠ s.ep := by omega
      rcases unflipped E hr hne with h | h <;> simp [h]
  have hf := St.fwdA_of_not_moved hlm.2
  have h5 : Rch C s (s.fwdA a) := Rch.ofRoot (r := .ptr a e o) (.inl ⟨t, i, hr.1, hs⟩) rfl
  rw [hf] at h5
  exact ⟨hlm.1, hf, h5, h3, h1⟩

/-- A load by a context with the current mask from a marked object passes the fast path. -/
theorem ld_good (E : EpInv C s) (I : RInv C s) {t i a e o : Nat} (hr : s.runs C t)
    (hd : ¬ s.deep t i) (hs : s.slot t i = .ptr a e o) (hm : isMark s.ep)
    (hseen : s.seen t = s.ep) (hma : s.mark a) (f : Nat) :
    (s.fld a f).good (s.seen t) = true := by
  have hc := slot_cur E I hr hd hs
  have h1 := I.black hm a hc.2.2.1 hma f
  have h2 := I.le.1 a f
  rw [hseen]
  cases h : s.fld a f with
  | null => rfl
  | ptr a' e' o' =>
    rw [h] at h1 h2; simp only [EpLe, EpGe] at h1 h2
    simp only [Ref.good, beq_iff_eq]
    rw [show e' = s.ep by omega]

theorem root_setSlot {s' : St} {t j : Nat} {v r : Ref}
    (hs' : s' = { s with slot := upd s.slot t (upd (s.slot t) j v) }) (h : Root C s' r) :
    Root C s r ∨ r = v := by
  subst hs'
  rcases h with ⟨u, k, hu, h⟩ | h | h | h
  · dsimp only at h; rw [upd2_eq] at h
    split at h
    · exact .inr h.symm
    · exact .inl (.inl ⟨u, k, hu, h⟩)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

theorem rch_setSlot {s' : St} {t j : Nat} {v : Ref}
    (hs' : s' = { s with slot := upd s.slot t (upd (s.slot t) j v) })
    (hv : ∀ a e o, v = .ptr a e o → Rch C s (s.fwdA a)) : ∀ y, Rch C s' y → Rch C s y := by
  intro y hy
  refine (rch_mono (s := s) (fun _ => False) ?_ ?_ ?_ y hy).elim id False.elim
  · intro r a e o hr he
    rcases root_setSlot hs' hr with h | h
    · subst hs'; exact .inl (Rch.ofRoot h he)
    · subst hs'; exact .inl (hv a e o (h ▸ he))
  · intro x hx; subst hs'; exact .inl (Rch.ofEntry hx)
  · intro x f a e o hx hf
    subst hs'
    rcases hx with hx | hx
    · exact .inl (RchG.fld x f a e o hx hf)
    · exact hx.elim

theorem lref_setSlot {s' : St} {t j : Nat} {v : Ref}
    (hs' : s' = { s with slot := upd s.slot t (upd (s.slot t) j v) })
    (hv : ∀ a e o, v = .ptr a e o → Rch C s (s.fwdA a)) {r : Ref} (h : LRef C s' r) :
    LRef C s r ∨ r = v := by
  rcases h with h | ⟨x, f, hx, hf⟩
  · rcases root_setSlot hs' h with h | h
    · exact .inl (.inl h)
    · exact .inr h
  · have := rch_setSlot hs' hv x hx
    subst hs'
    exact .inl (.inr ⟨x, f, this, hf⟩)

/-- Overwriting one slot with a reference that is reachable, in the window, and good for
the context's mask. -/
theorem RInv.setSlot (I : RInv C s) {s' : St} {t j : Nat} {v : Ref}
    (hs' : s' = { s with slot := upd s.slot t (upd (s.slot t) j v) })
    (hvR : ∀ a e o, v = .ptr a e o → Rch C s (s.fwdA a))
    (hvO : ∀ a e o, v = .ptr a e o → s.oid (s.fwdA a) = o)
    (hvW : Win s v) (hv3 : RefOK C s v) (hv4 : EpGe (s.seen t) v) : RInv C s' := by
  have hR := rch_setSlot hs' hvR
  have hL := fun r => lref_setSlot (r := r) hs' hvR
  subst hs'
  have hsl : ∀ u k, upd s.slot t (upd (s.slot t) j v) u k = v ∨
      upd s.slot t (upd (s.slot t) j v) u k = s.slot u k := by
    intro u k; rw [upd2_eq]; split
    · exact .inl rfl
    · exact .inr rfl
  exact
  { I with
    le := ⟨I.le.1, fun u k => by
        dsimp only; rcases hsl u k with h | h <;> rw [h]
        · exact hvW.1
        · exact I.le.2.1 u k, I.le.2.2.1, I.le.2.2.2.1, I.le.2.2.2.2⟩
    ok := ⟨I.ok.1, fun u k => by
        dsimp only; rcases hsl u k with h | h <;> rw [h]
        · exact hv3
        · exact I.ok.2.1 u k, I.ok.2.2.1, I.ok.2.2.2.1, I.ok.2.2.2.2⟩
    win := fun r hr => by
      rcases hL r hr with h | h
      · exact I.win r h
      · subst h; exact hvW
    fslot := fun u k hd => by
      dsimp only at hd ⊢; rw [upd2_eq]; split
      · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact hv4
      · exact I.fslot u k hd
    black := fun hm x hx hmx f => I.black hm x (hR x hx) hmx f
    cop := fun x b h => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x b h
      have hb : s.fwdA b = b := by
        unfold St.fwdA fwdR; rw [I.rsun b c5]
      have hvb : ∀ e o, v ≠ .ptr b e o := fun e o he => c14 (hb ▸ hvR b e o he)
      refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ⟨c12.1, fun u k e o he => ?_,
        c12.2.2.1, c12.2.2.2.1, c12.2.2.2.2⟩, fun r hr e o => ?_, fun hb' => c14 (hR b hb')⟩
      · dsimp only at he; rcases hsl u k with h | h <;> rw [h] at he
        · exact absurd he (hvb e o)
        · exact c12.2.1 u k e o he
      · rcases hL r hr with h | h
        · exact c13 r h e o
        · subst h; exact hvb e o
    post := fun hp x hx => I.post hp x (hR x hx)
    live := fun x hx => I.live x (hR x hx)
    oidref := fun r hr a e o he => by
      rcases hL r hr with h | h
      · exact I.oidref r h a e o he
      · subst h; exact hvO a e o he
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

namespace RInv

theorem mv (I : RInv C s) {t : Nat} {h : Bool} {i j : Nat} (hc : s.ctxOK C t h)
    (hi : ¬ s.deep t i) : RInv C { s with slot := upd s.slot t (upd (s.slot t) j (s.slot t i)) } := by
  have hroot : Root C s (s.slot t i) := .inl ⟨t, i, hc.1.1, rfl⟩
  exact I.setSlot rfl (fun a e o he => Rch.ofRoot hroot he)
    (fun a e o he => I.oidref _ (.inl hroot) a e o he) (I.win _ (.inl hroot)) (I.ok.2.1 t i)
    (I.fslot t i hi)

theorem nul (I : RInv C s) {t j : Nat} :
    RInv C { s with slot := upd s.slot t (upd (s.slot t) j .null) } :=
  I.setSlot rfl (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) ⟨trivial, trivial⟩
    trivial trivial

theorem rc (I : RInv C s) {t k j : Nat} (hc : s.ctxOK C t true) :
    RInv C { s with slot := upd s.slot t (upd (s.slot t) j (s.cl (s.cpu t) k)) } := by
  have hroot : Root C s (s.cl (s.cpu t) k) := .inr (.inl ⟨s.cpu t, k, hc.1.2.2.1, rfl⟩)
  have h4 := I.fcl (s.cpu t) k
  rw [← hc.1.2.2.2] at h4
  exact I.setSlot rfl (fun a e o he => Rch.ofRoot hroot he)
    (fun a e o he => I.oidref _ (.inl hroot) a e o he) (I.win _ (.inl hroot))
    (I.ok.2.2.1 (s.cpu t) k) h4

end RInv

end Binman
