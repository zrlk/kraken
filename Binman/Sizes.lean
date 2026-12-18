import Binman.DPStep

/-!
# Object sizes and a copy reserve

The base model has no sizes: an address holds one object, whatever its size. Here sizes enter
as configuration. `SzC.sz` gives the words of an object by its identity (`oid`), so a copy has
the size of its source. Every object has at most `SzC.omax` words. There are `SzC.nw` workers
(the threads are the `C.nt` of the base configuration). The copy reserve holds `SzC.rsv` words,
set aside at choose.

Addresses stay identities. Capacity is counted in words: a copy takes the words of its object
from the reserve when it starts. The words of an installed copy stay taken until the next
choose. The words of a losing copy go back at its install.

This file has the list sums and facts about base steps: a step makes an address live only
outside the evacuation set, it does not change the identity of a live address, and away from
choose it changes the evacuation set not at all and a header only from untouched to pinned
(when no collector copy is in flight).
-/

namespace Binman

open Classical

/-- Sizes and the copy reserve. -/
structure SzC where
  /-- words of the object with identity `o` -/
  sz : Nat → Nat
  /-- the largest object -/
  omax : Nat
  hsz : ∀ o, sz o ≤ omax
  /-- workers that copy -/
  nw : Nat
  /-- words of the copy reserve -/
  rsv : Nat

section sums

variable {α : Type} [DecidableEq α]

theorem sum_map_le (f : α → Nat) (M : Nat) (hf : ∀ a, f a ≤ M) :
    ∀ l : List α, (l.map f).sum ≤ l.length * M
  | [] => by simp
  | a :: l => by
    have := sum_map_le f M hf l
    have := hf a
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- A sum of terms at most `M`, one of them zero, leaves room for one more `M`. -/
theorem sum_map_le_zero (f : α → Nat) (M : Nat) (hf : ∀ a, f a ≤ M) {k : α} (hk0 : f k = 0) :
    ∀ l : List α, k ∈ l → (l.map f).sum + M ≤ l.length * M
  | [], h => by simp at h
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    by_cases hak : a = k
    · subst hak
      have := sum_map_le f M hf l
      omega
    · have hk : k ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hak
        · exact h
      have := sum_map_le_zero f M hf hk0 l hk
      have := hf a
      omega

/-- Changing one term of a sum over a list without repeats. -/
theorem sum_map_change (f g : α → Nat) {k : α} (hg : ∀ a, a ≠ k → g a = f a) :
    ∀ l : List α, l.Nodup → k ∈ l → (l.map g).sum + f k = (l.map f).sum + g k
  | [], _, h => by simp at h
  | a :: l, hn, h => by
    have hn' := List.nodup_cons.mp hn
    simp only [List.map_cons, List.sum_cons]
    by_cases hak : a = k
    · subst hak
      have : l.map g = l.map f := by
        apply List.map_congr_left
        intro b hb
        exact hg b (fun he => hn'.1 (he ▸ hb))
      rw [this]; omega
    · have hk : k ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hak
        · exact h
      have := sum_map_change f g hg l hn'.2 hk
      rw [hg a hak]; omega

theorem sum_map_mono (f g : α → Nat) (hg : ∀ a, g a ≤ f a) :
    ∀ l : List α, (l.map g).sum ≤ (l.map f).sum
  | [] => by simp
  | a :: l => by
    have := sum_map_mono f g hg l
    have := hg a
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A sum of terms below `f`, one of them zero, leaves room for that term of `f`. -/
theorem sum_map_le_pt (f g : α → Nat) (hg : ∀ a, g a ≤ f a) {k : α} (hk0 : g k = 0) :
    ∀ l : List α, k ∈ l → (l.map g).sum + f k ≤ (l.map f).sum
  | [], h => by simp at h
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    by_cases hak : a = k
    · subst hak
      have := sum_map_mono f g hg l
      omega
    · have hk : k ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hak
        · exact h
      have := sum_map_le_pt f g hg hk0 l hk
      have := hg a
      omega

end sums

variable {C : Cfg} {D : Design}

/-- A base step makes an address live only outside the evacuation set. -/
theorem step_live_new {s s' : St} {l : Lbl} (hst : Step C D s l s') {a : Nat}
    (h' : s'.live a) (h : ¬ s.live a) : ¬ s.ev (C.reg a) := by
  cases hst
  case ch => exact absurd h'.1 h
  case al t j b _ _ hav _ =>
    by_cases hab : a = b
    · subst hab; exact hav.2
    · exact absurd (by simpa [alSt, upd, hab] using h') h
  case sp t u c j A arg _ _ _ _ _ _ hav _ =>
    by_cases hab : a = C.tid u
    · subst hab; exact hav.2
    · exact absurd (by simpa [spSt, alSt, upd, hab] using h') h
  case cpy x b _ _ _ _ _ hav _ =>
    by_cases hab : a = b
    · subst hab; exact hav.2
    · exact absurd (by simpa [upd, hab] using h') h
  case ins => exfalso; split at h' <;> simp_all [upd]
  case ld => exfalso; dsimp only [ldSt] at h'; split at h' <;> exact h h'
  case trM => exfalso; split at h' <;> exact h h'
  case tr => exfalso; dsimp only [trSt] at h'; split at h' <;> exact h h'
  case trC => exfalso; dsimp only [scC] at h'; split at h' <;> exact h h'
  case ck => exact absurd (by simpa using h') h
  case cAck => exact absurd (by simpa using h') h
  case res => exfalso; dsimp only at h'; split at h' <;> exact h (by simpa using h')
  all_goals exact absurd h' h

/-- A base step does not change the identity of a live address. -/
theorem step_oid {s s' : St} {l : Lbl} (hst : Step C D s l s') {a : Nat} (h : s.live a) :
    s'.oid a = s.oid a := by
  cases hst
  case al t j b _ _ hav _ =>
    have hab : a ≠ b := fun he => hav.1 (he ▸ h)
    simp only [alSt]; exact upd_ne _ _ hab
  case sp t u c j A arg _ _ _ _ _ _ hav _ =>
    have hab : a ≠ C.tid u := fun he => hav.1 (he ▸ h)
    simp only [spSt, alSt]; exact upd_ne _ _ hab
  case cpy x b _ _ _ _ _ hav _ =>
    have hab : a ≠ b := fun he => hav.1 (he ▸ h)
    exact upd_ne _ _ hab
  case ins => split <;> rfl
  case ld => dsimp only [ldSt]; split <;> rfl
  case trM => split <;> rfl
  case tr => dsimp only [trSt]; split <;> rfl
  case trC => dsimp only [scC]; split <;> rfl
  case ck => simp
  case cAck => simp
  case res => dsimp only; split <;> simp
  all_goals rfl

theorem healToBuf_rsP {s : St} {R : Ref → Prop} {c a : Nat} :
    (healToBuf C s R c).rs a = s.rs a ∨
      (s.rs a = .untouched ∧ (healToBuf C s R c).rs a = .pinned) := by
  simp only [healToBuf]; split
  · rename_i h; exact .inr ⟨h.2.2.1, rfl⟩
  · exact .inl rfl

theorem healToQ_rsP {s : St} {R : Ref → Prop} {a : Nat} :
    (healToQ C s R).rs a = s.rs a ∨ (s.rs a = .untouched ∧ (healToQ C s R).rs a = .pinned) := by
  simp only [healToQ]; split
  · rename_i h; exact .inr ⟨h.2.2.1, rfl⟩
  · exact .inl rfl

theorem ackSt_rsP {s : St} {c a : Nat} :
    (ackSt C s c).rs a = s.rs a ∨ (s.rs a = .untouched ∧ (ackSt C s c).rs a = .pinned) := by
  unfold ackSt; split
  · exact healToBuf_rsP (c := c)
  · exact .inl rfl

theorem rsP_trans {r r1 r2 : RS} (h1 : r1 = r ∨ (r = .untouched ∧ r1 = .pinned))
    (h2 : r2 = r1 ∨ (r1 = .untouched ∧ r2 = .pinned)) :
    r2 = r ∨ (r = .untouched ∧ r2 = .pinned) := by
  rcases h1 with h1 | ⟨hu, hp⟩
  · subst h1; exact h2
  · rcases h2 with h2 | ⟨hu', _⟩
    · exact .inr ⟨hu, h2.trans hp⟩
    · rw [hp] at hu'; cases hu'

theorem ckSt_rsP {s : St} {t a : Nat} {Dp : Nat → Prop} :
    (ckSt C s t Dp).rs a = s.rs a ∨ (s.rs a = .untouched ∧ (ckSt C s t Dp).rs a = .pinned) := by
  have h1 : (ckSt C s t Dp).rs a = (healToBuf C (ackSt C s (s.cpu t))
      (fun r => ∃ i, ¬ Dp i ∧ s.slot t i = r) (s.cpu t)).rs a := rfl
  rw [h1]
  exact rsP_trans (ackSt_rsP (C := C) (s := s) (c := s.cpu t) (a := a))
    (healToBuf_rsP (C := C) (s := ackSt C s (s.cpu t))
      (R := fun r => ∃ i, ¬ Dp i ∧ s.slot t i = r) (c := s.cpu t) (a := a))

/-- Away from choose, with no collector copy in flight, a base step changes a header only from
untouched to pinned. -/
theorem step_rsP {s s' : St} {l : Lbl} (hst : Step C D s l s') (hco : ∀ x, s.cop x = none)
    (hnc : ¬ (s.cp = .ended ∧ s'.cp = .chosen)) (a : Nat) :
    s'.rs a = s.rs a ∨ (s.rs a = .untouched ∧ s'.rs a = .pinned) := by
  cases hst
  case ch _ hc _ _ => exact absurd ⟨hc, rfl⟩ hnc
  case sl t hh a' f j sr x e o _ =>
    simp only [slSt]; split
    · rename_i hx
      by_cases hax : a = x
      · subst hax; exact .inr ⟨hx.2.2, upd_same _ _ _⟩
      · exact .inl (upd_ne _ _ hax)
    · exact .inl rfl
  case ins x b hx => rw [hco x] at hx; cases hx
  case ld => left; dsimp only [ldSt]; split <;> rfl
  case trM => left; split <;> rfl
  case tr => left; dsimp only [trSt]; split <;> rfl
  case trC => left; dsimp only [scC]; split <;> rfl
  case ck => exact ckSt_rsP
  case cAck => exact ackSt_rsP
  case res t c Dp _ _ _ _ _ _ _ =>
    dsimp only; split
    · exact ckSt_rsP (s := { s with parked := upd s.parked t False, cpu := upd s.cpu t c })
    · exact ackSt_rsP (s := { s with parked := upd s.parked t False, cpu := upd s.cpu t c })
  case rb t k i j _ _ _ => exact healToBuf_rsP (C := C) (s := s) (c := s.cpu t)
  case frT t i _ _ => exact healToBuf_rsP (C := C) (s := s) (c := s.cpu t)
  case frC => exact healToQ_rsP
  case scP => exact healToQ_rsP
  case wk => exact healToQ_rsP
  all_goals exact .inl rfl

/-- Away from choose, a base step does not change the evacuation set. -/
theorem step_ev_nc {s s' : St} {l : Lbl} (hst : Step C D s l s')
    (hnc : ¬ (s.cp = .ended ∧ s'.cp = .chosen)) : s'.ev = s.ev := by
  cases hst
  case ch _ hc _ _ => exact absurd ⟨hc, rfl⟩ hnc
  case ld => dsimp only [ldSt]; split <;> rfl
  case trM => split <;> rfl
  case tr => dsimp only [trSt]; split <;> rfl
  case trC => dsimp only [scC]; split <;> rfl
  case ins => split <;> rfl
  case ck => simp
  case cAck => simp
  case res => dsimp only; split <;> simp
  all_goals rfl

end Binman
