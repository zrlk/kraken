import Binman.Theorems

/-!
# Shape lemmas for the base steps, used by variant (d+)

Each lemma says which base steps can change one component of the state, and how. The last one,
`frozen`, is the fact variant (d+) rests on: in the copy phase no step changes the fields of an
untouched, marked object of the evacuation set (so every copier that reads it reads the same
fields, whenever and in whatever order it reads them).
-/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

theorem healToBuf_ev {s : St} {R : Ref → Prop} {c : Nat} : (healToBuf C s R c).ev = s.ev := rfl
theorem healToQ_ev {s : St} {R : Ref → Prop} : (healToQ C s R).ev = s.ev := rfl

macro "stsimp" : tactic => `(tactic| simp [ldSt, slSt, hlSt, alSt, trSt, exSt, pkPSt, wkSt,
  spSt, scC, chSt, ckSt, ackSt, healToBuf, healToQ] at *)

/-- The evacuation set changes only at choose. -/
theorem step_ev {s s' : St} {l : Lbl} (hst : Step C D s l s') : s'.ev = s.ev ∨ s.cp = .ended := by
  cases hst
  case ch E hcp _ _ => exact .inr hcp
  case ld => left; dsimp only [ldSt]; split <;> rfl
  case trM => left; split <;> rfl
  case tr => left; dsimp only [trSt]; split <;> rfl
  case trC => left; dsimp only [scC]; split <;> rfl
  case ins => left; split <;> rfl
  case ck => left; simp
  case cAck => left; simp
  case res => left; dsimp only; split <;> simp
  all_goals exact .inl rfl

/-- Liveness only grows, except at choose and when a lost copy is discarded (the step `ins`,
the only step besides `cpy` that changes `cop`). -/
theorem step_live_keep {s s' : St} {l : Lbl} (hst : Step C D s l s') (hco : s'.cop = s.cop)
    (hcp : s.cp ≠ .ended) {y : Nat} (hy : s.live y) : s'.live y := by
  cases hst
  case ch _ hc _ _ => exact absurd hc hcp
  case ins x b hx =>
    exfalso; split at hco
    all_goals (have := congrFun hco x; simp [hx] at this)
  case ld => dsimp only [ldSt]; split <;> exact hy
  case trM => split <;> exact hy
  case tr => dsimp only [trSt]; split <;> exact hy
  case trC => dsimp only [scC]; split <;> exact hy
  case ck => simpa using hy
  case cAck => simpa using hy
  case res => dsimp only; split <;> simpa using hy
  case al t j b _ _ _ _ =>
    simp only [alSt, upd]; split <;> simp_all
  case sp t u c j A arg _ _ _ _ _ _ _ _ =>
    simp only [spSt, alSt, upd]; split <;> simp_all
  case cpy x b _ _ _ _ _ _ _ =>
    simp only [upd]; split <;> simp_all
  all_goals exact hy

/-- A root heal changes only untouched headers. -/
theorem healToBuf_rsU {s : St} {R : Ref → Prop} {c a : Nat} :
    (healToBuf C s R c).rs a = s.rs a ∨ s.rs a = .untouched := by
  simp only [healToBuf]; split
  · rename_i h; exact .inr h.2.2.1
  · exact .inl rfl

theorem healToQ_rsU {s : St} {R : Ref → Prop} {a : Nat} :
    (healToQ C s R).rs a = s.rs a ∨ s.rs a = .untouched := by
  simp only [healToQ]; split
  · rename_i h; exact .inr h.2.2.1
  · exact .inl rfl

theorem ackSt_rsU {s : St} {c a : Nat} : (ackSt C s c).rs a = s.rs a ∨ s.rs a = .untouched := by
  unfold ackSt; split
  · exact healToBuf_rsU (c := c)
  · exact .inl rfl

theorem ckSt_rsU {s : St} {t a : Nat} {Dp : Nat → Prop} :
    (ckSt C s t Dp).rs a = s.rs a ∨ s.rs a = .untouched := by
  have h1 : (ckSt C s t Dp).rs a = (healToBuf C (ackSt C s (s.cpu t))
      (fun r => ∃ i, ¬ Dp i ∧ s.slot t i = r) (s.cpu t)).rs a := rfl
  rw [h1]
  rcases healToBuf_rsU (C := C) (s := ackSt C s (s.cpu t))
      (R := fun r => ∃ i, ¬ Dp i ∧ s.slot t i = r) (c := s.cpu t) (a := a) with h | h <;>
    rcases ackSt_rsU (C := C) (s := s) (c := s.cpu t) (a := a) with h' | h'
  · exact .inl (h.trans h')
  · exact .inr h'
  · exact .inr (h' ▸ h)
  · exact .inr h'

/-- Only untouched headers change, except at choose. -/
theorem step_rsU {s s' : St} {l : Lbl} (hst : Step C D s l s') (a : Nat) :
    s'.rs a = s.rs a ∨ s.rs a = .untouched ∨ s.cp = .ended := by
  cases hst
  case ch _ hc _ _ => exact .inr (.inr hc)
  case sl t hh a' f j sr x e o _ =>
    simp only [slSt]; split
    · rename_i hx
      by_cases hax : a = x
      · subst hax; exact .inr (.inl hx.2.2)
      · exact .inl (upd_ne _ _ hax)
    · exact .inl rfl
  case ins x b hx =>
    split
    · rename_i hu
      by_cases hax : a = x
      · subst hax; exact .inr (.inl hu)
      · exact .inl (upd_ne _ _ hax)
    · exact .inl rfl
  case ld => left; dsimp only [ldSt]; split <;> rfl
  case trM => left; split <;> rfl
  case tr => left; dsimp only [trSt]; split <;> rfl
  case trC => left; dsimp only [scC]; split <;> rfl
  case ck => exact (ckSt_rsU).imp_right .inl
  case cAck => exact (ackSt_rsU).imp_right .inl
  case res t c Dp _ _ _ _ _ _ _ =>
    dsimp only; split
    · exact (ckSt_rsU (s := { s with parked := upd s.parked t False, cpu := upd s.cpu t c })).imp_right .inl
    · exact (ackSt_rsU (s := { s with parked := upd s.parked t False, cpu := upd s.cpu t c })).imp_right .inl
  case rb t k i j _ _ _ => exact (healToBuf_rsU (C := C) (s := s) (c := s.cpu t)).imp_right .inl
  case frT t i _ _ => exact (healToBuf_rsU (C := C) (s := s) (c := s.cpu t)).imp_right .inl
  case frC => exact (healToQ_rsU).imp_right .inl
  case scP => exact (healToQ_rsU).imp_right .inl
  case wk => exact (healToQ_rsU).imp_right .inl
  all_goals exact .inl rfl

/-- A header becomes untouched only at choose. -/
theorem step_rs_untouched {s s' : St} {l : Lbl} (hst : Step C D s l s') {a : Nat}
    (h : s'.rs a = .untouched) : s.rs a = .untouched ∨ s.cp = .ended := by
  rcases step_rsU hst a with h' | h' | h'
  · exact .inl (h' ▸ h)
  · exact .inl h'
  · exact .inr h'

/-- The collector phase changes only by the collector's phase steps. -/
theorem step_cp {s s' : St} {l : Lbl} (hst : Step C D s l s') :
    s'.cp = s.cp ∨
    (s'.cp = .h1wait ∧ s.cp = .done) ∨ (s'.cp = .trace ∧ s.cp = .h1wait) ∨
    (s'.cp = .ended ∧ s.rstage = 2 ∧ (D.f5 = false ∨ ∀ t, t < C.nt → s.rack t)) ∨
    (s'.cp = .chosen ∧ s.cp = .ended) ∨ (s'.cp = .h3wait ∧ s.cp = .chosen) ∨
    (s'.cp = .copy ∧ s.cp = .h3wait) ∨
    (s'.cp = .done ∧ s.cp = .copy ∧ s'.rs = s.rs ∧
      ∀ x, s.ev (C.reg x) → s.mark x → s.rs x ≠ .untouched) := by
  cases hst
  case h1 hc _ _ => exact .inr (.inl ⟨rfl, hc⟩)
  case h1c hc _ => exact .inr (.inr (.inl ⟨rfl, hc⟩))
  case rE5 _ h2 hra _ _ _ => exact .inr (.inr (.inr (.inl ⟨rfl, h2, .inr hra⟩)))
  case rE0 hf h2 _ _ _ => exact .inr (.inr (.inr (.inl ⟨rfl, h2, .inl hf⟩)))
  case ch _ hc _ _ => exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hc⟩))))
  case h3 hc _ => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hc⟩)))))
  case h3c hc _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hc⟩))))))
  case rd hc hx _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hc, rfl, hx⟩))))))
  case ld => left; dsimp only [ldSt]; split <;> rfl
  case trM => left; split <;> rfl
  case tr => left; dsimp only [trSt]; split <;> rfl
  case trC => left; dsimp only [scC]; split <;> rfl
  case ins => left; split <;> rfl
  case ck => left; simp
  case cAck => left; simp
  case res => left; dsimp only; split <;> simp
  all_goals exact .inl rfl

/-- Mark bits are cleared only at H1. -/
theorem step_mark {s s' : St} {l : Lbl} (hst : Step C D s l s') {y : Nat} (hy : s.mark y) :
    s'.mark y ∨ s.cp = .done := by
  cases hst
  case h1 hc _ _ => exact .inr hc
  case ld => left; dsimp only [ldSt]; split <;> exact hy
  case trM => left; split <;> exact hy
  case tr => left; dsimp only [trSt]; split <;> simp_all [upd]
  case trC => left; dsimp only [scC]; split <;> exact hy
  case trE => left; simp only [upd]; split <;> simp_all
  case ins => left; split <;> exact hy
  case ck => left; simpa using hy
  case cAck => left; simpa using hy
  case res => left; dsimp only; split <;> simpa using hy
  case al => left; simp only [alSt]; split <;> simp_all [upd]
  case sp => left; simp only [spSt, alSt]; split <;> simp_all [upd]
  case cpy => left; simp_all [upd]
  all_goals exact .inl hy

/-- A thread's acknowledgement in the final round is set only at a safe point. -/
theorem step_rack {s s' : St} {l : Lbl} (hst : Step C D s l s') {t : Nat} (h : s'.rack t) :
    s.rack t ∨ s.parked t ∨ (s.pc t false = .idle ∧ s.pc t true = .idle) := by
  cases hst
  case rS => simp at h
  case rA5 u _ _ _ hu =>
    by_cases htu : t = u
    · subst htu; exact .inr hu
    · simp only [upd_ne _ _ htu] at h; exact .inl h
  case rA0 u _ _ _ hu =>
    by_cases htu : t = u
    · subst htu; exact .inr hu
    · simp only [upd_ne _ _ htu] at h; exact .inl h
  case ld => left; dsimp only [ldSt] at h; split at h <;> exact h
  case trM => left; split at h <;> exact h
  case tr => left; dsimp only [trSt] at h; split at h <;> exact h
  case trC => left; dsimp only [scC] at h; split at h <;> exact h
  case ins => left; split at h <;> exact h
  case ck => left; simpa using h
  case cAck => left; simpa using h
  case res => left; dsimp only at h; split at h <;> simpa using h
  all_goals exact .inl h

/-- The final round reaches stage 2 only from stage 1. -/
theorem step_rstage2 {s s' : St} {l : Lbl} (hst : Step C D s l s') (h : s'.rstage = 2) :
    s.rstage = 2 ∨ s.rstage = 1 := by
  cases hst
  case rS => simp at h
  case rX => simp at h
  case rQ5 _ h1 _ _ _ => exact .inr h1
  case rQ0 _ h1 _ _ _ _ => exact .inr h1
  case rE5 => simp at h
  case rE0 => simp at h
  case h1 => simp at h
  case ld => left; dsimp only [ldSt] at h; split at h <;> exact h
  case trM => left; split at h <;> exact h
  case tr => left; dsimp only [trSt] at h; split at h <;> exact h
  case trC => left; dsimp only [scC] at h; split at h <;> exact h
  case ins => left; split at h <;> exact h
  case ck => left; simpa using h
  case cAck => left; simpa using h
  case res => left; dsimp only at h; split at h <;> simpa using h
  all_goals exact .inl h

/-- Who writes a field: a mutator through its label, or memory that is not live (allocation,
copy destinations), or the collector's scan (trace phase, or the object under scan). -/
theorem step_fld {s s' : St} {l : Lbl} (hst : Step C D s l s') {y : Nat}
    (h : s'.fld y ≠ s.fld y) : l.mu y ∨ ¬ s.live y ∨ s.cp = .trace ∨ s.sc = some y := by
  cases hst
  case st t hh i f j a e o _ _ _ _ _ =>
    by_cases hya : y = a
    · exact .inl hya
    · exact absurd (by simp [upd_ne _ _ hya]) h
  case hl t hh a f j sr v w _ =>
    by_cases hya : y = a
    · exact .inl hya
    · exfalso; apply h; simp only [hlSt]; split <;> simp [upd_ne _ _ hya]
  case al t j b _ _ hav _ =>
    by_cases hyb : y = b
    · subst hyb; exact .inr (.inl hav.1)
    · exact absurd (by simp [alSt, upd_ne _ _ hyb]) h
  case sp t u c j A arg _ _ _ _ _ _ hav _ =>
    by_cases hyb : y = C.tid u
    · subst hyb; exact .inr (.inl hav.1)
    · exact absurd (by simp [spSt, alSt, upd_ne _ _ hyb]) h
  case cpy x b _ _ _ _ _ hav _ =>
    by_cases hyb : y = b
    · subst hyb; exact .inr (.inl hav.1)
    · exact absurd (by simp [upd_ne _ _ hyb]) h
  case pkP t k e o _ _ _ _ =>
    by_cases hyb : y = C.tid t
    · exact .inl hyb
    · exact absurd (by simp [pkPSt, upd_ne _ _ hyb]) h
  case tr x hc _ _ _ => exact .inr (.inr (.inl hc))
  case trC x f v _ hsc _ =>
    by_cases hyx : y = x
    · subst hyx; exact .inr (.inr (.inr hsc))
    · exfalso; apply h; dsimp only [scC]; split <;> simp [upd_ne _ _ hyx]
  case ld => exfalso; apply h; dsimp only [ldSt]; split <;> rfl
  case trM => exfalso; apply h; split <;> rfl
  case ins => exfalso; apply h; split <;> rfl
  case ck => exfalso; apply h; simp
  case cAck => exfalso; apply h; simp
  case res => exfalso; apply h; dsimp only; split <;> simp
  all_goals exact absurd rfl h

/-- **Frozen**: in the copy phase, no step changes the fields of an untouched, marked object of
the evacuation set. -/
theorem frozen (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hR : Reach C D s) (hst : Step C D s l s') {x : Nat} (hcp : s.cp = .copy)
    (hev : s.ev (C.reg x)) (hm : s.mark x) (hu : s.rs x = .untouched) : s'.fld x = s.fld x := by
  apply Classical.byContradiction; intro hne
  obtain ⟨E, I⟩ := Inv.ofReach hf4 hf5 hR
  rcases step_fld hst hne with hmu | hnl | htr | hsc
  · have := (T1 hf4 hf5 hR hst hmu).2.2 (.inl hcp) hev
    rw [hu] at this; cases this
  · exact hnl ((I.markL x hm).resolve_right (fun h => h.2 hev))
  · rw [hcp] at htr; cases htr
  · have := ((ScanInv.ofReach hf4 hf5 hR).scan x hsc).1
    rw [hcp] at this; cases this

/-- Young regions are set only by allocation, outside the evacuation set. -/
theorem step_young {s s' : St} {l : Lbl} (hst : Step C D s l s') {r : Nat} (h : s'.young r) :
    s.young r ∨ ¬ s.ev r := by
  cases hst
  case al t j b _ _ hav _ =>
    simp only [alSt, upd] at h; split at h
    · rename_i he; subst he; exact .inr hav.2
    · exact .inl h
  case sp t u c j A arg _ _ _ _ _ _ hav _ =>
    simp only [spSt, alSt, upd] at h; split at h
    · rename_i he; subst he; exact .inr hav.2
    · exact .inl h
  case h1 => simp at h
  case ld => left; dsimp only [ldSt] at h; split at h <;> exact h
  case trM => left; split at h <;> exact h
  case tr => left; dsimp only [trSt] at h; split at h <;> exact h
  case trC => left; dsimp only [scC] at h; split at h <;> exact h
  case ins => left; split at h <;> exact h
  case ck => left; simpa using h
  case cAck => left; simpa using h
  case res => left; dsimp only at h; split at h <;> simpa using h
  all_goals exact .inl h

/-- The evacuation set changes only at choose, which keeps the young regions out of it. -/
theorem step_ev2 {s s' : St} {l : Lbl} (hst : Step C D s l s') :
    s'.ev = s.ev ∨ ((∀ r, s'.ev r → ¬ s.young r) ∧ s'.young = s.young) := by
  cases hst
  case ch E _ hE _ => exact .inr ⟨hE, rfl⟩
  case ld => left; dsimp only [ldSt]; split <;> rfl
  case trM => left; split <;> rfl
  case tr => left; dsimp only [trSt]; split <;> rfl
  case trC => left; dsimp only [scC]; split <;> rfl
  case ins => left; split <;> rfl
  case ck => left; simp
  case cAck => left; simp
  case res => left; dsimp only; split <;> simp
  all_goals exact .inl rfl

/-- No young region enters the evacuation set by a step (the step form of `young_ev`). -/
theorem young_ev_step {s s' : St} {l : Lbl} (ih : ∀ r, s.ev r → ¬ s.young r)
    (hst : Step C D s l s') : ∀ r, s'.ev r → ¬ s'.young r := by
  intro r hev hy
  rcases step_ev2 hst with he | ⟨he, hy'⟩
  · rw [he] at hev
    rcases step_young hst hy with h | h
    · exact ih r hev h
    · exact h hev
  · rw [hy'] at hy; exact he r hev hy

/-- No young region is in the evacuation set. -/
theorem young_ev {s : St} (h : Reach C D s) : ∀ r, s.ev r → ¬ s.young r := by
  induction h with
  | init => intro r hr; simp [Binman.init] at hr
  | step _ hst ih => exact young_ev_step ih hst

end Binman
