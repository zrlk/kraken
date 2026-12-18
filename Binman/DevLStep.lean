import Binman.DevLInv

/-! # The third device model: every step keeps the invariant -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {Y : DLCfg}

namespace DLInv

variable {s : LSt}

theorem cyc_mono {e e' : Nat} (h : e ≤ e') : cyc e ≤ cyc e' := by simp only [cyc]; omega

/-- A heap step (premise H: no flip or park with a leaf in flight). -/
theorem base (J : DLInv C Y s) {l : Lbl} {h' : St} (I : Inv C s.h) (I' : Inv C h')
    (hs : Step C D s.h l h')
    (hp : ∀ t, (h'.seen t ≠ s.h.seen t ∨ h'.parked t ≠ s.h.parked t) → s.lk t = LK.idle) :
    DLInv C Y { s with h := h', dmark := flipL s h' } := by
  have hsame : ∀ t, s.lk t ≠ LK.idle → h'.seen t = s.h.seen t := fun t hk =>
    Classical.byContradiction fun hne => hk (hp t (.inl hne))
  have hlkt : ∀ t c, LkCo s.lk t c → s.lk t ≠ LK.idle := by
    rintro t c (⟨_, _, h⟩ | ⟨_, h⟩) hi <;> rw [hi] at h <;> cases h
  have hlkn : ∀ t c, LkCo s.lk t c → t < C.nt := fun t c hc => by
    cases ho : s.own (.lf t) with
    | none => exact absurd ((J.lkI t).mpr ho) (hlkt t c hc)
    | some x => exact J.thr (.lf t) x.1 x.2 ho
  have hmk' : isMark h'.ep → ∀ t a, t < C.nt → h'.seen t = h'.ep → FHo s.own t a →
      flipL s h' a := by
    intro hm t a ht hse hfh
    by_cases hsn : h'.seen t = s.h.seen t
    · rcases hs.ep_cases with he | ⟨he, ⟨hcp, _⟩ | ⟨hcp, _⟩⟩
      · left
        exact ⟨J.mkd (he ▸ hm) t a ht (by rw [← hsn, hse, he]) hfh, fun h => h.1 he⟩
      · have := I.ep.seen_le t; omega
      · have h1 : isMark s.h.ep := I.ep.parity.mp (.inr (.inr (.inr hcp)))
        rw [he] at hm; simp only [isMark] at h1 hm; omega
    · have hk : s.lk t = LK.idle := hp t (.inl hsn)
      obtain ⟨p, g, hpt, h⟩ := hfh
      exact .inr ⟨hm, p, g, by rw [hpt]; exact hsn, by rw [hpt]; exact hse, h⟩
  have hep : s.h.ep ≤ h'.ep := by rcases hs.ep_cases with he | ⟨he, _⟩ <;> omega
  refine ⟨J.live, J.hold, J.uniq, J.thr, J.bsl, J.bst, J.lkI, J.lkL, J.lkT, ?_, hmk', ?_,
    fun a => Nat.le_trans (J.stle a) (cyc_mono hep), J.map, J.poolm, J.nodup, J.plen, J.qv⟩
  · intro t c hc
    have hc0 := J.cy t c hc
    have hse := hsame t (hlkt t c hc)
    show c = cyc h'.ep ∨ (c + 1 = cyc h'.ep ∧ h'.seen t < h'.ep ∧ isMark h'.ep)
    rw [hse]
    rcases hs.ep_cases with he | ⟨he, ⟨hcp, _⟩ | ⟨hcp, _⟩⟩
    · rw [he]; exact hc0
    · have hnm : ¬ isMark s.h.ep := fun hm => by
        rcases I.ep.parity.mpr hm with h | h | h | h <;> rw [hcp] at h <;> cases h
      have hc1 : c = cyc s.h.ep := hc0.resolve_right fun h => hnm h.2.2
      right
      rw [he]
      refine ⟨by rw [hc1, cyc_even hnm], by have := I.ep.seen_le t; omega, ?_⟩
      simp only [isMark] at hnm ⊢; omega
    · have hm : isMark s.h.ep := I.ep.parity.mp (.inr (.inr (.inr hcp)))
      have hfl := (I.ep.flipped (.inr hcp) t (hlkn t c hc)).1
      have hc1 : c = cyc s.h.ep := hc0.resolve_right fun h => by omega
      left; rw [he, cyc_odd hm]; exact hc1
  · intro hpm t a hfh
    by_cases hp0 : postMark s.h
    · have h0 := J.post hp0 t a hfh
      rcases hs.ep_cases with he | ⟨he, ⟨_, hcp'⟩ | ⟨hcp, _⟩⟩
      · rcases h0 with h0 | h0
        · exact .inl (.inl ⟨h0, fun h => h.1 he⟩)
        · exact .inr (by show s.stamp a = cyc h'.ep; rw [he]; exact h0)
      · simp [postMark, hcp'] at hpm
      · have hm : isMark s.h.ep := I.ep.parity.mp (.inr (.inr (.inr hcp)))
        have hnm : ¬ isMark h'.ep := by rw [he]; simp only [isMark] at hm ⊢; omega
        rcases h0 with h0 | h0
        · exact .inl (.inl ⟨h0, fun h => hnm h.2⟩)
        · exact .inr (by show s.stamp a = cyc h'.ep; rw [he, cyc_odd hm]; exact h0)
    · have hcp := hs.enterPost hpm hp0
      have hm : isMark h'.ep := I'.ep.parity.mp (.inr (.inr (.inl hcp)))
      obtain ⟨p, g, hpt, h⟩ := hfh
      have ht : t < C.nt := hpt ▸ J.thr p a g h
      exact .inl (hmk' hm t a ht (I'.ep.flipped (.inl hcp) t ht).1 ⟨p, g, hpt, h⟩)

/-- Creation, from fresh memory or from the pool. -/
theorem dnew (J : DLInv C Y s) {t j a : Nat} (hc : s.h.ctxOK C t false)
    (hb : s.bs a = BL.dead ∨ s.bs a = BL.pool) :
    DLInv C Y { s with dlive := upd s.dlive a True
                       bs := upd s.bs a BL.free
                       mapped := upd s.mapped a False
                       stamp := upd s.stamp a (cyc s.h.ep)
                       gen := upd s.gen a (s.gen a + 1)
                       dmark := if isMark s.h.ep then upd s.dmark a True else s.dmark
                       own := upd s.own (.sl t j) (some (a, s.gen a + 1))
                       dat := upd s.dat a (fun _ => 0)
                       pool := s.pool.erase a } := by
  have hna : ∀ p b g, s.own p = some (b, g) → b ≠ a := fun p b g h e => by
    subst e; rcases J.held_bs h with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1] at h2 <;>
      cases h2
  have hown : ∀ p b g, upd s.own (.sl t j) (some (a, s.gen a + 1)) p = some (b, g) →
      (p = .sl t j ∧ b = a ∧ g = s.gen a + 1) ∨ (p ≠ .sl t j ∧ s.own p = some (b, g)) := by
    intro p b g h
    by_cases hp : p = .sl t j
    · subst hp; simp at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · simp [upd, hp] at h; exact .inr ⟨hp, h⟩
  have hdm : ∀ b, s.dmark b → (if isMark s.h.ep then upd s.dmark a True else s.dmark) b := by
    intro b hb; split
    · by_cases e : b = a
      · subst e; simp
      · simp [upd, e, hb]
    · exact hb
  have hfh : ∀ t' b, FHo (upd s.own (.sl t j) (some (a, s.gen a + 1))) t' b →
      b = a ∨ FHo s.own t' b := by
    rintro t' b ⟨p, g, hpt, h⟩
    rcases hown p b g h with ⟨_, e, _⟩ | ⟨_, h⟩
    · exact .inl e
    · exact .inr ⟨p, g, hpt, h⟩
  have hnot : a ∉ s.pool.erase a := fun h => ((J.nodup.mem_erase_iff).mp h).1 rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, J.cy, ?_, ?_, ?_, ?_, ?_, J.nodup.erase a,
    Nat.le_trans List.length_erase_le J.plen, ?_⟩
  · intro b
    by_cases e : b = a
    · subst e; simp [upd]
    · simp [upd, e]; exact J.live b
  · intro p b g h
    rcases hown p b g h with ⟨_, rfl, rfl⟩ | ⟨_, h⟩
    · simp [upd]
    · simp [upd, hna p b g h]; exact J.hold p b g h
  · intro p q b g g' h h'
    rcases hown p b g h with ⟨rfl, rfl, _⟩ | ⟨hp, h⟩ <;>
      rcases hown q b g' h' with ⟨rfl, e, _⟩ | ⟨hq, h'⟩
    · rfl
    · exact absurd rfl (hna q _ _ h')
    · exact absurd e (hna p _ _ h)
    · exact J.uniq p q b g g' h h'
  · intro p b g h
    rcases hown p b g h with ⟨rfl, _, _⟩ | ⟨_, h⟩
    · exact hc.1.1
    · exact J.thr p b g h
  · intro t' i b g h
    rcases hown (.sl t' i) b g h with ⟨_, rfl, _⟩ | ⟨_, h⟩
    · simp [upd]
    · simp [upd, hna _ _ _ h]; exact J.bsl t' i b g h
  · intro t' n b g h
    rcases hown (.tk t' n) b g h with ⟨e, _, _⟩ | ⟨_, h⟩
    · cases e
    · simp [upd, hna _ _ _ h]; exact J.bst t' n b g h
  · intro t'; simp only [upd]; simpa using J.lkI t'
  · intro t' c lst n b g hk h
    rcases hown (.lf t') b g h with ⟨e, _, _⟩ | ⟨_, h⟩
    · cases e
    · simp [upd, hna _ _ _ h]; exact J.lkL t' c lst n b g hk h
  · intro t' c j' b g hk h
    rcases hown (.lf t') b g h with ⟨e, _, _⟩ | ⟨_, h⟩
    · cases e
    · simp [upd, hna _ _ _ h]; exact J.lkT t' c j' b g hk h
  · intro hm t' b ht hse h
    rcases hfh t' b h with rfl | h
    · simp [hm]
    · exact hdm b (J.mkd hm t' b ht hse h)
  · intro hpm t' b h
    rcases hfh t' b h with rfl | h
    · right; simp
    · have hb : b ≠ a := by obtain ⟨p, g, _, h⟩ := h; exact hna _ _ _ h
      rcases J.post hpm t' b h with h1 | h1
      · exact .inl (hdm b h1)
      · right; simp [upd, hb]; exact h1
  · intro b
    by_cases e : b = a
    · subst e; simp
    · simp [upd, e]; exact J.stle b
  · intro b hmb
    by_cases e : b = a
    · subst e; simp [upd] at hmb
    · simp [upd, e] at hmb ⊢; exact J.map b hmb
  · intro b
    by_cases e : b = a
    · subst e; simp [upd, hnot]
    · simp [upd, e, List.mem_erase_of_ne e]; exact J.poolm b
  · intro b hq
    by_cases e : b = a
    · subst e; simp [upd] at hq
    · simp [upd, e] at hq; exact J.qv b hq

theorem ho_mvO {o : Pos → Option (Nat × Nat)} {p q : Pos} (hpq : p.thr = q.thr) :
    ∀ r x, mvO o p q r = some x → ∃ r', r'.thr = r.thr ∧ o r' = some x := by
  intro r x h
  rcases mvO_some h with ⟨e, h0⟩ | ⟨_, _, h0⟩
  · subst e; exact ⟨p, hpq, h0⟩
  · exact ⟨r, rfl, h0⟩

theorem ho_none {o : Pos → Option (Nat × Nat)} {p : Pos} :
    ∀ r x, upd o p none r = some x → ∃ r', r'.thr = r.thr ∧ o r' = some x := by
  intro r x h
  by_cases e : r = p
  · subst e; simp at h
  · simp [upd, e] at h; exact ⟨r, rfl, h⟩

/-- A move between two device slots. -/
theorem dmv (J : DLInv C Y s) {t i j : Nat} :
    DLInv C Y { s with own := mvO s.own (.sl t i) (.sl t j) } := by
  have hlf : ∀ u, mvO s.own (.sl t i) (.sl t j) (.lf u) = s.own (.lf u) := fun u => by
    simp [mvO_apply]
  have := J.ownStep (o := mvO s.own (.sl t i) (.sl t j)) (lk := s.lk) (ho_mvO rfl)
    (uniq_mvO J.uniq)
    (fun t' i' b g h => by
      rcases mvO_some h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact J.bsl _ _ _ _ h)
    (fun t' n b g h => by
      rcases mvO_some h with ⟨e, _⟩ | ⟨_, _, h⟩
      · cases e
      · exact J.bst _ _ _ _ h)
    (fun u => by rw [hlf]; exact J.lkI u)
    (fun u c lst n b g hk h => by rw [hlf] at h; exact J.lkL u c lst n b g hk h)
    (fun u c j' b g hk h => by rw [hlf] at h; exact J.lkT u c j' b g hk h) J.cy
  exact this

/-- Dropping a device slot or a token. -/
theorem drop (J : DLInv C Y s) {p : Pos} (hp : ∀ u, p ≠ .lf u) :
    DLInv C Y { s with own := upd s.own p none } := by
  have hlf : ∀ u, upd s.own p none (.lf u) = s.own (.lf u) := fun u => by
    have : (Pos.lf u) ≠ p := fun h => hp u h.symm
    simp [upd, this]
  have := J.ownStep (o := upd s.own p none) (lk := s.lk) ho_none (uniq_none J.uniq)
    (fun t' i' b g h => J.bsl _ _ _ _ (upd_none_some h).2)
    (fun t' n b g h => J.bst _ _ _ _ (upd_none_some h).2)
    (fun u => by rw [hlf]; exact J.lkI u)
    (fun u c lst n b g hk h => by rw [hlf] at h; exact J.lkL u c lst n b g hk h)
    (fun u c j' b g hk h => by rw [hlf] at h; exact J.lkT u c j' b g hk h) J.cy
  exact this

theorem lkco_upd {lk : Nat → LK} {t u c : Nat} {x : LK} (h : LkCo (upd lk t x) u c) :
    (u = t ∧ LkCo (fun _ => x) u c) ∨ (u ≠ t ∧ LkCo lk u c) := by
  by_cases e : u = t
  · subst e
    left; refine ⟨rfl, ?_⟩
    rcases h with ⟨lst, n, hk⟩ | ⟨j, hk⟩ <;> simp [upd] at hk
    · exact .inl ⟨lst, n, hk⟩
    · exact .inr ⟨j, hk⟩
  · right; refine ⟨e, ?_⟩
    rcases h with ⟨lst, n, hk⟩ | ⟨j, hk⟩ <;> simp [upd, e] at hk
    · exact .inl ⟨lst, n, hk⟩
    · exact .inr ⟨j, hk⟩

/-- The load of a lend leaf. -/
theorem lend1 (J : DLInv C Y s) {t i n a g : Nat} (hk0 : s.lk t = LK.idle)
    (ho : s.own (.sl t i) = some (a, g)) (hb : s.bs a = BL.free) :
    DLInv C Y { s with own := mvO s.own (.sl t i) (.lf t)
                       lk := upd s.lk t (LK.lend (cyc s.h.ep) (s.stamp a) n) } := by
  have hlf0 : s.own (.lf t) = none := (J.lkI t).mp hk0
  refine J.ownStep (ho_mvO rfl) (uniq_mvO J.uniq) ?_ ?_ ?_ ?_ ?_ ?_
  · intro t' i' b g' h
    rcases mvO_some h with ⟨e, _⟩ | ⟨_, _, h⟩
    · cases e
    · exact J.bsl _ _ _ _ h
  · intro t' n' b g' h
    rcases mvO_some h with ⟨e, _⟩ | ⟨_, _, h⟩
    · cases e
    · exact J.bst _ _ _ _ h
  · intro u
    by_cases e : u = t
    · subst e; simp [upd, mvO_apply, ho]
    · have : mvO s.own (.sl t i) (.lf t) (.lf u) = s.own (.lf u) := by simp [mvO_apply, e]
      simp only [upd, e, if_false]; rw [this]; exact J.lkI u
  · intro u c lst n' b g' hk h
    rcases mvO_some h with ⟨e, h0⟩ | ⟨_, _, h⟩
    · cases e; rw [ho] at h0; cases h0; exact hb
    · by_cases e : u = t
      · subst e; contradiction
      · simp [upd, e] at hk; exact J.lkL u c lst n' b g' hk h
  · intro u c j b g' hk h
    by_cases e : u = t
    · subst e; simp [upd] at hk
    · simp [upd, e] at hk
      rcases mvO_some h with ⟨e', _⟩ | ⟨_, _, h⟩
      · cases e'; exact absurd rfl e
      · exact J.lkT u c j b g' hk h
  · intro u c hc
    rcases lkco_upd hc with ⟨rfl, hc⟩ | ⟨_, hc⟩
    · rcases hc with ⟨lst, n', hk⟩ | ⟨j, hk⟩ <;> simp at hk
      exact .inl hk.1.symm
    · exact J.cy u c hc

/-- The load of a take-back leaf. -/
theorem take1 (J : DLInv C Y s) {t n j a g : Nat} (hk0 : s.lk t = LK.idle)
    (ho : s.own (.tk t n) = some (a, g)) :
    DLInv C Y { s with own := mvO s.own (.tk t n) (.lf t)
                       lk := upd s.lk t (LK.take (cyc s.h.ep) j) } := by
  have hlf0 : s.own (.lf t) = none := (J.lkI t).mp hk0
  refine J.ownStep (ho_mvO rfl) (uniq_mvO J.uniq) ?_ ?_ ?_ ?_ ?_ ?_
  · intro t' i' b g' h
    rcases mvO_some h with ⟨e, _⟩ | ⟨_, _, h⟩
    · cases e
    · exact J.bsl _ _ _ _ h
  · intro t' n' b g' h
    rcases mvO_some h with ⟨e, _⟩ | ⟨_, _, h⟩
    · cases e
    · exact J.bst _ _ _ _ h
  · intro u
    by_cases e : u = t
    · subst e; simp [upd, mvO_apply, ho]
    · have : mvO s.own (.tk t n) (.lf t) (.lf u) = s.own (.lf u) := by simp [mvO_apply, e]
      simp only [upd, e, if_false]; rw [this]; exact J.lkI u
  · intro u c lst n' b g' hk h
    by_cases e : u = t
    · subst e; simp [upd] at hk
    · simp [upd, e] at hk
      rcases mvO_some h with ⟨e', _⟩ | ⟨_, _, h⟩
      · cases e'; exact absurd rfl e
      · exact J.lkL u c lst n' b g' hk h
  · intro u c j' b g' hk h
    rcases mvO_some h with ⟨e, h0⟩ | ⟨_, _, h⟩
    · cases e; rw [ho] at h0; cases h0; exact J.bst t n _ _ ho
    · by_cases e : u = t
      · subst e; contradiction
      · simp [upd, e] at hk; exact J.lkT u c j' b g' hk h
  · intro u c hc
    rcases lkco_upd hc with ⟨rfl, hc⟩ | ⟨_, hc⟩
    · rcases hc with ⟨lst, n', hk⟩ | ⟨j', hk⟩ <;> simp at hk
      exact .inl hk.1.symm
    · exact J.cy u c hc

/-- The store of a lend leaf. -/
theorem lend2 (J : DLInv C Y s) (I : Inv C s.h) {t c lst n a g : Nat}
    (hk0 : s.lk t = .lend c lst n) (ho : s.own (.lf t) = some (a, g)) :
    DLInv C Y { s with bs := upd s.bs a BL.lent
                       stamp := upd s.stamp a c
                       mapped := upd s.mapped a True
                       own := mvO s.own (.lf t) (.tk t n)
                       lk := upd s.lk t LK.idle } := by
  have hbf : s.bs a = BL.free := J.lkL t c lst n a g hk0 ho
  have only : ∀ p b g', s.own p = some (b, g') → p ≠ .lf t → b ≠ a := fun p b g' h hp e => by
    subst e; exact hp (J.uniq _ _ _ _ _ h ho)
  have hfh : ∀ t' b, FHo (mvO s.own (.lf t) (.tk t n)) t' b → FHo s.own t' b := by
    rintro t' b ⟨p, g', hpt, h⟩
    obtain ⟨q, hq, h'⟩ := ho_mvO (o := s.own) (p := .lf t) (q := .tk t n) rfl p _ h
    exact ⟨q, g', hq.trans hpt, h'⟩
  have hnt : t < C.nt := J.thr _ _ _ ho
  have hcy := J.cy t c (.inl ⟨lst, n, hk0⟩)
  have hnp : a ∉ s.pool := fun h => by rw [← J.poolm] at h; rw [hbf] at h; cases h
  refine ⟨?_, ?_, uniq_mvO J.uniq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, J.nodup,
    J.plen, ?_⟩
  all_goals try dsimp only
  · intro b
    by_cases e : b = a
    · subst e; simp [upd]; rw [J.live]; simp [hbf]
    · simp [upd, e]; exact J.live b
  · intro p b g' h
    rcases mvO_some (o := s.own) (p := .lf t) (q := .tk t n) h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact J.hold _ _ _ h
  · intro p b g' h
    obtain ⟨q, hq, h'⟩ := ho_mvO (o := s.own) (p := .lf t) (q := .tk t n) rfl p _ h; rw [← hq]; exact J.thr q b g' h'
  · intro t' i' b g' h
    rcases mvO_some (o := s.own) (p := .lf t) (q := .tk t n) h with ⟨e, _⟩ | ⟨_, hp, h⟩
    · cases e
    · simp [upd, only _ _ _ h hp]; exact J.bsl _ _ _ _ h
  · intro t' n' b g' h
    rcases mvO_some (o := s.own) (p := .lf t) (q := .tk t n) h with ⟨_, h0⟩ | ⟨_, hp, h⟩
    · rw [ho] at h0; cases h0; simp [upd]
    · simp [upd, only _ _ _ h hp]; exact J.bst _ _ _ _ h
  · intro u
    by_cases e : u = t
    · subst e; simp [upd, mvO_apply]
    · have : mvO s.own (.lf t) (.tk t n) (.lf u) = s.own (.lf u) := by simp [mvO_apply, e]
      simp only [upd, e, if_false]; rw [this]; exact J.lkI u
  · intro u c' lst' n' b g' hk h
    by_cases e : u = t
    · subst e; simp [upd] at hk
    · simp [upd, e] at hk
      rcases mvO_some (o := s.own) (p := .lf t) (q := .tk t n) h with ⟨e', _⟩ | ⟨_, hp, h⟩
      · cases e'
      · simp [upd, only _ _ _ h hp]; exact J.lkL u c' lst' n' b g' hk h
  · intro u c' j b g' hk h
    by_cases e : u = t
    · subst e; simp [upd] at hk
    · simp [upd, e] at hk
      rcases mvO_some (o := s.own) (p := .lf t) (q := .tk t n) h with ⟨e', _⟩ | ⟨_, hp, h⟩
      · cases e'
      · simp [upd, only _ _ _ h hp]; exact J.lkT u c' j b g' hk h
  · intro u c' hc
    rcases lkco_upd hc with ⟨rfl, hc⟩ | ⟨_, hc⟩
    · rcases hc with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> simp at hk
    · exact J.cy u c' hc
  · intro hm t' b ht hse h; exact J.mkd hm t' b ht hse (hfh t' b h)
  · intro hpm t' b h
    by_cases e : b = a
    · subst e
      rcases hcy with h1 | ⟨_, hlt, hm⟩
      · right; simp [upd, h1]
      · exfalso
        have hcp : s.h.cp = .ended ∨ s.h.cp = .chosen := by
          rcases I.ep.parity.mpr hm with h | h | h | h <;>
            rcases hpm with h' | h' | h' | h' | h' <;> rw [h'] at h <;> cases h
          · exact .inl h'
          · exact .inr h'
        have := (I.ep.flipped hcp t hnt).1; omega
    · rcases J.post hpm t' b (hfh t' b h) with h1 | h1
      · exact .inl h1
      · right; simp [upd, e]; exact h1
  · intro b
    by_cases e : b = a
    · subst e; simp [upd]; rcases hcy with h1 | ⟨h1, _⟩ <;> omega
    · simp [upd, e]; exact J.stle b
  · intro b _
    by_cases e : b = a
    · subst e; simp [upd]
    · simp [upd, e] at *; exact J.map b (by assumption)
  · intro b
    by_cases e : b = a
    · subst e; simp [upd, hnp]
    · simp [upd, e]; exact J.poolm b
  · intro b hq
    by_cases e : b = a
    · subst e; simp [upd] at hq
    · simp [upd, e] at hq; exact J.qv b hq

/-- The store of a take-back leaf. -/
theorem take2 (J : DLInv C Y s) {t c j a g : Nat}
    (hk0 : s.lk t = .take c j) (ho : s.own (.lf t) = some (a, g)) :
    DLInv C Y { s with bs := upd s.bs a BL.free
                       stamp := upd s.stamp a c
                       mapped := upd s.mapped a (Y.vouched a = true)
                       dmark := if isMark s.h.ep then upd s.dmark a True else s.dmark
                       own := mvO s.own (.lf t) (.sl t j)
                       lk := upd s.lk t LK.idle } := by
  have hbl : s.bs a = BL.lent := J.lkT t c j a g hk0 ho
  have only : ∀ p b g', s.own p = some (b, g') → p ≠ .lf t → b ≠ a := fun p b g' h hp e => by
    subst e; exact hp (J.uniq _ _ _ _ _ h ho)
  have hfh : ∀ t' b, FHo (mvO s.own (.lf t) (.sl t j)) t' b → FHo s.own t' b := by
    rintro t' b ⟨p, g', hpt, h⟩
    obtain ⟨q, hq, h'⟩ := ho_mvO (o := s.own) (p := .lf t) (q := .sl t j) rfl p _ h
    exact ⟨q, g', hq.trans hpt, h'⟩
  have hdm : ∀ b, s.dmark b → (if isMark s.h.ep then upd s.dmark a True else s.dmark) b := by
    intro b hb; split
    · by_cases e : b = a
      · subst e; simp
      · simp [upd, e, hb]
    · exact hb
  have hcy := J.cy t c (.inr ⟨j, hk0⟩)
  have hnp : a ∉ s.pool := fun h => by rw [← J.poolm] at h; rw [hbl] at h; cases h
  refine ⟨?_, ?_, uniq_mvO J.uniq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, J.nodup,
    J.plen, ?_⟩
  all_goals try dsimp only
  · intro b
    by_cases e : b = a
    · subst e; simp [upd]; rw [J.live]; simp [hbl]
    · simp [upd, e]; exact J.live b
  · intro p b g' h
    rcases mvO_some (o := s.own) (p := .lf t) (q := .sl t j) h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact J.hold _ _ _ h
  · intro p b g' h
    obtain ⟨q, hq, h'⟩ := ho_mvO (o := s.own) (p := .lf t) (q := .sl t j) rfl p _ h; rw [← hq]; exact J.thr q b g' h'
  · intro t' i' b g' h
    rcases mvO_some (o := s.own) (p := .lf t) (q := .sl t j) h with ⟨_, h0⟩ | ⟨_, hp, h⟩
    · rw [ho] at h0; cases h0; simp [upd]
    · simp [upd, only _ _ _ h hp]; exact J.bsl _ _ _ _ h
  · intro t' n' b g' h
    rcases mvO_some (o := s.own) (p := .lf t) (q := .sl t j) h with ⟨e, _⟩ | ⟨_, hp, h⟩
    · cases e
    · simp [upd, only _ _ _ h hp]; exact J.bst _ _ _ _ h
  · intro u
    by_cases e : u = t
    · subst e; simp [upd, mvO_apply]
    · have : mvO s.own (.lf t) (.sl t j) (.lf u) = s.own (.lf u) := by simp [mvO_apply, e]
      simp only [upd, e, if_false]; rw [this]; exact J.lkI u
  · intro u c' lst' n' b g' hk h
    by_cases e : u = t
    · subst e; simp [upd] at hk
    · simp [upd, e] at hk
      rcases mvO_some (o := s.own) (p := .lf t) (q := .sl t j) h with ⟨e', _⟩ | ⟨_, hp, h⟩
      · cases e'
      · simp [upd, only _ _ _ h hp]; exact J.lkL u c' lst' n' b g' hk h
  · intro u c' j' b g' hk h
    by_cases e : u = t
    · subst e; simp [upd] at hk
    · simp [upd, e] at hk
      rcases mvO_some (o := s.own) (p := .lf t) (q := .sl t j) h with ⟨e', _⟩ | ⟨_, hp, h⟩
      · cases e'
      · simp [upd, only _ _ _ h hp]; exact J.lkT u c' j' b g' hk h
  · intro u c' hc
    rcases lkco_upd hc with ⟨rfl, hc⟩ | ⟨_, hc⟩
    · rcases hc with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> simp at hk
    · exact J.cy u c' hc
  · intro hm t' b ht hse h
    by_cases e : b = a
    · subst e; simp [hm]
    · exact hdm b (J.mkd hm t' b ht hse (hfh t' b h))
  · intro hpm t' b h
    by_cases e : b = a
    · subst e
      rcases hcy with h1 | ⟨_, _, hm⟩
      · right; simp [upd, h1]
      · left; simp [hm]
    · rcases J.post hpm t' b (hfh t' b h) with h1 | h1
      · exact .inl (hdm b h1)
      · right; simp [upd, e]; exact h1
  · intro b
    by_cases e : b = a
    · subst e; simp [upd]; rcases hcy with h1 | ⟨h1, _⟩ <;> omega
    · simp [upd, e]; exact J.stle b
  · intro b hmb
    by_cases e : b = a
    · subst e; simp [upd] at hmb ⊢; exact hmb
    · simp [upd, e] at hmb ⊢; exact J.map b hmb
  · intro b
    by_cases e : b = a
    · subst e; simp [upd, hnp]
    · simp [upd, e]; exact J.poolm b
  · intro b hq
    by_cases e : b = a
    · subst e; simp [upd] at hq
    · simp [upd, e] at hq; exact J.qv b hq

/-- Steps that change the state of one unheld buffer only. -/
theorem bsOnly (J : DLInv C Y s) {a : Nat} (hu : ∀ p g, s.own p ≠ some (a, g))
    {bs' : Nat → BL} {dl' mp' : Nat → Prop} {pl : List Nat} {q : Nat}
    (hbs : ∀ b, b ≠ a → bs' b = s.bs b) (hlive : ∀ b, dl' b ↔ bs' b ≠ BL.dead)
    (hmap : ∀ b, mp' b →
      bs' b = BL.lent ∨ bs' b = BL.quar ∨ (bs' b = BL.free ∧ Y.vouched b = true))
    (hpm : ∀ b, bs' b = BL.pool ↔ b ∈ pl) (hnd : pl.Nodup) (hpl : pl.length ≤ Y.K)
    (hqv : ∀ b, bs' b = BL.quar → Y.vouched b = true) :
    DLInv C Y { s with bs := bs', dlive := dl', mapped := mp', pool := pl, nq := q } := by
  have hna : ∀ p b g, s.own p = some (b, g) → b ≠ a := fun p b g h e => by
    subst e; exact hu p g h
  refine ⟨hlive, J.hold, J.uniq, J.thr, fun t i b g h => ?_, fun t n b g h => ?_, J.lkI,
    fun t c lst n b g hk h => ?_, fun t c j b g hk h => ?_, J.cy, J.mkd, J.post, J.stle, hmap,
    hpm, hnd, hpl, hqv⟩
  · show bs' b = _; rw [hbs b (hna _ _ _ h)]; exact J.bsl t i b g h
  · show bs' b = _; rw [hbs b (hna _ _ _ h)]; exact J.bst t n b g h
  · show bs' b = _; rw [hbs b (hna _ _ _ h)]; exact J.lkL t c lst n b g hk h
  · show bs' b = _; rw [hbs b (hna _ _ _ h)]; exact J.lkT t c j b g hk h

/-- Reclaim (finalisation): quarantine, or back to the pool, or to the heap. -/
theorem drec (J : DLInv C Y s) {a : Nat} (he : Elig s a) :
    DLInv C Y (if s.bs a = BL.lent ∧ Y.vouched a = true then
                 { s with bs := upd s.bs a BL.quar
                          nq := s.nq + 1 }
               else relS Y s a) := by
  have hu := J.unheld he
  have hnp : a ∉ s.pool := fun h => by
    rw [← J.poolm] at h; rcases he.2.1 with h' | h' <;> rw [h'] at h <;> cases h
  have hne : ∀ b, b ≠ a → upd s.bs a BL.quar b = s.bs b := fun b e => by simp [upd, e]
  split
  · next hv =>
    refine J.bsOnly hu (fun b e => by simp [upd, e]) ?_ ?_ ?_ J.nodup J.plen ?_
    · intro b; by_cases e : b = a
      · subst e; simp [upd]; rw [J.live]; rw [hv.1]; simp
      · simp [upd, e]; exact J.live b
    · intro b hmb; by_cases e : b = a
      · subst e; simp [upd]
      · simp [upd, e]; exact J.map b hmb
    · intro b; by_cases e : b = a
      · subst e; simp [upd, hnp]
      · simp [upd, e]; exact J.poolm b
    · intro b hq; by_cases e : b = a
      · subst e; exact hv.2
      · simp [upd, e] at hq; exact J.qv b hq
  · unfold relS
    split
    · next hlt =>
      refine J.bsOnly hu (fun b e => by simp [upd, e]) ?_ ?_ ?_
        (List.nodup_cons.mpr ⟨hnp, J.nodup⟩) (by simp; omega) ?_
      · intro b; by_cases e : b = a
        · subst e; simp [upd]; rw [J.live]; rcases he.2.1 with h | h <;> rw [h] <;> simp
        · simp [upd, e]; exact J.live b
      · intro b hmb; by_cases e : b = a
        · subst e; simp [upd] at hmb
        · simp [upd, e] at hmb ⊢; exact J.map b hmb
      · intro b; by_cases e : b = a
        · subst e; simp [upd]
        · simp [upd, e]; exact J.poolm b
      · intro b hq; by_cases e : b = a
        · subst e; simp [upd] at hq
        · simp [upd, e] at hq; exact J.qv b hq
    · refine J.bsOnly hu (fun b e => by simp [upd, e]) ?_ ?_ ?_ J.nodup J.plen ?_
      · intro b; by_cases e : b = a
        · subst e; simp [upd]
        · simp [upd, e]; exact J.live b
      · intro b hmb; by_cases e : b = a
        · subst e; simp [upd] at hmb
        · simp [upd, e] at hmb ⊢; exact J.map b hmb
      · intro b; by_cases e : b = a
        · subst e; simp [upd, hnp]
        · simp [upd, e]; exact J.poolm b
      · intro b hq; by_cases e : b = a
        · subst e; simp [upd] at hq
        · simp [upd, e] at hq; exact J.qv b hq

/-- Shrink: a pooled buffer goes back to the heap. -/
theorem dshrink (J : DLInv C Y s) {a : Nat} (hp : s.bs a = BL.pool) :
    DLInv C Y { s with bs := upd s.bs a BL.dead
                       dlive := upd s.dlive a False
                       mapped := upd s.mapped a False
                       pool := s.pool.erase a } := by
  have hu : ∀ p g, s.own p ≠ some (a, g) := fun p g h => by
    rcases J.held_bs h with h' | h' <;> rw [h'] at hp <;> cases hp
  refine J.bsOnly (q := s.nq) hu (fun b e => by simp [upd, e]) ?_ ?_ ?_ (J.nodup.erase a)
    (Nat.le_trans List.length_erase_le J.plen) ?_
  · intro b; by_cases e : b = a
    · subst e; simp [upd]
    · simp [upd, e]; exact J.live b
  · intro b hmb; by_cases e : b = a
    · subst e; simp [upd] at hmb
    · simp [upd, e] at hmb ⊢; exact J.map b hmb
  · intro b; by_cases e : b = a
    · subst e; simp [upd]; exact fun h => ((J.nodup.mem_erase_iff).mp h).1 rfl
    · simp [upd, e, List.mem_erase_of_ne e]; exact J.poolm b
  · intro b hq; by_cases e : b = a
    · subst e; simp [upd] at hq
    · simp [upd, e] at hq; exact J.qv b hq

/-- Every step keeps the invariant. -/
theorem step {s s' : LSt} {l : Lbl} (J : DLInv C Y s) (I : Inv C s.h) (I' : Inv C s'.h)
    (hst : LStep C D Y s l s') : DLInv C Y s' := by
  cases hst with
  | base _ h' hs hp _ => exact J.base I I' hs hp
  | dnew t j a hc _ hb => exact J.dnew hc hb
  | dmv => exact J.dmv
  | ddrop => exact J.drop (fun _ h => by cases h)
  | tdrop => exact J.drop (fun _ h => by cases h)
  | dacc => exact ⟨J.live, J.hold, J.uniq, J.thr, J.bsl, J.bst, J.lkI, J.lkL, J.lkT, J.cy,
      J.mkd, J.post, J.stle, J.map, J.poolm, J.nodup, J.plen, J.qv⟩
  | lend1 t i n a g _ hk ho hb => exact J.lend1 hk ho hb
  | lend2 t c lst n a g hk ho => exact J.lend2 I hk ho
  | take1 t n j a g _ hk ho => exact J.take1 hk ho
  | take2 t c j a g hk ho => exact J.take2 hk ho
  | dwr => exact ⟨J.live, J.hold, J.uniq, J.thr, J.bsl, J.bst, J.lkI, J.lkL, J.lkT, J.cy,
      J.mkd, J.post, J.stle, J.map, J.poolm, J.nodup, J.plen, J.qv⟩
  | drec a he => exact J.drec he
  | dshrink a hp => exact J.dshrink hp

end DLInv

/-- The heap part of every step is a step of the cycle model, or unchanged. -/
theorem LStep.heap {s s' : LSt} {l : Lbl} (hst : LStep C D Y s l s') :
    s'.h = s.h ∨ Step C D s.h l s'.h := by
  cases hst with
  | base _ h' hs _ _ => exact .inr hs
  | drec a _ =>
    left; split
    · rfl
    · unfold relS; split <;> rfl
  | dnew => exact .inl rfl
  | dmv => exact .inl rfl
  | ddrop => exact .inl rfl
  | tdrop => exact .inl rfl
  | dacc => exact .inl rfl
  | lend1 => exact .inl rfl
  | lend2 => exact .inl rfl
  | take1 => exact .inl rfl
  | take2 => exact .inl rfl
  | dwr => exact .inl rfl
  | dshrink => exact .inl rfl

/-- Every reachable heap part is a reachable state of the cycle model. -/
theorem LReach.heap {s : LSt} (h : LReach C D Y s) : Reach C D s.h := by
  induction h with
  | init => exact Reach.init
  | step _ hst ih =>
    rcases hst.heap with he | hs
    · rw [he]; exact ih
    · exact Reach.step ih hs

/-- Every reachable state satisfies the invariant (fixes F4 and F5). -/
theorem DLInv.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : LSt}
    (h : LReach C D Y s) : DLInv C Y s := by
  induction h with
  | init => exact DLInv.ofInit
  | step hR hst ih =>
    exact DLInv.step ih (Inv.ofReach hf4 hf5 hR.heap)
      (Inv.ofReach hf4 hf5 (LReach.step hR hst).heap) hst

end Binman
