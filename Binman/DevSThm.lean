import Binman.DevS
import Binman.DevSStep
import Binman.DevInv

/-! # The second device model: invariant, DB1 to DB3, and T1 to T6 (premise H) -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {Y : SCfg}

theorem mvO_apply (o : Pos → Option (Nat × Nat)) (p q r : Pos) :
    mvO o p q r = if r = q then o p else if r = p then none else o r := by
  unfold mvO upd; by_cases h1 : r = q <;> by_cases h2 : r = p <;> simp [h1, h2]

theorem mvO_some {o : Pos → Option (Nat × Nat)} {p q r : Pos} {x : Nat × Nat}
    (h : mvO o p q r = some x) : (r = q ∧ o p = some x) ∨ (r ≠ q ∧ r ≠ p ∧ o r = some x) := by
  rw [mvO_apply] at h
  by_cases h1 : r = q
  · simp [h1] at h; exact .inl ⟨h1, h⟩
  · by_cases h2 : r = p
    · subst h2; simp [h1] at h
    · simp [h1, h2] at h; exact .inr ⟨h1, h2, h⟩

theorem upd_none_some {o : Pos → Option (Nat × Nat)} {p r : Pos} {x : Nat × Nat}
    (h : upd o p none r = some x) : r ≠ p ∧ o r = some x := by
  by_cases h1 : r = p
  · simp [h1] at h
  · simp [upd, h1] at h; exact ⟨h1, h⟩

/-- Uniqueness of holders is kept by a move. -/
theorem uniq_mvO {o : Pos → Option (Nat × Nat)} {p q : Pos}
    (hu : ∀ r r' a g g', o r = some (a, g) → o r' = some (a, g') → r = r') :
    ∀ r r' a g g', mvO o p q r = some (a, g) → mvO o p q r' = some (a, g') → r = r' := by
  intro r r' a g g' h h'
  rcases mvO_some h with ⟨e1, h1⟩ | ⟨n1, m1, h1⟩ <;>
    rcases mvO_some h' with ⟨e2, h2⟩ | ⟨n2, m2, h2⟩
  · rw [e1, e2]
  · exact absurd (hu _ _ _ _ _ h1 h2).symm m2
  · exact absurd (hu _ _ _ _ _ h1 h2) m1
  · exact hu _ _ _ _ _ h1 h2

theorem uniq_none {o : Pos → Option (Nat × Nat)} {p : Pos}
    (hu : ∀ r r' a g g', o r = some (a, g) → o r' = some (a, g') → r = r') :
    ∀ r r' a g g', upd o p none r = some (a, g) → upd o p none r' = some (a, g') → r = r' :=
  fun r r' a g g' h h' => hu _ _ _ _ _ (upd_none_some h).2 (upd_none_some h').2

/-- A thread holds a buffer that is free: in a device slot, or in a lend leaf. -/
def FH (s : SSt) (t a : Nat) : Prop :=
  (∃ i g, s.own (.sl t i) = some (a, g)) ∨
  (∃ c lst n g, s.lk t = .lend c lst n ∧ s.own (.lf t) = some (a, g))

/-- A leaf in flight of thread `t` loaded cycle `c`. -/
def LkC (s : SSt) (t c : Nat) : Prop :=
  (∃ lst n, s.lk t = .lend c lst n) ∨ (∃ j, s.lk t = .take c j)

/-- The invariant of the second device model. -/
structure SInv (C : Cfg) (s : SSt) : Prop where
  live : ∀ a, s.dlive a ↔ s.bs a ≠ BS.dead
  hold : ∀ p a g, s.own p = some (a, g) → s.dlive a ∧ g = s.gen a
  uniq : ∀ p q a g g', s.own p = some (a, g) → s.own q = some (a, g') → p = q
  thr : ∀ p a g, s.own p = some (a, g) → p.thr < C.nt
  bsl : ∀ t i a g, s.own (.sl t i) = some (a, g) → s.bs a = BS.free
  bst : ∀ t n a g, s.own (.tk t n) = some (a, g) → s.bs a = BS.lent
  lkI : ∀ t, s.lk t = LK.idle ↔ s.own (.lf t) = none
  lkL : ∀ t c lst n a g, s.lk t = .lend c lst n → s.own (.lf t) = some (a, g) → s.bs a = BS.free
  lkT : ∀ t c j a g, s.lk t = .take c j → s.own (.lf t) = some (a, g) → s.bs a = BS.lent
  cy : ∀ t c, LkC s t c →
    c = cyc s.h.ep ∨ (c + 1 = cyc s.h.ep ∧ s.h.seen t < s.h.ep ∧ isMark s.h.ep)
  mkd : isMark s.h.ep → ∀ t a, t < C.nt → s.h.seen t = s.h.ep → FH s t a → s.dmark a
  post : postMark s.h → ∀ t a, FH s t a → s.dmark a ∨ s.stamp a = cyc s.h.ep

theorem SInv.ofInit : SInv C sinit := by
  refine ⟨fun a => by simp [sinit], fun _ _ _ h => by simp [sinit] at h,
    fun _ _ _ _ _ h => by simp [sinit] at h, fun _ _ _ h => by simp [sinit] at h,
    fun _ _ _ _ h => by simp [sinit] at h, fun _ _ _ _ h => by simp [sinit] at h,
    fun _ => by simp [sinit], fun _ _ _ _ _ _ h => by simp [sinit] at h,
    fun _ _ _ _ _ h => by simp [sinit] at h, fun _ _ h => ?_, fun _ _ _ _ _ h => ?_,
    fun _ _ _ h => ?_⟩
  all_goals try dsimp only
  · rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [sinit] at h
  · rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [sinit] at h
  · rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [sinit] at h

/-- The holder of a buffer that some place holds is the thread of that place (`FH` form). -/
theorem SInv.fh_thr {s : SSt} (J : SInv C s) {t a : Nat} (h : FH s t a) : t < C.nt := by
  rcases h with ⟨i, g, h⟩ | ⟨_, _, _, g, _, h⟩
  · exact J.thr _ _ _ h
  · exact J.thr _ _ _ h

theorem cyc_even {e : Nat} (h : ¬ isMark e) : cyc (e + 1) = cyc e + 1 := by
  simp only [isMark] at h; simp only [cyc]; omega

/-- A buffer that is free, unmarked and stamped before the current cycle has no holder after
marking. -/
theorem SInv.unheld {s : SSt} (J : SInv C s) (hp : postMark s.h) {a : Nat}
    (hf : s.bs a = BS.free) (hm : ¬ s.dmark a) (hs : s.stamp a < cyc s.h.ep) :
    ∀ p g, s.own p ≠ some (a, g) := by
  intro p g h
  have key : ∀ t, FH s t a → False := fun t hfh => by
    rcases J.post hp t a hfh with h1 | h1
    · exact hm h1
    · omega
  cases p with
  | sl t i => exact key t (.inl ⟨i, g, h⟩)
  | tk t n => rw [J.bst t n a g h] at hf; cases hf
  | lf t =>
    cases hk : s.lk t with
    | idle => rw [(J.lkI t).mp hk] at h; cases h
    | lend c lst n => exact key t (.inr ⟨c, lst, n, g, hk, h⟩)
    | take c j => rw [J.lkT t c j a g hk h] at hf; cases hf

/-- A heap step (premise H). -/
theorem SInv.base (hH : Y.leafSP = false) {s : SSt} {l : Lbl} {h' : St} (J : SInv C s)
    (I : Inv C s.h) (I' : Inv C h') (hs : Step C D s.h l h')
    (hp : Y.leafSP = false → ∀ t, (h'.seen t ≠ s.h.seen t ∨ h'.parked t ≠ s.h.parked t) →
      s.lk t = LK.idle) :
    SInv C { s with h := h'
                    dmark := flipM C s h' } := by
  have hsame : ∀ t, s.lk t ≠ LK.idle → h'.seen t = s.h.seen t := fun t hk =>
    Classical.byContradiction fun hne => hk (hp hH t (.inl hne))
  have hlkt : ∀ t c, LkC s t c → s.lk t ≠ LK.idle := by
    rintro t c (⟨_, _, h⟩ | ⟨_, h⟩) hi <;> rw [hi] at h <;> cases h
  have hlkn : ∀ t c, LkC s t c → t < C.nt := fun t c hc => by
    cases ho : s.own (.lf t) with
    | none => exact absurd ((J.lkI t).mpr ho) (hlkt t c hc)
    | some x => exact J.thr (.lf t) x.1 x.2 ho
  have hmk' : isMark h'.ep → ∀ t a, t < C.nt → h'.seen t = h'.ep → FH s t a →
      flipM C s h' a := by
    intro hm t a ht hse hfh
    by_cases hsn : h'.seen t = s.h.seen t
    · rcases hs.ep_cases with he | ⟨he, ⟨hcp, _⟩ | ⟨hcp, _⟩⟩
      · left
        refine ⟨J.mkd (he ▸ hm) t a ht (by rw [← hsn, hse, he]) hfh, fun h => h.1 he⟩
      · have := I.ep.seen_le t; omega
      · have h1 : isMark s.h.ep := I.ep.parity.mp (.inr (.inr (.inr hcp)))
        rw [he] at hm; simp only [isMark] at h1 hm; omega
    · have hk : s.lk t = LK.idle := hp hH t (.inl hsn)
      rcases hfh with ⟨i, g, h⟩ | ⟨_, _, _, _, h, _⟩
      · exact .inr ⟨hm, t, i, g, ht, hsn, hse, h⟩
      · rw [hk] at h; cases h
  refine ⟨J.live, J.hold, J.uniq, J.thr, J.bsl, J.bst, J.lkI, J.lkL, J.lkT, ?_, hmk', ?_⟩
  all_goals try dsimp only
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
        · exact .inr (by rw [he]; exact h0)
      · simp [postMark, hcp'] at hpm
      · have hm : isMark s.h.ep := I.ep.parity.mp (.inr (.inr (.inr hcp)))
        have hnm : ¬ isMark h'.ep := by rw [he]; simp only [isMark] at hm ⊢; omega
        rcases h0 with h0 | h0
        · exact .inl (.inl ⟨h0, fun h => hnm h.2⟩)
        · exact .inr (by show s.stamp a = cyc h'.ep; rw [he, cyc_odd hm]; exact h0)
    · have hcp := hs.enterPost hpm hp0
      have hm : isMark h'.ep := I'.ep.parity.mp (.inr (.inr (.inl hcp)))
      have ht := J.fh_thr hfh
      exact .inl (hmk' hm t a ht (I'.ep.flipped (.inl hcp) t ht).1 hfh)

/-- Creation. -/
theorem SInv.dnew {s : SSt} (J : SInv C s) {t j a : Nat} (hc : s.h.ctxOK C t false)
    (hnl : ¬ s.dlive a) :
    SInv C { s with dlive := upd s.dlive a True
                    bs := upd s.bs a BS.free
                    stamp := upd s.stamp a (cyc s.h.ep)
                    gen := upd s.gen a (s.gen a + 1)
                    dmark := if isMark s.h.ep then upd s.dmark a True else s.dmark
                    own := upd s.own (.sl t j) (some (a, s.gen a + 1))
                    dat := upd s.dat a (fun _ => 0) } := by
  have hna : ∀ p b g, s.own p = some (b, g) → b ≠ a := fun p b g h e => by
    subst e; exact hnl (J.hold p b g h).1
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
  have hfh : ∀ t' b, FH { s with own := upd s.own (.sl t j) (some (a, s.gen a + 1)) } t' b →
      b = a ∨ FH s t' b := by
    intro t' b hh; dsimp only [FH] at hh; rcases hh with (⟨i, g, h⟩ | ⟨c, lst, n, g, hk, h⟩)
    · rcases hown _ _ _ h with ⟨_, e, _⟩ | ⟨_, h⟩
      · exact .inl e
      · exact .inr (.inl ⟨i, g, h⟩)
    · rcases hown _ _ _ h with ⟨e, _, _⟩ | ⟨_, h⟩
      · cases e
      · exact .inr (.inr ⟨c, lst, n, g, hk, h⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, J.cy, ?_, ?_⟩
  all_goals try dsimp only
  · intro b
    by_cases e : b = a
    · subst e; simp [upd]
    · simp [upd, e]; exact J.live b
  · intro p b g h
    rcases hown p b g h with ⟨_, rfl, rfl⟩ | ⟨_, h⟩
    · simp [upd]
    · have hb := hna p b g h
      simp [upd, hb]; exact J.hold p b g h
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
    rcases hown _ b g h with ⟨_, rfl, _⟩ | ⟨_, h⟩
    · simp [upd]
    · simp [upd, hna _ _ _ h]; exact J.bsl t' i b g h
  · intro t' n b g h
    rcases hown _ b g h with ⟨e, _, _⟩ | ⟨_, h⟩
    · cases e
    · simp [upd, hna _ _ _ h]; exact J.bst t' n b g h
  · intro t'; simp only [upd]; simpa using J.lkI t'
  · intro t' c lst n b g hk h
    rcases hown _ b g h with ⟨e, _, _⟩ | ⟨_, h⟩
    · cases e
    · simp [upd, hna _ _ _ h]; exact J.lkL t' c lst n b g hk h
  · intro t' c j' b g hk h
    rcases hown _ b g h with ⟨e, _, _⟩ | ⟨_, h⟩
    · cases e
    · simp [upd, hna _ _ _ h]; exact J.lkT t' c j' b g hk h
  · intro hm t' b ht hse h
    rcases hfh t' b h with rfl | h
    · simp [hm]
    · exact hdm b (J.mkd hm t' b ht hse h)
  · intro hpm t' b h
    rcases hfh t' b h with rfl | h
    · right; simp
    · have hb : b ≠ a := by
        rcases h with ⟨i, g, h⟩ | ⟨_, _, _, g, _, h⟩ <;> exact hna _ _ _ h
      rcases J.post hpm t' b h with h1 | h1
      · exact .inl (hdm b h1)
      · right; simp [upd, hb]; exact h1

/-- A move between two device slots of a thread. -/
theorem SInv.dmv {s : SSt} (J : SInv C s) {t i j : Nat} (hij : i ≠ j) :
    SInv C { s with own := mvO s.own (.sl t i) (.sl t j) } := by
  have hlf : ∀ u, mvO s.own (.sl t i) (.sl t j) (.lf u) = s.own (.lf u) := fun u => by
    simp [mvO_apply]
  have hfh : ∀ t' b, FH { s with own := mvO s.own (.sl t i) (.sl t j) } t' b → FH s t' b := by
    intro t' b hh; dsimp only [FH] at hh; rcases hh with (⟨i', g, h⟩ | ⟨c, lst, n, g, hk, h⟩)
    · rcases mvO_some h with ⟨e, h0⟩ | ⟨_, _, h⟩
      · cases e; exact .inl ⟨i, g, h0⟩
      · exact .inl ⟨i', g, h⟩
    · rw [hlf] at h; exact .inr ⟨c, lst, n, g, hk, h⟩
  refine ⟨J.live, ?_, uniq_mvO J.uniq, ?_, ?_, ?_, ?_, ?_, ?_, J.cy,
    fun hm t' b ht hse h => J.mkd hm t' b ht hse (hfh t' b h),
    fun hpm t' b h => J.post hpm t' b (hfh t' b h)⟩
  all_goals try dsimp only
  · intro p b g h
    rcases mvO_some h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact J.hold _ _ _ h
  · intro p b g h
    rcases mvO_some h with ⟨e, h0⟩ | ⟨_, _, h⟩
    · subst e; have := J.thr _ _ _ h0; exact this
    · exact J.thr _ _ _ h
  · intro t' i' b g h
    rcases mvO_some h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact J.bsl _ _ _ _ h
  · intro t' n b g h
    rcases mvO_some h with ⟨e, _⟩ | ⟨_, _, h⟩
    · cases e
    · exact J.bst _ _ _ _ h
  · intro u; rw [hlf]; exact J.lkI u
  · intro u c lst n b g hk h; rw [hlf] at h; exact J.lkL u c lst n b g hk h
  · intro u c j' b g hk h; rw [hlf] at h; exact J.lkT u c j' b g hk h

/-- Dropping a device slot. -/
theorem SInv.ddrop {s : SSt} (J : SInv C s) {t i : Nat} :
    SInv C { s with own := upd s.own (.sl t i) none } := by
  have hlf : ∀ u, upd s.own (.sl t i) none (.lf u) = s.own (.lf u) := fun u => by simp [upd]
  have hfh : ∀ t' b, FH { s with own := upd s.own (.sl t i) none } t' b → FH s t' b := by
    intro t' b hh; dsimp only [FH] at hh; rcases hh with (⟨i', g, h⟩ | ⟨c, lst, n, g, hk, h⟩)
    · exact .inl ⟨i', g, (upd_none_some (o := s.own) (p := .sl t i) h).2⟩
    · rw [hlf] at h; exact .inr ⟨c, lst, n, g, hk, h⟩
  refine ⟨J.live, fun p b g h => J.hold _ _ _ (upd_none_some (o := s.own) (p := .sl t i) h).2, uniq_none J.uniq,
    fun p b g h => J.thr _ _ _ (upd_none_some (o := s.own) (p := .sl t i) h).2,
    fun t' i' b g h => J.bsl _ _ _ _ (upd_none_some (o := s.own) (p := .sl t i) h).2,
    fun t' n b g h => J.bst _ _ _ _ (upd_none_some (o := s.own) (p := .sl t i) h).2, ?_, ?_, ?_, J.cy,
    fun hm t' b ht hse h => J.mkd hm t' b ht hse (hfh t' b h),
    fun hpm t' b h => J.post hpm t' b (hfh t' b h)⟩
  all_goals try dsimp only
  · intro u; rw [hlf]; exact J.lkI u
  · intro u c lst n b g hk h; rw [hlf] at h; exact J.lkL u c lst n b g hk h
  · intro u c j' b g hk h; rw [hlf] at h; exact J.lkT u c j' b g hk h

/-- The load of a lend leaf. -/
theorem SInv.lend1 {s : SSt} (J : SInv C s) {t i n a g : Nat} (hk0 : s.lk t = LK.idle)
    (ho : s.own (.sl t i) = some (a, g)) (hb : s.bs a = BS.free) :
    SInv C { s with own := mvO s.own (.sl t i) (.lf t)
                    lk := upd s.lk t (.lend (cyc s.h.ep) (s.stamp a) n) } := by
  have hlf0 : s.own (.lf t) = none := (J.lkI t).mp hk0
  have hfh : ∀ t' b, FH { s with own := mvO s.own (.sl t i) (.lf t)
                                 lk := upd s.lk t (.lend (cyc s.h.ep) (s.stamp a) n) } t' b → FH s t' b := by
    intro t' b hh; dsimp only [FH] at hh; rcases hh with (⟨i', g', h⟩ | ⟨c, lst, n', g', hk, h⟩)
    · rcases mvO_some h with ⟨e, _⟩ | ⟨_, _, h⟩
      · cases e
      · exact .inl ⟨i', g', h⟩
    · rcases mvO_some h with ⟨e, h0⟩ | ⟨_, _, h⟩
      · cases e; exact .inl ⟨i, g', h0⟩
      · by_cases e : t' = t
        · subst e; contradiction
        · simp [upd, e] at hk; exact .inr ⟨c, lst, n', g', hk, h⟩
  refine ⟨J.live, ?_, uniq_mvO J.uniq, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun hm t' b ht hse h => J.mkd hm t' b ht hse (hfh t' b h),
    fun hpm t' b h => J.post hpm t' b (hfh t' b h)⟩
  all_goals try dsimp only
  · intro p b g' h
    rcases mvO_some h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact J.hold _ _ _ h
  · intro p b g' h
    rcases mvO_some h with ⟨e, h0⟩ | ⟨_, _, h⟩
    · subst e; have := J.thr _ _ _ h0; exact this
    · exact J.thr _ _ _ h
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
    · have : mvO s.own (.sl t i) (.lf t) (.lf u) = s.own (.lf u) := by
        simp [mvO_apply, e]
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
    by_cases e : u = t
    · subst e
      rcases hc with ⟨lst, n', hk⟩ | ⟨j, hk⟩ <;> simp [upd] at hk
      exact .inl hk.1.symm
    · have : LkC s u c := by
        rcases hc with ⟨lst, n', hk⟩ | ⟨j, hk⟩ <;> simp [upd, e] at hk
        · exact .inl ⟨lst, n', hk⟩
        · exact .inr ⟨j, hk⟩
      exact J.cy u c this

/-- The store of a lend leaf. -/
theorem SInv.lend2 {s : SSt} (J : SInv C s) {t c lst n a g : Nat} (hk0 : s.lk t = .lend c lst n)
    (ho : s.own (.lf t) = some (a, g)) :
    SInv C { s with bs := upd s.bs a BS.lent
                    stamp := upd s.stamp a c
                    own := mvO s.own (.lf t) (.tk t n)
                    lk := upd s.lk t LK.idle } := by
  have hbf : s.bs a = BS.free := J.lkL t c lst n a g hk0 ho
  have only : ∀ p b g', s.own p = some (b, g') → p ≠ .lf t → b ≠ a := fun p b g' h hp e => by
    subst e; exact hp (J.uniq _ _ _ _ _ h ho)
  have hfh : ∀ t' b, FH { s with bs := upd s.bs a BS.lent
                                 stamp := upd s.stamp a c
                                 own := mvO s.own (.lf t) (.tk t n)
                                 lk := upd s.lk t LK.idle } t' b → FH s t' b ∧ b ≠ a := by
    intro t' b hh; dsimp only [FH] at hh; rcases hh with (⟨i', g', h⟩ | ⟨c', lst', n', g', hk, h⟩)
    · rcases mvO_some h with ⟨e, _⟩ | ⟨_, hp, h⟩
      · cases e
      · exact ⟨.inl ⟨i', g', h⟩, only _ _ _ h hp⟩
    · by_cases e : t' = t
      · subst e; simp [upd] at hk
      · simp [upd, e] at hk
        rcases mvO_some h with ⟨e', _⟩ | ⟨_, hp, h⟩
        · cases e'
        · exact ⟨.inr ⟨c', lst', n', g', hk, h⟩, only _ _ _ h hp⟩
  refine ⟨?_, ?_, uniq_mvO J.uniq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro b
    by_cases e : b = a
    · subst e; simp [upd]; exact (J.hold _ _ _ ho).1
    · simp [upd, e]; exact J.live b
  · intro p b g' h
    rcases mvO_some h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact J.hold _ _ _ h
  · intro p b g' h
    rcases mvO_some h with ⟨e, h0⟩ | ⟨_, _, h⟩
    · subst e; have := J.thr _ _ _ h0; exact this
    · exact J.thr _ _ _ h
  · intro t' i' b g' h
    rcases mvO_some h with ⟨e, _⟩ | ⟨_, hp, h⟩
    · cases e
    · simp [upd, only _ _ _ h hp]; exact J.bsl _ _ _ _ h
  · intro t' n' b g' h
    rcases mvO_some h with ⟨e, h0⟩ | ⟨_, hp, h⟩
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
      rcases mvO_some h with ⟨e', _⟩ | ⟨_, hp, h⟩
      · cases e'
      · simp [upd, only _ _ _ h hp]; exact J.lkL u c' lst' n' b g' hk h
  · intro u c' j b g' hk h
    by_cases e : u = t
    · subst e; simp [upd] at hk
    · simp [upd, e] at hk
      rcases mvO_some h with ⟨e', _⟩ | ⟨_, hp, h⟩
      · cases e'
      · simp [upd, only _ _ _ h hp]; exact J.lkT u c' j b g' hk h
  · intro u c' hc
    by_cases e : u = t
    · subst e; rcases hc with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> simp [upd] at hk
    · have : LkC s u c' := by
        rcases hc with ⟨lst', n', hk⟩ | ⟨j, hk⟩ <;> simp [upd, e] at hk
        · exact .inl ⟨lst', n', hk⟩
        · exact .inr ⟨j, hk⟩
      exact J.cy u c' this
  · intro hm t' b ht hse h; exact J.mkd hm t' b ht hse (hfh t' b h).1
  · intro hpm t' b h
    obtain ⟨h, hb⟩ := hfh t' b h
    rcases J.post hpm t' b h with h1 | h1
    · exact .inl h1
    · right; simp [upd, hb]; exact h1

/-- A failing lend store. -/
theorem SInv.lendF {s : SSt} (J : SInv C s) {t : Nat} :
    SInv C { s with own := upd s.own (.lf t) none
                    lk := upd s.lk t LK.idle } := by
  have hfh : ∀ t' b, FH { s with own := upd s.own (.lf t) none
                                 lk := upd s.lk t LK.idle } t' b →
      FH s t' b := by
    intro t' b hh; dsimp only [FH] at hh; rcases hh with (⟨i', g, h⟩ | ⟨c, lst, n, g, hk, h⟩)
    · exact .inl ⟨i', g, (upd_none_some (o := s.own) (p := .lf t) h).2⟩
    · obtain ⟨hp, h⟩ := upd_none_some h
      have e : t' ≠ t := fun e => hp (by rw [e])
      simp [upd, e] at hk; exact .inr ⟨c, lst, n, g, hk, h⟩
  refine ⟨J.live, fun p b g h => J.hold _ _ _ (upd_none_some (o := s.own) (p := .lf t) h).2, uniq_none J.uniq,
    fun p b g h => J.thr _ _ _ (upd_none_some (o := s.own) (p := .lf t) h).2,
    fun t' i' b g h => J.bsl _ _ _ _ (upd_none_some (o := s.own) (p := .lf t) h).2,
    fun t' n b g h => J.bst _ _ _ _ (upd_none_some (o := s.own) (p := .lf t) h).2, ?_, ?_, ?_, ?_,
    fun hm t' b ht hse h => J.mkd hm t' b ht hse (hfh t' b h),
    fun hpm t' b h => J.post hpm t' b (hfh t' b h)⟩
  all_goals try dsimp only
  · intro u
    by_cases e : u = t
    · subst e; simp [upd]
    · simp [upd, e]; exact J.lkI u
  · intro u c lst n b g hk h
    obtain ⟨hp, h⟩ := upd_none_some h
    have e : u ≠ t := fun e => hp (by rw [e])
    simp [upd, e] at hk; exact J.lkL u c lst n b g hk h
  · intro u c j b g hk h
    obtain ⟨hp, h⟩ := upd_none_some h
    have e : u ≠ t := fun e => hp (by rw [e])
    simp [upd, e] at hk; exact J.lkT u c j b g hk h
  · intro u c hc
    by_cases e : u = t
    · subst e; rcases hc with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> simp [upd] at hk
    · have : LkC s u c := by
        rcases hc with ⟨lst', n', hk⟩ | ⟨j, hk⟩ <;> simp [upd, e] at hk
        · exact .inl ⟨lst', n', hk⟩
        · exact .inr ⟨j, hk⟩
      exact J.cy u c this

/-- The load of a take-back leaf. -/
theorem SInv.take1 {s : SSt} (J : SInv C s) {t n j a g : Nat} (hk0 : s.lk t = LK.idle)
    (ho : s.own (.tk t n) = some (a, g)) :
    SInv C { s with own := mvO s.own (.tk t n) (.lf t)
                    lk := upd s.lk t (.take (cyc s.h.ep) j) } := by
  have hlf0 : s.own (.lf t) = none := (J.lkI t).mp hk0
  have hfh : ∀ t' b, FH { s with own := mvO s.own (.tk t n) (.lf t)
                                 lk := upd s.lk t (.take (cyc s.h.ep) j) } t' b → FH s t' b := by
    intro t' b hh; dsimp only [FH] at hh; rcases hh with (⟨i', g', h⟩ | ⟨c, lst, n', g', hk, h⟩)
    · rcases mvO_some h with ⟨e, _⟩ | ⟨_, _, h⟩
      · cases e
      · exact .inl ⟨i', g', h⟩
    · by_cases e : t' = t
      · subst e; simp [upd] at hk
      · simp [upd, e] at hk
        rcases mvO_some h with ⟨e', _⟩ | ⟨_, _, h⟩
        · cases e'; exact absurd rfl e
        · exact .inr ⟨c, lst, n', g', hk, h⟩
  refine ⟨J.live, ?_, uniq_mvO J.uniq, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun hm t' b ht hse h => J.mkd hm t' b ht hse (hfh t' b h),
    fun hpm t' b h => J.post hpm t' b (hfh t' b h)⟩
  all_goals try dsimp only
  · intro p b g' h
    rcases mvO_some h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact J.hold _ _ _ h
  · intro p b g' h
    rcases mvO_some h with ⟨e, h0⟩ | ⟨_, _, h⟩
    · subst e; have := J.thr _ _ _ h0; exact this
    · exact J.thr _ _ _ h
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
    by_cases e : u = t
    · subst e
      rcases hc with ⟨lst, n', hk⟩ | ⟨j', hk⟩ <;> simp [upd] at hk
      exact .inl hk.1.symm
    · have : LkC s u c := by
        rcases hc with ⟨lst, n', hk⟩ | ⟨j', hk⟩ <;> simp [upd, e] at hk
        · exact .inl ⟨lst, n', hk⟩
        · exact .inr ⟨j', hk⟩
      exact J.cy u c this

/-- The store of a take-back leaf (premise H: the loaded cycle is current after marking). -/
theorem SInv.take2 {s : SSt} (J : SInv C s) (I : Inv C s.h) {t c j a g : Nat}
    (hk0 : s.lk t = .take c j) (ho : s.own (.lf t) = some (a, g)) :
    SInv C { s with bs := upd s.bs a BS.free
                    stamp := upd s.stamp a c
                    dmark := if isMark s.h.ep then upd s.dmark a True else s.dmark
                    own := mvO s.own (.lf t) (.sl t j)
                    lk := upd s.lk t LK.idle } := by
  have only : ∀ p b g', s.own p = some (b, g') → p ≠ .lf t → b ≠ a := fun p b g' h hp e => by
    subst e; exact hp (J.uniq _ _ _ _ _ h ho)
  have hdm : ∀ b, s.dmark b → (if isMark s.h.ep then upd s.dmark a True else s.dmark) b := by
    intro b hb; split
    · by_cases e : b = a
      · subst e; simp
      · simp [upd, e, hb]
    · exact hb
  have hfh : ∀ t' b, FH { s with bs := upd s.bs a BS.free
                                 stamp := upd s.stamp a c
                                 dmark := if isMark s.h.ep then upd s.dmark a True else s.dmark
                                 own := mvO s.own (.lf t) (.sl t j)
                                 lk := upd s.lk t LK.idle } t' b →
      b = a ∨ (FH s t' b ∧ b ≠ a) := by
    intro t' b hh; dsimp only [FH] at hh; rcases hh with (⟨i', g', h⟩ | ⟨c', lst', n', g', hk, h⟩)
    · rcases mvO_some h with ⟨_, h⟩ | ⟨_, hp, h⟩
      · rw [ho] at h; cases h; exact .inl rfl
      · exact .inr ⟨.inl ⟨i', g', h⟩, only _ _ _ h hp⟩
    · by_cases e : t' = t
      · subst e; simp [upd] at hk
      · simp [upd, e] at hk
        rcases mvO_some h with ⟨e', _⟩ | ⟨_, hp, h⟩
        · cases e'
        · exact .inr ⟨.inr ⟨c', lst', n', g', hk, h⟩, only _ _ _ h hp⟩
  have hnt : t < C.nt := J.thr _ _ _ ho
  refine ⟨?_, ?_, uniq_mvO J.uniq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro b
    by_cases e : b = a
    · subst e; simp [upd]; exact (J.hold _ _ _ ho).1
    · simp [upd, e]; exact J.live b
  · intro p b g' h
    rcases mvO_some h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact J.hold _ _ _ h
  · intro p b g' h
    rcases mvO_some h with ⟨e, h0⟩ | ⟨_, _, h⟩
    · subst e; have := J.thr _ _ _ h0; exact this
    · exact J.thr _ _ _ h
  · intro t' i' b g' h
    rcases mvO_some h with ⟨_, h⟩ | ⟨_, hp, h⟩
    · rw [ho] at h; cases h; simp [upd]
    · simp [upd, only _ _ _ h hp]; exact J.bsl _ _ _ _ h
  · intro t' n' b g' h
    rcases mvO_some h with ⟨e, _⟩ | ⟨_, hp, h⟩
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
      rcases mvO_some h with ⟨e', _⟩ | ⟨_, hp, h⟩
      · cases e'
      · simp [upd, only _ _ _ h hp]; exact J.lkL u c' lst' n' b g' hk h
  · intro u c' j' b g' hk h
    by_cases e : u = t
    · subst e; simp [upd] at hk
    · simp [upd, e] at hk
      rcases mvO_some h with ⟨e', _⟩ | ⟨_, hp, h⟩
      · cases e'
      · simp [upd, only _ _ _ h hp]; exact J.lkT u c' j' b g' hk h
  · intro u c' hc
    by_cases e : u = t
    · subst e; rcases hc with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> simp [upd] at hk
    · have : LkC s u c' := by
        rcases hc with ⟨lst', n', hk⟩ | ⟨j', hk⟩ <;> simp [upd, e] at hk
        · exact .inl ⟨lst', n', hk⟩
        · exact .inr ⟨j', hk⟩
      exact J.cy u c' this
  · intro hm t' b ht hse h
    rcases hfh t' b h with rfl | ⟨h, _⟩
    · show (if isMark s.h.ep then upd s.dmark b True else s.dmark) b
      simp [hm]
    · exact hdm b (J.mkd hm t' b ht hse h)
  · intro hpm t' b h
    rcases hfh t' b h with rfl | ⟨h, hb⟩
    · rcases J.cy t c (.inr ⟨j, hk0⟩) with h1 | ⟨_, hlt, hm⟩
      · right; simp [h1]
      · left
        show (if isMark s.h.ep then upd s.dmark b True else s.dmark) b
        simp [hm]
    · rcases J.post hpm t' b h with h1 | h1
      · exact .inl (hdm b h1)
      · right; simp [upd, hb]; exact h1

/-- The sweep. -/
theorem SInv.dsw {s : SSt} (J : SInv C s) {a : Nat} (hin : inS s.h.cp) (hf : s.bs a = BS.free)
    (hm : ¬ s.dmark a) (hst : s.stamp a < cyc s.h.ep) :
    SInv C { s with dlive := upd s.dlive a False
                    bs := upd s.bs a BS.dead } := by
  have hp : postMark s.h := by
    rcases hin with h | h | h | h <;> simp [postMark, h]
  have hu := J.unheld hp hf hm hst
  have hna : ∀ p b g, s.own p = some (b, g) → b ≠ a := fun p b g h e => by
    subst e; exact hu p g h
  refine ⟨?_, ?_, J.uniq, J.thr, ?_, ?_, J.lkI, ?_, ?_, J.cy, J.mkd, J.post⟩
  all_goals try dsimp only
  · intro b
    by_cases e : b = a
    · subst e; simp [upd]
    · simp [upd, e]; exact J.live b
  · intro p b g h; simp [upd, hna _ _ _ h]; exact J.hold p b g h
  · intro t i b g h; simp [upd, hna _ _ _ h]; exact J.bsl t i b g h
  · intro t n b g h; simp [upd, hna _ _ _ h]; exact J.bst t n b g h
  · intro t c lst n b g hk h; simp [upd, hna _ _ _ h]; exact J.lkL t c lst n b g hk h
  · intro t c j b g hk h; simp [upd, hna _ _ _ h]; exact J.lkT t c j b g hk h

/-- Every step keeps the invariant (premise H). -/
theorem SInv.step (hH : Y.leafSP = false) {s s' : SSt} {l : Lbl} (J : SInv C s)
    (I : Inv C s.h) (I' : Inv C s'.h) (hst : SStep C D Y s l s') : SInv C s' := by
  cases hst with
  | base _ h' hs hp => exact J.base hH I I' hs hp
  | dnew t j a hc _ hnl => exact J.dnew hc hnl
  | dmv t i j _ _ hij => exact J.dmv hij
  | ddrop => exact J.ddrop
  | dacc => exact ⟨J.live, J.hold, J.uniq, J.thr, J.bsl, J.bst, J.lkI, J.lkL, J.lkT, J.cy, J.mkd, J.post⟩
  | lend1 t i n a g _ hk ho hb => exact J.lend1 hk ho hb
  | lend2 t c lst n a g hk ho _ => exact J.lend2 hk ho
  | lendF => exact J.lendF
  | take1 t n j a g _ hk ho => exact J.take1 hk ho
  | take2 t c j a g hk ho => exact J.take2 I hk ho
  | dwr => exact ⟨J.live, J.hold, J.uniq, J.thr, J.bsl, J.bst, J.lkI, J.lkL, J.lkT, J.cy, J.mkd, J.post⟩
  | dsw a hin hf hm hs => exact J.dsw hin hf hm hs

/-- The heap part of every step is a step of the cycle model, or unchanged. -/
theorem SStep.heap {s s' : SSt} {l : Lbl} (hst : SStep C D Y s l s') :
    s'.h = s.h ∨ Step C D s.h l s'.h := by
  cases hst with
  | base _ h' hs _ => exact .inr hs
  | _ => exact .inl rfl

/-- Every reachable heap part is a reachable state of the cycle model. -/
theorem SReach.heap {s : SSt} (h : SReach C D Y s) : Reach C D s.h := by
  induction h with
  | init => exact Reach.init
  | step _ hst ih =>
    rcases hst.heap with he | hs
    · rw [he]; exact ih
    · exact Reach.step ih hs

/-- Every reachable state satisfies the invariant (fixes F4 and F5, premise H). -/
theorem SInv.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hH : Y.leafSP = false)
    {s : SSt} (h : SReach C D Y s) : SInv C s := by
  induction h with
  | init => exact SInv.ofInit
  | step hR hst ih =>
    exact SInv.step hH ih (Inv.ofReach hf4 hf5 hR.heap)
      (Inv.ofReach hf4 hf5 (SReach.step hR hst).heap) hst

end Binman
