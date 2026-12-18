import Binman.RHealGen

/-! # Group 2: the healing scheduling steps (checkpoints, acknowledgements, resume, `rebind`,
frontiers, scanning parked threads) -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

section htb
variable (R : Ref → Prop) (c : Nat)

theorem htb_ps : PinStep C s.ev s.rs (healToBuf C s R c).rs := by
  intro a
  by_cases h : pinSet C s R a
  · refine .inr ⟨h.2.2.1, ?_, h.2.1⟩
    show (if pinSet C s R a then RS.pinned else s.rs a) = _; rw [ite_eq_left h]
  · left; show (if pinSet C s R a then RS.pinned else s.rs a) = _; rw [ite_eq_right h]

theorem htb_pin : ∀ a, ¬ isMark s.ep → s.ev (C.reg a) → s.rs a = .untouched →
    (∃ e o, R (.ptr a e o)) → (healToBuf C s R c).rs a = .pinned := by
  intro a h1 h2 h3 h4
  show (if pinSet C s R a then RS.pinned else s.rs a) = _
  rw [ite_eq_left ⟨h1, h2, h3, h4⟩]

/-- The push set of a root treatment: the non-good references only. -/
theorem pushSet_bad (s : St) (R : Ref → Prop) (x : Nat) : pushSet s (fun r => R r ∧ r.good s.ep = false) x ↔
    (isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false ∧
      x = s.fwdA a) := by
  unfold pushSet; simp only [and_assoc]

theorem htb_buf_y (hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false) :
    (healToBuf C s R c).buf = upd s.buf c (fun x => s.buf c x ∨ pushSet s (fun r => R r ∧ r.good s.ep = false) x) := by
  unfold healToBuf; dsimp only; rw [ite_eq_left hB.1]

/-- A root treatment that finds nothing to push leaves the buffers as they were. -/
theorem htb_buf_n (hB : ¬ (isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false)) : (healToBuf C s R c).buf = s.buf := by
  unfold healToBuf; dsimp only; split
  · funext c' x
    unfold upd; split
    · rename_i hcc; subst hcc
      apply propext; constructor
      · rintro (h | h)
        · exact h
        · exact absurd (by obtain ⟨hm, a, e, o, h1, h2, _⟩ := (pushSet_bad s R x).mp h
                           exact ⟨hm, a, e, o, h1, h2⟩) hB
      · exact .inl
    · rfl
  · rfl

theorem htb_cnt_y (hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false) :
    (healToBuf C s R c).cnt = upd s.cnt c (s.cnt c + 1) := by
  unfold healToBuf; dsimp only; split
  · rfl
  · contradiction

theorem htb_cnt_n (hB : ¬ (isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false)) : (healToBuf C s R c).cnt = s.cnt := by
  unfold healToBuf; dsimp only; split
  · contradiction
  · rfl

theorem htb_ent (hc : c < C.nc) : ∀ x, Entry C (healToBuf C s R c) x ↔
    Entry C s x ∨ (isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false ∧
      x = s.fwdA a) := by
  intro x
  have hq : (healToBuf C s R c).q = s.q := rfl
  by_cases hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false
  · rw [← pushSet_bad s R x]
    unfold Entry; rw [htb_buf_y R c hB, hq]
    constructor
    · rintro (hq | ⟨c', hc', hb⟩)
      · exact .inl (.inl hq)
      · by_cases hcc : c' = c
        · subst hcc; simp only [upd_same] at hb
          rcases hb with hb | hb
          · exact .inl (.inr ⟨c', hc', hb⟩)
          · exact .inr hb
        · simp only [upd, hcc, ite_false] at hb; exact .inl (.inr ⟨c', hc', hb⟩)
    · rintro ((hq | ⟨c', hc', hb⟩) | hp)
      · exact .inl hq
      · refine .inr ⟨c', hc', ?_⟩
        by_cases hcc : c' = c
        · subst hcc; simp only [upd_same]; exact .inl hb
        · simp only [upd, hcc, ite_false]; exact hb
      · exact .inr ⟨c, hc, by simp only [upd_same]; exact .inr hp⟩
  · unfold Entry; rw [htb_buf_n R c hB, hq]
    constructor
    · intro h; exact .inl h
    · rintro (h | ⟨hm, a, e, o, hR, hg, _⟩)
      · exact h
      · exact absurd ⟨hm, a, e, o, hR, hg⟩ hB

theorem htb_r1 (hc : c < C.nc) (I : RInv C s) : s.rstage = 1 →
    (∀ t, ¬ (healToBuf C s R c).rack t) ∧ ∀ c', (healToBuf C s R c).rbuf c' →
      (∀ x, ¬ (healToBuf C s R c).buf c' x) ∨
        (healToBuf C s R c).cnt c' ≠ (healToBuf C s R c).r0 c' := by
  intro h1
  have r1 := I.r1 h1
  have rm := I.rmono (by omega)
  refine ⟨r1.1, fun c' hc' => ?_⟩
  by_cases hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false
  · by_cases hcc : c' = c
    · right; subst hcc; rw [htb_cnt_y R c' hB]; simp only [upd_same]
      show s.cnt c' + 1 ≠ s.r0 c'; have := rm.1 c'; omega
    · have hb : (healToBuf C s R c).buf c' = s.buf c' := by
        rw [htb_buf_y R c hB]; simp [upd, hcc]
      have hn : (healToBuf C s R c).cnt c' = s.cnt c' := by
        rw [htb_cnt_y R c hB]; simp [upd, hcc]
      rw [hb, hn]; exact r1.2 c' hc'
  · rw [htb_buf_n R c hB, htb_cnt_n R c hB]; exact r1.2 c' hc'

theorem htb_rm (I : RInv C s) : s.rstage ≠ 0 →
    (∀ c', (healToBuf C s R c).r0 c' ≤ (healToBuf C s R c).cnt c') ∧
      (healToBuf C s R c).rc0 ≤ (healToBuf C s R c).ccnt := by
  intro h0
  have rm := I.rmono h0
  refine ⟨fun c' => ?_, rm.2⟩
  by_cases hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false
  · rw [htb_cnt_y R c hB]; show s.r0 c' ≤ _
    by_cases hcc : c' = c
    · subst hcc; simp only [upd_same]; have := rm.1 c'; omega
    · simp only [upd, hcc, ite_false]; exact rm.1 c'
  · rw [htb_cnt_n R c hB]; exact rm.1 c'

/-- A root treatment that pushes is seen by the round (the counter moved); one that pushes
nothing leaves the round's facts as they were. -/
theorem htb_r2 (hc : c < C.nc) (I : RInv C s) (_hm2 : s.rstage = 2 → isMark s.ep) :
    s.rstage = 2 → dirty C (healToBuf C s R c) ∨
      (entMarked C (healToBuf C s R c) ∧ ∀ t h a f j sr v,
        (healToBuf C s R c).pc t h = .slow a f j sr v → ¬ (healToBuf C s R c).rack t) := by
  intro h2
  by_cases hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false
  · refine .inl (.inl ⟨c, hc, ?_⟩)
    rw [htb_cnt_y R c hB]; simp only [upd_same]
    show s.cnt c + 1 ≠ s.r0 c; have := (I.rmono (by omega)).1 c; omega
  · have hn := htb_cnt_n (C := C) R c hB
    have hb := htb_buf_n (C := C) R c hB
    rcases I.r2 h2 with hd | ⟨he, hs⟩
    · left; unfold dirty; rw [hn]; exact hd
    · right; refine ⟨fun x hx => he x ?_, hs⟩
      unfold Entry at hx ⊢; rw [hb] at hx; exact hx

end htb

section htq
variable (R : Ref → Prop)

theorem htq_ps : PinStep C s.ev s.rs (healToQ C s R).rs := by
  intro a
  by_cases h : pinSet C s R a
  · refine .inr ⟨h.2.2.1, ?_, h.2.1⟩
    show (if pinSet C s R a then RS.pinned else s.rs a) = _; rw [ite_eq_left h]
  · left; show (if pinSet C s R a then RS.pinned else s.rs a) = _; rw [ite_eq_right h]

theorem htq_pin : ∀ a, ¬ isMark s.ep → s.ev (C.reg a) → s.rs a = .untouched →
    (∃ e o, R (.ptr a e o)) → (healToQ C s R).rs a = .pinned := by
  intro a h1 h2 h3 h4
  show (if pinSet C s R a then RS.pinned else s.rs a) = _
  rw [ite_eq_left ⟨h1, h2, h3, h4⟩]

theorem htq_ccnt_y (hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false) : (healToQ C s R).ccnt = s.ccnt + 1 := by
  unfold healToQ; dsimp only; split
  · rfl
  · contradiction

theorem htq_ccnt_n (hB : ¬ (isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false)) : (healToQ C s R).ccnt = s.ccnt := by
  unfold healToQ; dsimp only; split
  · contradiction
  · rfl

theorem htq_ent : ∀ x, Entry C (healToQ C s R) x ↔
    Entry C s x ∨ (isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false ∧
      x = s.fwdA a) := by
  intro x
  rw [← pushSet_bad s R x]
  unfold Entry
  constructor
  · rintro ((hq | hp) | hb)
    · exact .inl (.inl hq)
    · exact .inr hp
    · exact .inl (.inr hb)
  · rintro ((hq | hb) | hp)
    · exact .inl (.inl hq)
    · exact .inr hb
    · exact .inl (.inr hp)

theorem htq_rm (I : RInv C s) : s.rstage ≠ 0 →
    (∀ c', (healToQ C s R).r0 c' ≤ (healToQ C s R).cnt c') ∧
      (healToQ C s R).rc0 ≤ (healToQ C s R).ccnt := by
  intro h0
  have rm := I.rmono h0
  refine ⟨rm.1, ?_⟩
  by_cases hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false
  · rw [htq_ccnt_y R hB]; show s.rc0 ≤ s.ccnt + 1; omega
  · rw [htq_ccnt_n R hB]; exact rm.2

theorem htq_r2 (I : RInv C s) (_hm2 : s.rstage = 2 → isMark s.ep) :
    s.rstage = 2 → dirty C (healToQ C s R) ∨
      (entMarked C (healToQ C s R) ∧ ∀ t h a f j sr v,
        (healToQ C s R).pc t h = .slow a f j sr v → ¬ (healToQ C s R).rack t) := by
  intro h2
  by_cases hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false
  · refine .inl (.inr ?_)
    rw [htq_ccnt_y R hB]; show s.ccnt + 1 ≠ s.rc0; have := (I.rmono (by omega)).2; omega
  · have hn := htq_ccnt_n (C := C) R hB
    rcases I.r2 h2 with hd | ⟨he, hs⟩
    · left; unfold dirty; rw [hn]; exact hd
    · right; refine ⟨fun x hx => he x ?_, hs⟩
      have := (htq_ent (C := C) (s := s) R x).mp hx
      rcases this with h | ⟨hm, a, e, o, hR, hg, _⟩
      · exact h
      · exact absurd ⟨hm, a, e, o, hR, hg⟩ hB

end htq

theorem healR_congr {s1 : St} (hep : s1.ep = s.ep) (hfw : ∀ a, s1.fwdA a = s.fwdA a) (r : Ref) :
    s1.healR r = s.healR r := by
  cases r with
  | null => rfl
  | ptr a e o => simp only [St.healR, hep, hfw]

namespace RInv

/-- A CPU acknowledgement, whenever it heals. -/
theorem ackAny (I : RInv C s) {c : Nat} (hc : c < C.nc)
    (hfin : (s.cp = .ended ∨ s.cp = .chosen) → s.cseen c = s.ep)
    (hm2 : s.rstage = 2 → isMark s.ep) : RInv C (ackSt C s c) := by
  unfold ackSt
  split
  · rename_i hlt
    exact RInv.heal (R := fun r => ∃ k, s.cl c k = r) I
      (fun r ⟨k, hk⟩ => .inr (.inl ⟨c, k, hc, hk⟩))
      (fun hcp => absurd (hfin hcp) (by omega))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (htb_ps (s := s) (fun r => ∃ k, s.cl c k = r) c) (htb_pin (C := C) (s := s) (fun r => ∃ k, s.cl c k = r) c)
      (htb_ent (s := s) (fun r => ∃ k, s.cl c k = r) c hc)
      (fun u k => .inl rfl)
      (fun c' k => by
        by_cases hcc : c' = c
        · subst hcc; right; exact ⟨_, ⟨k, rfl⟩, by simp [upd]⟩
        · left; simp [upd, hcc])
      (fun u hne => absurd rfl hne)
      (fun u k hd => I.fslot u k hd)
      (fun c' k => by
        show EpGe (upd s.cseen c s.ep c') (upd s.cl c (fun k => s.healR (s.cl c k)) c' k)
        by_cases hcc : c' = c
        · subst hcc; simp only [upd_same]; exact EpGe_healR (Nat.le_refl _) _
        · simp only [upd, hcc, ite_false]; exact I.fcl c' k)
      (htb_r1 (fun r => ∃ k, s.cl c k = r) c hc I) (htb_rm (fun r => ∃ k, s.cl c k = r) c I)
      (htb_r2 (fun r => ∃ k, s.cl c k = r) c hc I hm2)
  · exact I

/-- The slot part of a checkpoint, on top of the acknowledged state `s1` of an original `s0`. -/
theorem ckSlots {s1 : St} (I : RInv C s1) (s0 : St) {t : Nat} {Dp : Nat → Prop}
    (hsl0 : s1.slot = s0.slot) (hseen0 : s1.seen = s0.seen) (hdeep0 : s1.deep = s0.deep)
    (hep0 : s1.ep = s0.ep) (hfw0 : ∀ a, s1.fwdA a = s0.fwdA a)
    (ht : t < C.nt) (hcn : s0.cpu t < C.nc) (hidle : ∀ h, s1.pc t h = .idle)
    (hfin : (s1.cp = .ended ∨ s1.cp = .chosen) → False) (hm2 : s1.rstage = 2 → isMark s1.ep) :
    RInv C { healToBuf C s1 (fun r => ∃ i, ¬ Dp i ∧ s0.slot t i = r) (s0.cpu t) with
      slot := upd s0.slot t (fun i => if Dp i then s0.slot t i else s0.healR (s0.slot t i))
      deep := upd s0.deep t Dp
      seen := upd s0.seen t s0.ep } := by
  have hH := healR_congr (s := s0) hep0 hfw0
  exact RInv.heal (R := fun r => ∃ i, ¬ Dp i ∧ s0.slot t i = r) I
    (fun r ⟨i, _, hi⟩ => .inl ⟨t, i, ht, by rw [hsl0]; exact hi⟩)
    (fun hcp => absurd hcp (fun h => hfin h))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (htb_ps (s := s1) (fun r => ∃ i, ¬ Dp i ∧ s0.slot t i = r) (s0.cpu t)) (htb_pin (C := C) (s := s1) (fun r => ∃ i, ¬ Dp i ∧ s0.slot t i = r) (s0.cpu t))
    (htb_ent (s := s1) (fun r => ∃ i, ¬ Dp i ∧ s0.slot t i = r) (s0.cpu t) hcn)
    (fun u k => by
      show upd s0.slot t (fun i => if Dp i then s0.slot t i else s0.healR (s0.slot t i)) u k =
        s1.slot u k ∨ _
      rw [hsl0]
      by_cases hu : u = t
      · subst hu; simp only [upd_same]
        split
        · exact .inl rfl
        · rename_i hk; right; exact ⟨_, ⟨k, hk, rfl⟩, (hH _).symm⟩
      · left; simp [upd, hu])
    (fun c k => .inl rfl)
    (fun u hne h => by
      by_cases hu : u = t
      · subst hu; exact hidle h
      · exact absurd (by show upd s0.seen t s0.ep u = s1.seen u; rw [hseen0]; simp [upd, hu])
          hne)
    (fun u k hd => by
      show EpGe (upd s0.seen t s0.ep u)
        (upd s0.slot t (fun i => if Dp i then s0.slot t i else s0.healR (s0.slot t i)) u k)
      have hd : ¬ upd s0.deep t Dp u k := hd
      by_cases hu : u = t
      · subst hu; simp only [upd_same] at hd ⊢
        rw [ite_eq_right hd]; exact EpGe_healR (Nat.le_refl _) _
      · simp only [upd, hu, ite_false] at hd ⊢
        have := I.fslot u k (by rw [hdeep0]; exact hd)
        rw [hseen0, hsl0] at this; exact this)
    (fun c k => I.fcl c k)
    (htb_r1 (fun r => ∃ i, ¬ Dp i ∧ s0.slot t i = r) _ hcn I)
    (htb_rm (fun r => ∃ i, ¬ Dp i ∧ s0.slot t i = r) (s0.cpu t) I)
    (htb_r2 (fun r => ∃ i, ¬ Dp i ∧ s0.slot t i = r) _ hcn I hm2)

end RInv

end Binman
