import Binman.DevLStep

/-! # The third device model: safety, footprint, shrink, and reclaim within two cycles -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {Y : DLCfg}

/-- Only H1 moves the collector from `done` to `h1wait`, and it advances the epoch. -/
theorem Step.h1_ep {s s' : St} {l : Lbl} (hst : Step C D s l s') (h0 : s.cp = .done)
    (h1 : s'.cp = .h1wait) : s'.ep = s.ep + 1 := by
  have hcpS : s'.cp = s.cp → False := fun he => by rw [h0, h1] at he; cases he
  cases hst
  case h1 => rfl
  case res t c Dp _ _ _ _ _ _ _ =>
    refine (hcpS ?_).elim
    by_cases hlt : s.seen t < s.ep <;> simp [hlt]
  all_goals first
    | ((exact (hcpS rfl).elim) <;> done)
    | ((exact (hcpS (ldSt_cp ..)).elim) <;> done)
    | ((exact (hcpS (ckSt_cp ..)).elim) <;> done)
    | ((exact (hcpS (ackSt_cp ..)).elim) <;> done)
    | ((refine (hcpS ?_).elim; simp [alSt]) <;> done)
    | ((refine (hcpS ?_).elim; simp only [trSt]; split <;> rfl) <;> done)
    | ((exact (hcpS (scC_cp ..)).elim) <;> done)
    | ((refine (hcpS ?_).elim; split <;> rfl) <;> done)
    | ((refine (hcpS ?_).elim; split <;> simp only [ckSt_cp, ackSt_cp]) <;> done)
    | ((simp at h1) <;> done)
    | ((simp [chSt] at h1) <;> done)
    | ((refine (hcpS ?_).elim; simp [pkPSt]) <;> done)
    | ((refine (hcpS ?_).elim; simp [wkSt, healToQ]) <;> done)
    | ((refine (hcpS ?_).elim; simp [spSt]) <;> done)
    | ((refine (hcpS ?_).elim; simp [spSt, alSt]) <;> done)
    | ((rw [h0] at *; contradiction) <;> done)

variable {s : LSt}

/-! ## Safety -/

/-- **DB1**: a lent or quarantined buffer has its pages. -/
theorem LDB1 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : LReach C D Y s) {a : Nat}
    (hl : s.bs a = BL.lent ∨ s.bs a = BL.quar) : s.dlive a := by
  refine ((DLInv.ofReach hf4 hf5 h).live a).mpr ?_
  rcases hl with hl | hl <;> rw [hl] <;> simp

/-- **DB2**: a held buffer has its pages, and its holder names the current incarnation; a
buffer has at most one holder. -/
theorem LDB2 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : LReach C D Y s) {p : Pos}
    {a g : Nat} (ho : s.own p = some (a, g)) :
    s.dlive a ∧ g = s.gen a ∧ ∀ q g', s.own q = some (a, g') → q = p := by
  have J := DLInv.ofReach hf4 hf5 h
  refine ⟨(J.live a).mpr ?_, J.hold p a g ho, fun q g' hq => J.uniq q p a g' g hq ho⟩
  rcases J.held_bs ho with h1 | h1 <;> rw [h1] <;> simp

/-- **A device can write only a lent, quarantined, or vouched free buffer** (a device write
needs the mapping): never a pooled or returned buffer, and never an enforced buffer after its
take-back. -/
theorem mapped_target (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : LReach C D Y s) {a : Nat}
    (hm : s.mapped a) :
    s.bs a = BL.lent ∨ s.bs a = BL.quar ∨ (s.bs a = BL.free ∧ Y.vouched a = true) :=
  (DLInv.ofReach hf4 hf5 h).map a hm

/-- **After a shrink (or a reclaim) a device write faults**: a pooled or returned buffer is
not mapped, so no device write step on it is enabled. -/
theorem shrink_fault (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : LReach C D Y s) {a : Nat}
    (hb : s.bs a = BL.pool ∨ s.bs a = BL.dead) :
    ¬ s.mapped a ∧ ∀ l s' f v, LStep C D Y s l s' →
      s' = { s with dat := upd s.dat a (upd (s.dat a) f v) } → s.mapped a → False := by
  have hn : ¬ s.mapped a := fun hm => by
    rcases mapped_target hf4 hf5 h hm with h1 | h1 | ⟨h1, _⟩ <;> rcases hb with h2 | h2 <;>
      rw [h1] at h2 <;> cases h2
  exact ⟨hn, fun _ _ _ _ _ _ hm => hn hm⟩

/-! ## Footprint, quarantine -/

/-- **Footprint of device memory**: every allocated buffer is held, lent, quarantined, on the
free list, or free and unheld (garbage, reclaimed within two cycles by `reclaim_2`); the free
list holds at most `K` buffers. -/
theorem footprint (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : LReach C D Y s) :
    (∀ a, s.dlive a → (∃ p g, s.own p = some (a, g)) ∨ s.bs a = BL.lent ∨ s.bs a = BL.quar ∨
      a ∈ s.pool ∨ (s.bs a = BL.free ∧ ∀ p g, s.own p ≠ some (a, g))) ∧
    s.pool.length ≤ Y.K ∧ s.pool.Nodup := by
  have J := DLInv.ofReach hf4 hf5 h
  refine ⟨fun a hd => ?_, J.plen, J.nodup⟩
  have hb := (J.live a).mp hd
  by_cases hh : ∃ p g, s.own p = some (a, g)
  · exact .inl hh
  · right
    cases e : s.bs a with
    | free => exact .inr (.inr (.inr ⟨rfl, fun p g h => hh ⟨p, g, h⟩⟩))
    | lent => exact .inl rfl
    | quar => exact .inr (.inl rfl)
    | pool => exact .inr (.inr (.inl ((J.poolm a).mp e)))
    | dead => exact absurd e hb

/-- How one step can change a buffer's incarnation and state. -/
theorem drec_gen (s : LSt) (a b : Nat) :
    (if s.bs b = BL.lent ∧ Y.vouched b = true then
        { s with bs := upd s.bs b BL.quar
                 nq := s.nq + 1 }
      else relS Y s b).gen a = s.gen a := by
  split
  · rfl
  · unfold relS; split <;> rfl

theorem step_shape {s s' : LSt} {l : Lbl} (J : DLInv C Y s) (hst : LStep C D Y s l s') (a : Nat) :
    (s'.gen a = s.gen a + 1 ∧ (s.bs a = BL.dead ∨ s.bs a = BL.pool)) ∨
    (s'.gen a = s.gen a ∧ (s'.bs a = s.bs a ∨
      ((s.bs a = BL.free ∨ s.bs a = BL.lent) ∧ (s'.bs a = BL.quar → Y.vouched a = true)) ∨
      (s.bs a = BL.pool ∧ s'.bs a = BL.dead))) := by
  cases hst with
  | base => exact .inr ⟨rfl, .inl rfl⟩
  | dnew t j b _ _ hb =>
    by_cases e : a = b
    · subst e; left; simp [upd]; exact hb
    · right; simp [upd, e]
  | dmv => exact .inr ⟨rfl, .inl rfl⟩
  | ddrop => exact .inr ⟨rfl, .inl rfl⟩
  | tdrop => exact .inr ⟨rfl, .inl rfl⟩
  | dacc => exact .inr ⟨rfl, .inl rfl⟩
  | lend1 => exact .inr ⟨rfl, .inl rfl⟩
  | take1 => exact .inr ⟨rfl, .inl rfl⟩
  | dwr => exact .inr ⟨rfl, .inl rfl⟩
  | lend2 t c lst n b g hk ho =>
    by_cases e : a = b
    · subst e; right; refine ⟨rfl, .inr (.inl ⟨.inl (J.lkL t c lst n a g hk ho), ?_⟩)⟩
      simp [upd]
    · right; simp [upd, e]
  | take2 t c j b g hk ho =>
    by_cases e : a = b
    · subst e; right; refine ⟨rfl, .inr (.inl ⟨.inr (J.lkT t c j a g hk ho), ?_⟩)⟩
      simp [upd]
    · right; simp [upd, e]
  | drec b he =>
    right
    by_cases e : a = b
    · subst e
      refine ⟨drec_gen s a a, .inr (.inl ⟨he.2.1, ?_⟩)⟩
      split
      · next hv => intro _; exact hv.2
      · unfold relS; split <;> simp [upd]
    · refine ⟨drec_gen s a b, .inl ?_⟩
      split
      · simp [upd, e]
      · unfold relS; split <;> simp [upd, e]
  | dshrink b hp =>
    by_cases e : a = b
    · subst e; right; exact ⟨rfl, .inr (.inr ⟨hp, by simp [upd]⟩)⟩
    · right; simp [upd, e]

/-- **Quarantine is for ever, and counted**: the counter only grows, and a quarantined buffer
stays quarantined (and allocated, by `LDB1`). -/
theorem quar_perm {s s' : LSt} {l : Lbl} (J : DLInv C Y s) (hst : LStep C D Y s l s') {a : Nat}
    (hq : s.bs a = BL.quar) : s.nq ≤ s'.nq ∧ s'.bs a = BL.quar := by
  refine ⟨?_, ?_⟩
  · cases hst with
    | drec b _ =>
      split
      · exact Nat.le_succ _
      · unfold relS; split <;> exact Nat.le_refl _
    | _ => exact Nat.le_refl _
  · rcases step_shape J hst a with ⟨_, h | h⟩ | ⟨_, h | ⟨h | h, _⟩ | ⟨h, _⟩⟩ <;>
      first | (rw [hq] at h; cases h) | (rw [h]; exact hq)

/-! ## Reclaim within two cycles -/

theorem cyc_mono_ep {e e' : Nat} (h : e ≤ e') : cyc e ≤ cyc e' := DLInv.cyc_mono h


section drecLemmas
variable (s : LSt) (b : Nat)
theorem drec_own : (if s.bs b = BL.lent ∧ Y.vouched b = true then
        { s with bs := upd s.bs b BL.quar
                 nq := s.nq + 1 }
      else relS Y s b).own = s.own := by
  split
  · rfl
  · unfold relS; split <;> rfl
theorem drec_stamp : (if s.bs b = BL.lent ∧ Y.vouched b = true then
        { s with bs := upd s.bs b BL.quar
                 nq := s.nq + 1 }
      else relS Y s b).stamp = s.stamp := by
  split
  · rfl
  · unfold relS; split <;> rfl
theorem drec_dmark : (if s.bs b = BL.lent ∧ Y.vouched b = true then
        { s with bs := upd s.bs b BL.quar
                 nq := s.nq + 1 }
      else relS Y s b).dmark = s.dmark := by
  split
  · rfl
  · unfold relS; split <;> rfl
theorem drec_h : (if s.bs b = BL.lent ∧ Y.vouched b = true then
        { s with bs := upd s.bs b BL.quar
                 nq := s.nq + 1 }
      else relS Y s b).h = s.h := by
  split
  · rfl
  · unfold relS; split <;> rfl
theorem drec_bs_ne {a : Nat} (e : a ≠ b) : (if s.bs b = BL.lent ∧ Y.vouched b = true then
        { s with bs := upd s.bs b BL.quar
                 nq := s.nq + 1 }
      else relS Y s b).bs a = s.bs a := by
  split
  · simp [upd, e]
  · unfold relS; split <;> simp [upd, e]
theorem drec_bs_eq :
    ((if s.bs b = BL.lent ∧ Y.vouched b = true then
        { s with bs := upd s.bs b BL.quar
                 nq := s.nq + 1 }
      else relS Y s b).bs b = BL.quar ∧ Y.vouched b = true) ∨ (if s.bs b = BL.lent ∧ Y.vouched b = true then
        { s with bs := upd s.bs b BL.quar
                 nq := s.nq + 1 }
      else relS Y s b).bs b = BL.pool ∨ (if s.bs b = BL.lent ∧ Y.vouched b = true then
        { s with bs := upd s.bs b BL.quar
                 nq := s.nq + 1 }
      else relS Y s b).bs b = BL.dead := by
  split
  · next hv => exact .inl ⟨by simp [upd], hv.2⟩
  · unfold relS; split
    · exact .inr (.inl (by simp [upd]))
    · exact .inr (.inr (by simp [upd]))
end drecLemmas

theorem isH1_same {x y : LSt} (he : y.h = x.h) (h : IsH1 x y) : False := by
  obtain ⟨h0, h1⟩ := h; rw [he, h0] at h1; cases h1

/-- An H1 step is a heap step, and with sweep completeness nothing is eligible before it. -/
theorem h1_guard {x y : LSt} {l : Lbl} (hst : LStep C D Y x l y) (hh : IsH1 x y)
    (hsw : Y.swc = true) : ∀ b, ¬ Elig x b := by
  cases hst with
  | base _ h' _ _ hg => exact hg hsw hh.1 hh.2
  | drec b _ => exact (isH1_same (drec_h x b) hh).elim
  | _ => exact (isH1_same rfl hh).elim

/-- One step from a state in which buffer `a` is free or lent and has no holder. -/
theorem unheld_step {x y : LSt} {l : Lbl} (J : DLInv C Y x) (I : Inv C x.h) {a : Nat}
    (hu : ∀ p g, x.own p ≠ some (a, g)) (hb : x.bs a = BL.free ∨ x.bs a = BL.lent)
    (hst : LStep C D Y x l y) :
    y.gen a = x.gen a ∧
    ((y.bs a = BL.pool ∨ y.bs a = BL.dead ∨ (y.bs a = BL.quar ∧ Y.vouched a = true)) ∨
     ((∀ p g, y.own p ≠ some (a, g)) ∧ y.stamp a = x.stamp a ∧ y.bs a = x.bs a ∧
      ((¬ x.dmark a ∨ IsH1 x y) → ¬ y.dmark a))) := by
  have hfrom : ∀ (o : Pos → Option (Nat × Nat)),
      (∀ r z, o r = some z → ∃ r', r'.thr = r.thr ∧ x.own r' = some z) →
      ∀ p g, o p ≠ some (a, g) := fun o ho p g h => by
    obtain ⟨r', _, h'⟩ := ho p _ h; exact hu r' g h'
  have hsame : ∀ (hy : y.h = x.h) (hd : y.dmark a = x.dmark a),
      (¬ x.dmark a ∨ IsH1 x y) → ¬ y.dmark a := fun hy hd hc => by
    rw [hd]; rcases hc with hc | hc
    · exact hc
    · exact (isH1_same hy hc).elim
  cases hst with
  | base _ h' hs hp _ =>
    refine ⟨rfl, .inr ⟨hu, rfl, rfl, ?_⟩⟩
    intro hc hd
    rcases hd with ⟨hd, hn⟩ | ⟨_, p, g, _, _, ho⟩
    · rcases hc with hc | ⟨h0, h1⟩
      · exact hc hd
      · have he := hs.h1_ep h0 h1
        have hnm : ¬ isMark x.h.ep := fun hm => by
          rcases I.ep.parity.mpr hm with h | h | h | h <;> rw [h0] at h <;> cases h
        exact hn ⟨by omega, by rw [he]; simp only [isMark] at hnm ⊢; omega⟩
    · exact hu p g ho
  | dnew t j b _ _ hbb =>
    have hab : a ≠ b := by
      rintro rfl; rcases hb with h | h <;> rcases hbb with h' | h' <;> rw [h] at h' <;> cases h'
    refine ⟨by simp [upd, hab], .inr ⟨?_, by simp [upd, hab], by simp [upd, hab],
      hsame rfl (by split <;> simp [upd, hab])⟩⟩
    intro p g h
    by_cases e : p = .sl t j
    · subst e; simp at h; exact hab h.1.symm
    · simp [upd, e] at h; exact hu p g h
  | dmv t i j =>
    exact ⟨rfl, .inr ⟨hfrom _ (DLInv.ho_mvO rfl), rfl, rfl, hsame rfl rfl⟩⟩
  | ddrop => exact ⟨rfl, .inr ⟨hfrom _ DLInv.ho_none, rfl, rfl, hsame rfl rfl⟩⟩
  | tdrop => exact ⟨rfl, .inr ⟨hfrom _ DLInv.ho_none, rfl, rfl, hsame rfl rfl⟩⟩
  | dacc => exact ⟨rfl, .inr ⟨hu, rfl, rfl, hsame rfl rfl⟩⟩
  | dwr => exact ⟨rfl, .inr ⟨hu, rfl, rfl, hsame rfl rfl⟩⟩
  | lend1 t i n b g =>
    exact ⟨rfl, .inr ⟨hfrom _ (DLInv.ho_mvO (p := .sl t i) (q := .lf t) rfl), rfl, rfl,
      hsame rfl rfl⟩⟩
  | take1 t n j b g =>
    exact ⟨rfl, .inr ⟨hfrom _ (DLInv.ho_mvO (p := .tk t n) (q := .lf t) rfl), rfl, rfl,
      hsame rfl rfl⟩⟩
  | lend2 t c lst n b g hk ho =>
    have hab : a ≠ b := by rintro rfl; exact hu _ _ ho
    exact ⟨rfl, .inr ⟨hfrom _ (DLInv.ho_mvO (p := .lf t) (q := .tk t n) rfl), by simp [upd, hab],
      by simp [upd, hab], hsame rfl rfl⟩⟩
  | take2 t c j b g hk ho =>
    have hab : a ≠ b := by rintro rfl; exact hu _ _ ho
    exact ⟨rfl, .inr ⟨hfrom _ (DLInv.ho_mvO (p := .lf t) (q := .sl t j) rfl), by simp [upd, hab],
      by simp [upd, hab], hsame rfl (by split <;> simp [upd, hab])⟩⟩
  | drec b he =>
    refine ⟨drec_gen x a b, ?_⟩
    by_cases e : a = b
    · subst e; left
      rcases drec_bs_eq (Y := Y) x a with h | h | h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)
    · right
      refine ⟨by rw [drec_own]; exact hu, by rw [drec_stamp], drec_bs_ne x b e, ?_⟩
      exact hsame (drec_h x b) (by rw [drec_dmark])
  | dshrink b hp =>
    have hab : a ≠ b := by rintro rfl; rcases hb with h | h <;> rw [h] at hp <;> cases hp
    exact ⟨rfl, .inr ⟨fun p g h => hu p g h, by rfl, by simp [upd, hab], hsame rfl rfl⟩⟩

/-- Reclaimed, quarantined, or recreated: incarnation `g0` of buffer `a` is gone. -/
def DoneL (Y : DLCfg) (g0 a : Nat) (x : LSt) : Prop :=
  g0 ≤ x.gen a ∧ (g0 < x.gen a ∨ x.bs a = BL.pool ∨ x.bs a = BL.dead ∨
    (x.bs a = BL.quar ∧ Y.vouched a = true))

theorem done_step {x y : LSt} {l : Lbl} (J : DLInv C Y x) (hst : LStep C D Y x l y)
    {g0 a : Nat} (hd : DoneL Y g0 a x) : DoneL Y g0 a y := by
  obtain ⟨hle, hd⟩ := hd
  rcases step_shape J hst a with ⟨hg, _⟩ | ⟨hg, hb | ⟨hb, hq⟩ | ⟨hp, hdd⟩⟩
  · exact ⟨by omega, .inl (by omega)⟩
  · unfold DoneL; rw [hg, hb]; exact ⟨hle, hd⟩
  · unfold DoneL; rw [hg]; refine ⟨hle, ?_⟩
    rcases hd with h | h | h | ⟨h, _⟩
    · exact .inl h
    all_goals (rcases hb with h' | h' <;> rw [h'] at h <;> cases h)
  · unfold DoneL; rw [hg]; exact ⟨hle, by
      rcases hd with h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl hdd))
      · rw [hp] at h; cases h
      · rw [hp] at h; exact absurd h.1 (by simp)⟩

/-- Waiting for reclaim: unheld, same incarnation and stamp, free or lent. -/
def W0 (g0 st0 a : Nat) (x : LSt) : Prop :=
  (∀ p g, x.own p ≠ some (a, g)) ∧ x.gen a = g0 ∧ x.stamp a = st0 ∧
  (x.bs a = BL.free ∨ x.bs a = BL.lent)

theorem ep_le {x y : LSt} {l : Lbl} (hst : LStep C D Y x l y) : x.h.ep ≤ y.h.ep := by
  rcases hst.heap with he | hs
  · rw [he]; exact Nat.le_refl _
  · rcases hs.ep_cases with he | ⟨he, _⟩ <;> omega

/-- **Reclaim within two cycles** (sweep completeness): a buffer that no thread holds (no
device slot, token or leaf names it) is reclaimed by the end of the second H1 of any run that
follows: recreated, returned to the pool or the heap, or (lent, vouched) quarantined. -/
theorem reclaim_2 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hsw : Y.swc = true) {s s' : LSt}
    {n : Nat} (h : LReach C D Y s) (hr : LRunC C D Y s s' n) (hn : 2 ≤ n) {a : Nat}
    (hu : ∀ p g, s.own p ≠ some (a, g)) :
    s.gen a < s'.gen a ∨ s'.bs a = BL.pool ∨ s'.bs a = BL.dead ∨
      (s'.bs a = BL.quar ∧ Y.vouched a = true) := by
  have J0 := DLInv.ofReach hf4 hf5 h
  let g0 := s.gen a
  let st0 := s.stamp a
  have key : ∀ x m, LRunC C D Y s x m → LReach C D Y x ∧ (DoneL Y g0 a x ∨ W0 g0 st0 a x) ∧
      (1 ≤ m → DoneL Y g0 a x ∨ (W0 g0 st0 a x ∧ ¬ x.dmark a ∧ st0 < cyc x.h.ep)) ∧
      (2 ≤ m → DoneL Y g0 a x) := by
    intro x m hrx
    induction hrx with
    | refl =>
      refine ⟨h, ?_, fun h => by omega, fun h => by omega⟩
      cases e : s.bs a with
      | free => exact .inr ⟨hu, rfl, rfl, .inl e⟩
      | lent => exact .inr ⟨hu, rfl, rfl, .inr e⟩
      | quar => exact .inl ⟨Nat.le_refl _, .inr (.inr (.inr ⟨e, J0.qv a e⟩))⟩
      | pool => exact .inl ⟨Nat.le_refl _, .inr (.inl e)⟩
      | dead => exact .inl ⟨Nat.le_refl _, .inr (.inr (.inl e))⟩
    | @step x y l m _ hst ih =>
      obtain ⟨hR, h0, h1, h2⟩ := ih
      have J := DLInv.ofReach hf4 hf5 hR
      have I := Inv.ofReach hf4 hf5 hR.heap
      have hR' := hR.step hst
      by_cases hd : DoneL Y g0 a x
      · have hd' := done_step J hst hd
        exact ⟨hR', .inl hd', fun _ => .inl hd', fun _ => hd'⟩
      have hw : W0 g0 st0 a x := h0.resolve_left hd
      obtain ⟨hux, hgx, hsx, hbx⟩ := hw
      obtain ⟨hg, hres⟩ := unheld_step J I hux hbx hst
      rcases hres with hres | ⟨huy, hsy, hby, hdm⟩
      · have hd' : DoneL Y g0 a y := ⟨by omega, by
          rcases hres with h | h | h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))⟩
        exact ⟨hR', .inl hd', fun _ => .inl hd', fun _ => hd'⟩
      have hw' : W0 g0 st0 a y := ⟨huy, by omega, by rw [hsy, hsx], by rw [hby]; exact hbx⟩
      have hle := cyc_mono_ep (ep_le hst)
      by_cases hh : IsH1 x y
      · simp only [hh, if_true]
        have hnotW1 : m = 0 := by
          refine Classical.byContradiction fun hm => ?_
          rcases h1 (by omega) with h | ⟨_, hdx, hlt⟩
          · exact hd h
          · exact h1_guard hst hh hsw a ⟨by rw [hh.1]; simp [inS], hbx, hdx, by omega⟩
        subst hnotW1
        refine ⟨hR', .inr hw', fun _ => .inr ⟨hw', hdm (.inr hh), ?_⟩, fun h => by omega⟩
        obtain ⟨hc0, hc1⟩ := hh
        rcases hst.heap with he | hs
        · rw [he, hc0] at hc1; cases hc1
        · have he := hs.h1_ep hc0 hc1
          have hnm : ¬ isMark x.h.ep := fun hm => by
            rcases I.ep.parity.mpr hm with h | h | h | h <;> rw [hc0] at h <;> cases h
          have := J.stle a
          rw [he, cyc_even hnm]; omega
      · simp only [hh, if_false]
        refine ⟨hR', .inr hw', fun hm => ?_, fun hm => absurd (h2 hm) hd⟩
        rcases h1 hm with h | ⟨_, hdx, hlt⟩
        · exact absurd h hd
        · exact .inr ⟨hw', hdm (.inl hdx), by omega⟩
  obtain ⟨_, _, _, hd⟩ := key s' n hr
  obtain ⟨_, hd⟩ := hd hn
  exact hd

/-- In the enforced mode nothing is quarantined: an unheld enforced buffer is recreated or
reclaimed within two cycles. -/
theorem reclaim_2_enforced (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hsw : Y.swc = true)
    {s s' : LSt} {n : Nat} (h : LReach C D Y s) (hr : LRunC C D Y s s' n) (hn : 2 ≤ n)
    {a : Nat} (hv : Y.vouched a = false) (hu : ∀ p g, s.own p ≠ some (a, g)) :
    s.gen a < s'.gen a ∨ s'.bs a = BL.pool ∨ s'.bs a = BL.dead := by
  rcases reclaim_2 hf4 hf5 hsw h hr hn hu with h | h | h | ⟨_, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · rw [hv] at h; cases h

/-! ## T1 to T6 with device buffers present -/

theorem LDT1 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : LSt} {l : Lbl}
    (h : LReach C D Y s) (hst : LStep C D Y s l s') {a : Nat} (ha : l.mu a) :
    s.h.live a ∧ ¬ s.h.moved a ∧
      ((s.h.cp = .copy ∨ s.h.cp = .done) → s.h.ev (C.reg a) → s.h.rs a = .pinned) := by
  cases hst with
  | base _ h' hs _ _ => exact T1 hf4 hf5 h.heap hs ha
  | _ => exact False.elim ha

theorem LDT2 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : LSt} (h : LReach C D Y s) :
    (∀ x, Rch C s.h x → s.h.live x) ∧
    (postMark s.h → ∀ x, Rch C s.h x → s.h.mark x ∨ s.h.young (C.reg x)) ∧
    ((s.h.cp = .ended ∨ s.h.cp = .chosen) → ∀ x, Rch C s.h x → s.h.mark x) :=
  T2 hf4 hf5 h.heap

theorem LDT3 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : LSt} (h : LReach C D Y s)
    {t i j a1 e1 o1 a2 e2 o2 : Nat}
    (hr : s.h.runs C t) (hi : ¬ s.h.deep t i) (hj : ¬ s.h.deep t j)
    (h1 : s.h.slot t i = .ptr a1 e1 o1) (h2 : s.h.slot t j = .ptr a2 e2 o2) :
    s.h.oid a1 = o1 ∧ s.h.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) :=
  T3 hf4 hf5 h.heap hr hi hj h1 h2

theorem LDT4 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : LSt} (h : LReach C D Y s)
    (h2 : s.h.rstage = 2) (hra : ∀ t, t < C.nt → s.h.rack t)
    (hc : ∀ c, c < C.nc → s.h.cnt c = s.h.r0 c) (hcc : s.h.ccnt = s.h.rc0) :
    (∀ x, Rch C s.h x → s.h.mark x) ∧ noSlow s.h ∧ entMarked C s.h :=
  T4 hf4 hf5 h.heap h2 hra hc hcc

theorem LDT5 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : LSt} {l : Lbl}
    (h : LReach C D Y s) (hst : LStep C D Y s l s') {a : Nat}
    (ha : l.mu a ∨ l.co a ∨ l.hd a) : s.h.live a := by
  cases hst with
  | base _ h' hs _ _ => exact T5 hf4 hf5 h.heap hs ha
  | _ => rcases ha with h | h | h <;> exact False.elim h

theorem LDT6 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : LSt} (h : LReach C D Y s) {t : Nat}
    {hh : Bool} {a f j : Nat} {sr : Ref} {x e o : Nat}
    (hp : s.h.pc t hh = .slow a f j sr (.ptr x e o)) :
    (s.h.seen t + 1 = s.h.ep ∨ s.h.seen t = s.h.ep) ∧
    (∀ m : Nat → Nat, slSt C { s.h with seen := m } t hh a f j sr x e o =
      { slSt C s.h t hh a f j sr x e o with seen := m }) ∧
    Inv C (slSt C s.h t hh a f j sr x e o) :=
  T6 hf4 hf5 (Inv.ofReach hf4 hf5 h.heap) hp

end Binman
