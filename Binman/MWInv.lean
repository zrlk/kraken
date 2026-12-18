import Binman.MWStep
import Binman.Theorems

/-! # Several tracing workers: the invariant

`InvMW`: the base invariants hold of the base state, every worker's view satisfies the scan
invariant `ScanInv`, no two workers scan the same object (the claim), and the ghost total
`ccnt` is the collector's counter plus the sum of the worker counters (likewise `rc0` for the
values read at the round's start). The lemmas:
* commute (`Step.setW`, MWStep.lean): a plain base step is a step from every view;
* own step: a worker step is the base scan step on its own view;
* cross: a worker step keeps another worker's `ScanInv`; by the claim, it writes, marks and
  dequeues only its own object;
* counters: when no worker counter and not the collector's moved since the round's start,
  the total did not move, which is the base `rE5`'s guard. -/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design} {nw : Nat}

/-! ## Sums -/

theorem sumTo_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_zero (n : Nat) : sumTo (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]

theorem sumTo_upd_succ {f : Nat → Nat} {w n : Nat} (hw : w < n) :
    sumTo (upd f w (f w + 1)) n = sumTo f n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases h : w = n
    · rw [sumTo_congr (g := f) (fun i hi => upd_ne _ _ (by omega)), h, upd_same]; omega
    · rw [ih (by omega), upd_ne _ _ (Ne.symm h)]; omega

/-! ## The scan state put into a state -/

theorem Inv.setW {s : St} (I : Inv C s) (k : WScan) : Inv C (s.setW k) := by
  have E := I.ep; have R := I.r
  exact ⟨by epcopy E, by rcopy R⟩

theorem TInv.setW {s : St} (T : TInv C s) (k : WScan) : TInv C (s.setW k) := T

section scC
variable (s : St) (x f : Nat) (v : Ref)
theorem scC_pc : (scC s x f v).pc = s.pc := by unfold scC; split <;> rfl
theorem scCm_cp : (scC s x f v).cp = s.cp := by unfold scC; split <;> rfl
theorem scCm_ep : (scC s x f v).ep = s.ep := by unfold scC; split <;> rfl
theorem scCm_live : (scC s x f v).live = s.live := by unfold scC; split <;> rfl
theorem scCm_mark : (scC s x f v).mark = s.mark := by unfold scC; split <;> rfl
theorem scC_sc : (scC s x f v).sc = s.sc := by unfold scC; split <;> rfl
theorem scC_rc0 : (scC s x f v).rc0 = s.rc0 := by unfold scC; split <;> rfl
theorem scC_q {y : Nat} (h : s.q y) : (scC s x f v).q y := by
  unfold scC; split
  · exact Or.inl h
  · exact h
theorem scC_fld {y : Nat} (h : y ≠ x) : (scC s x f v).fld y = s.fld y := by
  unfold scC; split
  · exact upd_ne _ _ h
  · rfl
theorem scC_ccnt : (scC s x f v).ccnt =
    if v.good s.ep = false ∧ s.fld x f = v then s.ccnt + 1 else s.ccnt := by
  unfold scC; split <;> simp_all
end scC

/-- Dequeue an object that is not under scan. -/
theorem ScanInv.dq {s : St} (S : ScanInv C s) {x : Nat} (hx : ∀ y, s.sc = some y → y ≠ x) :
    ScanInv C { s with q := upd s.q x False } :=
  scan_write S S.fnull S.vslow S.vheal rfl rfl rfl rfl rfl (fun _ h => h)
    (fun y hy => ⟨by show upd s.q x False y; rw [upd_ne _ _ (hx y hy)]; exact (S.scan y hy).2.1,
      (S.scan y hy).2.2.1⟩)
    (fun _ _ _ => .inl rfl)

/-! ## The invariant -/

/-- The invariant of the system with `nw` tracing workers. -/
structure InvMW (C : Cfg) (nw : Nat) (S : SW) : Prop where
  inv : Inv C S.s
  tinv : TInv C S.s
  scan : ScanInv C S.s
  sc0 : S.s.sc = none
  view : ∀ w, w < nw → ScanInv C (S.view w)
  claim : ∀ w w' x, w < nw → w' < nw → w ≠ w' → (S.ws w).sc = some x → (S.ws w').sc ≠ some x
  cc : S.s.ccnt = S.cb + sumTo S.wc nw
  rc : S.s.rc0 = S.cb0 + sumTo S.wr0 nw

theorem InvMW.init : InvMW C nw initMW :=
  ⟨Inv.ofInit, fun _ h => h, ScanInv.ofInit, rfl, fun _ _ => ScanInv.ofInit,
    (by intro _ _ _ _ _ _ h; simp [initMW, WScan.idle] at h),
    (by simp [initMW, Binman.init, sumTo_zero]), (by simp [initMW, Binman.init, sumTo_zero])⟩

/-- A worker's view after an update of its own scan state, and of another's. -/
theorem view_upd_same (S : SW) (w : Nat) (k : WScan) (s' : St) :
    ({ S with s := s', ws := upd S.ws w k } : SW).view w = s'.setW k := by
  simp [SW.view, upd_same]

theorem view_upd_ne (S : SW) {w w' : Nat} (k : WScan) (s' : St) (h : w' ≠ w) :
    ({ S with s := s', ws := upd S.ws w k } : SW).view w' = s'.setW (S.ws w') := by
  simp [SW.view, upd_ne _ _ h]

/-- **cross**: the scan facts of a worker that scans an object other than the one written,
marked or dequeued. -/
theorem ScanInv.cross {s s' : St} (S : ScanInv C s) (hfn : ∀ x f, C.nf ≤ f → s'.fld x f = .null)
    (hpc : s'.pc = s.pc) (hsc : s'.sc = s.sc) (hsd : s'.sd = s.sd) (hcr : s'.cr = s.cr)
    (hcp : s'.cp = s.cp) (hep : s'.ep = s.ep) (hl : s'.live = s.live)
    (hscan : ∀ y, s.sc = some y → s'.q y ∧ ¬ s'.mark y)
    (hfld : ∀ y, s.sc = some y → s'.fld y = s.fld y) : ScanInv C s' :=
  scan_write S hfn (by rw [hpc]; exact S.vslow) (by rw [hpc]; exact S.vheal) hsc hsd hcp hep hcr
    (fun a h => by rw [hl]; exact h) hscan (fun y g hy => .inl (by rw [hfld y hy]))

theorem InvMW.step (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S S' : SW}
    {l : Lbl} (J : InvMW C nw S) (h : StepMW C D nw S l S') : InvMW C nw S' := by
  have Iv : ∀ w, Inv C (S.view w) := fun w => J.inv.setW (S.ws w)
  have Tv : ∀ w, TInv C (S.view w) := fun w => J.tinv.setW (S.ws w)
  cases h with
  | base l s' cb' hst hP hcc =>
    refine ⟨Inv.step hf4 hf5 J.inv J.scan J.tinv hst, TInv.step J.tinv hst,
      ScanInv.step J.inv.ep J.inv.r J.scan hst, by rw [hP.sc]; exact J.sc0, fun w hw => ?_,
      J.claim, ?_, ?_⟩
    · have h' := hst.setW hP hfs J.sc0 J.inv.ep.stage (S.ws w)
      exact ScanInv.step (Iv w).ep (Iv w).r (J.view w hw) h'
    · show s'.ccnt = cb' + sumTo S.wc nw
      have := J.cc; omega
    · show s'.rc0 = S.cb0 + sumTo S.wr0 nw
      rw [hP.rc0]; exact J.rc
  | wM w x hw _ hcp hq hid hcl =>
    by_cases hm : S.s.mark x
    · simp only [hm, ↓reduceIte]
      have hst : Step C D S.s { co := fun y => y = x } { S.s with q := upd S.s.q x False } := by
        have := Step.trM (C := C) (D := D) S.s x hfs hcp hq J.sc0
        simp only [hm, ↓reduceIte] at this; exact this
      refine ⟨Inv.step hf4 hf5 J.inv J.scan J.tinv hst, TInv.step J.tinv hst,
        ScanInv.step J.inv.ep J.inv.r J.scan hst, J.sc0, fun w' hw' => ?_, J.claim, J.cc, J.rc⟩
      exact ScanInv.dq (J.view w' hw') (fun y hy hyx => (J.view w' hw').scan y hy |>.2.2.1 (hyx ▸ hm))
    · simp only [hm, ↓reduceIte]
      have hst := Step.trM (C := C) (D := D) (S.view w) x hfs hcp hq hid
      have hm' : ¬ (S.view w).mark x := hm
      simp only [hm', ↓reduceIte] at hst
      refine ⟨J.inv, J.tinv, J.scan, J.sc0, fun w' hw' => ?_, ?_, J.cc, J.rc⟩
      · by_cases he : w' = w
        · rw [he]; simp only [SW.view, upd_same]
          exact ScanInv.step (Iv w).ep (Iv w).r (J.view w hw) hst
        · simp only [SW.view, upd_ne _ _ he]; exact J.view w' hw'
      · intro a b y ha hb hab hya
        dsimp only at hya ⊢
        by_cases haw : a = w
        · subst haw
          rw [upd_same] at hya
          have hyx : y = x := by cases hya; rfl
          subst hyx
          rw [upd_ne _ _ (Ne.symm hab)]; exact hcl b hb
        · rw [upd_ne _ _ haw] at hya
          by_cases hbw : b = w
          · subst hbw; rw [upd_same]
            intro hxy; cases hxy; exact hcl a ha hya
          · rw [upd_ne _ _ hbw]; exact J.claim a b y ha hb hab hya
  | wR w x f hw _ hsc hf hsd hcr =>
    have hst := Step.trR (C := C) (D := D) (S.view w) x f hfs hsc hf hsd hcr
    have hws : ∀ a, (upd S.ws w ({ S.view w with cr := some (f, S.s.fld x f) } : St).getW a).sc =
        (S.ws a).sc := by
      intro a; by_cases ha : a = w
      · subst ha; rw [upd_same]; rfl
      · rw [upd_ne _ _ ha]
    refine ⟨J.inv, J.tinv, J.scan, J.sc0, fun w' hw' => ?_, ?_, J.cc, J.rc⟩
    · by_cases he : w' = w
      · rw [he]; simp only [SW.view, upd_same]
        exact ScanInv.step (Iv w).ep (Iv w).r (J.view w hw) hst
      · simp only [SW.view, upd_ne _ _ he]; exact J.view w' hw'
    · intro a b y ha hb hab
      dsimp only; rw [hws a, hws b]; exact J.claim a b y ha hb hab
  | wC w x f v hw _ hsc hcr =>
    have hst := Step.trC (C := C) (D := D) (S.view w) x f v hfs hsc hcr
    have Ir := Inv.step hf4 hf5 (Iv w) (J.view w hw) (Tv w) hst
    have Sr := ScanInv.step (Iv w).ep (Iv w).r (J.view w hw) hst
    have Tr := TInv.step (Tv w) hst
    have hpc := scC_pc (S.view w) x f v
    have hws : ∀ a, (upd S.ws w (scC (S.view w) x f v).getW a).sc = (S.ws a).sc := by
      intro a; by_cases ha : a = w
      · subst ha; rw [upd_same]; exact scC_sc _ _ _ _
      · rw [upd_ne _ _ ha]
    refine ⟨Ir.setW _, Tr.setW _, ?_, J.sc0, fun w' hw' => ?_, ?_, ?_, ?_⟩
    · exact ScanInv.noscan (s' := (scC (S.view w) x f v).setW S.s.getW) J.scan Sr.fnull hpc J.sc0
        (J.scan.crn J.sc0)
    · by_cases he : w' = w
      · rw [he]; simp only [SW.view, upd_same]; exact Sr
      · simp only [SW.view, upd_ne _ _ he]
        have hyx : ∀ y, (S.ws w').sc = some y → y ≠ x := fun y hy hyx =>
          J.claim w w' x hw hw' (Ne.symm he) hsc (hyx ▸ hy)
        exact ScanInv.cross (J.view w' hw') Sr.fnull hpc rfl rfl rfl
          (scCm_cp _ _ _ _) (scCm_ep _ _ _ _) (scCm_live _ _ _ _)
          (fun y hy => ⟨scC_q _ _ _ _ ((J.view w' hw').scan y hy).2.1,
            by show ¬ (scC (S.view w) x f v).mark y; rw [scCm_mark]
               exact ((J.view w' hw').scan y hy).2.2.1⟩)
          (fun y hy => scC_fld _ _ _ _ (hyx y hy))
    · intro a b y ha hb hab
      dsimp only; rw [hws a, hws b]; exact J.claim a b y ha hb hab
    · show (scC (S.view w) x f v).ccnt = S.cb + sumTo (if v.good S.s.ep = false ∧ S.s.fld x f = v
        then upd S.wc w (S.wc w + 1) else S.wc) nw
      rw [scC_ccnt]
      by_cases hcd : v.good S.s.ep = false ∧ S.s.fld x f = v
      · have hcd' : v.good (S.view w).ep = false ∧ (S.view w).fld x f = v := hcd
        simp only [hcd, hcd', ↓reduceIte, and_self]
        rw [sumTo_upd_succ hw]; have := J.cc; show S.s.ccnt + 1 = _; omega
      · have hcd' : ¬ (v.good (S.view w).ep = false ∧ (S.view w).fld x f = v) := hcd
        simp only [hcd, hcd', ↓reduceIte]; exact J.cc
    · show (scC (S.view w) x f v).rc0 = _
      rw [scC_rc0]; exact J.rc
  | wE w x hw _ hsc hall hcr =>
    have hst := Step.trE (C := C) (D := D) (S.view w) x hfs hsc hall hcr
    have Ir := Inv.step hf4 hf5 (Iv w) (J.view w hw) (Tv w) hst
    have Sr := ScanInv.step (Iv w).ep (Iv w).r (J.view w hw) hst
    have Tr := TInv.step (Tv w) hst
    have hws : ∀ a, a ≠ w → (upd S.ws w (wESt (S.view w) x).getW a).sc = (S.ws a).sc :=
      fun a ha => by rw [upd_ne _ _ ha]
    refine ⟨Ir.setW S.s.getW, Tr.setW S.s.getW,
      ScanInv.noscan (s' := { S.s with mark := upd S.s.mark x True, q := upd S.s.q x False })
        J.scan J.scan.fnull rfl J.sc0 (J.scan.crn J.sc0), J.sc0, fun w' hw' => ?_, ?_,
      J.cc, J.rc⟩
    · by_cases he : w' = w
      · rw [he]; simp only [SW.view, upd_same]; exact Sr
      · simp only [SW.view, upd_ne _ _ he]
        have hyx : ∀ y, (S.ws w').sc = some y → y ≠ x := fun y hy hyx =>
          J.claim w w' x hw hw' (Ne.symm he) hsc (hyx ▸ hy)
        exact ScanInv.cross (J.view w' hw') (J.view w' hw').fnull rfl rfl rfl rfl rfl rfl rfl
          (fun y hy => ⟨by show upd S.s.q x False y; rw [upd_ne _ _ (hyx y hy)]
                           exact ((J.view w' hw').scan y hy).2.1,
            by show ¬ upd S.s.mark x True y; rw [upd_ne _ _ (hyx y hy)]
               exact ((J.view w' hw').scan y hy).2.2.1⟩)
          (fun _ _ => rfl)
    · intro a b y ha hb hab hya
      dsimp only at hya ⊢
      by_cases haw : a = w
      · subst haw; rw [upd_same] at hya; cases hya
      · rw [hws a haw] at hya
        by_cases hbw : b = w
        · subst hbw; rw [upd_same]; intro h; cases h
        · rw [hws b hbw]; exact J.claim a b y ha hb hab hya
  | rSW hcp h0 =>
    have hst := Step.rS (C := C) (D := D) S.s hcp h0
    refine ⟨Inv.step hf4 hf5 J.inv J.scan J.tinv hst, TInv.step J.tinv hst,
      ScanInv.step J.inv.ep J.inv.r J.scan hst, J.sc0, fun w hw => ?_, J.claim, J.cc, J.cc⟩
    exact ScanInv.step (Iv w).ep (Iv w).r (J.view w hw)
      (Step.rS (C := C) (D := D) (S.view w) hcp h0)
  | rE5W h5 h2 hra hc hcb hwc hidle =>
    have hcc : S.s.ccnt = S.s.rc0 := by rw [J.cc, J.rc, hcb, sumTo_congr hwc]
    have hst := Step.rE5 (C := C) (D := D) S.s h5 h2 hra hc hcc J.sc0
    refine ⟨Inv.step hf4 hf5 J.inv J.scan J.tinv hst, TInv.step J.tinv hst,
      ScanInv.step J.inv.ep J.inv.r J.scan hst, J.sc0, fun w hw => ?_, J.claim, J.cc, J.rc⟩
    exact ScanInv.step (Iv w).ep (Iv w).r (J.view w hw)
      (Step.rE5 (C := C) (D := D) (S.view w) h5 h2 hra hc hcc (hidle w hw))

/-- **Outside tracing every step is a base step**: the worker steps and `rSW` need
`cp = trace` (`wM`, `rSW` by their guards; `wR`, `wC`, `wE` through the scan facts of the
worker's view, which shares `cp`), and `rE5W` needs `rstage = 2`, which `EpInv.stage` puts in
tracing. -/
theorem StepMW.base_off_trace {S S' : SW} {l : Lbl} (J : InvMW C nw S) (h : StepMW C D nw S l S')
    (hcp : S.s.cp ≠ .trace) : Step C D S.s l S'.s := by
  cases h with
  | base l s' cb' hst _ _ => exact hst
  | wM w x _ _ hc _ _ _ => exact absurd hc hcp
  | wR w x f hw _ hsc _ _ _ => exact absurd ((J.view w hw).scan x hsc).1 hcp
  | wC w x f v hw _ hsc _ => exact absurd ((J.view w hw).scan x hsc).1 hcp
  | wE w x hw _ hsc _ _ => exact absurd ((J.view w hw).scan x hsc).1 hcp
  | rSW hc _ => exact absurd hc hcp
  | rE5W _ h2 _ _ _ _ _ => exact absurd (J.inv.ep.stage (by rw [h2]; decide)) hcp

/-- Every reachable state of the system with `nw` workers satisfies `InvMW`. -/
theorem InvMW.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (h : ReachMW C D nw S) : InvMW C nw S := by
  induction h with
  | init => exact InvMW.init
  | step _ hst ih => exact ih.step hf4 hf5 hfs hst

end

end Binman
