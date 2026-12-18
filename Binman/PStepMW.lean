import Binman.MWHand
import Binman.Progress

/-!
# Progress with several tracing workers, single steps

Each step of the system with workers is, on the base state, a base step from the base state or
from a worker's view, up to the scan state (`StepMW.bstep`). The measures of the marking
argument (`Binman/PStep.lean`) do not read the scan state, so the base single-step lemmas apply
through their invariant forms. The one new case: a worker's heal that pushes (the base `trC`)
makes the field it heals good, a loss in the measure `BF` (`tr_pushF`).
-/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design} {nw : Nat}

theorem St.setW_of {s : St} {k : WScan} (h1 : s.sc = k.sc) (h2 : s.sd = k.sd) (h3 : s.cr = k.cr) :
    s.setW k = s := by
  unfold St.setW; rw [← h1, ← h2, ← h3]

/-- What a step does to the scan state: none is open, or it is a worker's heal, or it moves no
counter and no field. -/
def BKind (s0 s1 : St) : Prop :=
  s0.sc = none ∨ (∃ x f v, s0.sc = some x ∧ s0.cr = some (f, v) ∧ s1 = scC s0 x f v) ∨
    (s1.cnt = s0.cnt ∧ s1.ccnt = s0.ccnt ∧ s1.fld = s0.fld ∧ s1.live = s0.live ∧
      s1.pc = s0.pc ∧ s1.buf = s0.buf)

/-- **Every step is a base step up to the scan state.** -/
theorem StepMW.bstep (hfs : D.fs = true) {S S' : SW} {l : Lbl} (J : InvMW C nw S)
    (h : StepMW C D nw S l S') :
    ∃ s0 s1 l', Step C D s0 l' s1 ∧ Inv C s0 ∧ ScanInv C s0 ∧ TInv C s0 ∧
      (∃ k, s0 = S.s.setW k) ∧ S'.s = s1.setW S.s.getW ∧ BKind s0 s1 := by
  cases h with
  | base l s' cb' hst hP _ =>
    exact ⟨S.s, s', l, hst, J.inv, J.scan, J.tinv, ⟨S.s.getW, rfl⟩,
      (St.setW_of hP.sc hP.sd hP.cr).symm, .inl J.sc0⟩
  | wM w x hw _ hcp hq hid _ =>
    by_cases hm : S.s.mark x
    · simp only [hm, ↓reduceIte]
      have hst := Step.trM (C := C) (D := D) S.s x hfs hcp hq J.sc0
      simp only [hm, ↓reduceIte] at hst
      exact ⟨_, _, _, hst, J.inv, J.scan, J.tinv, ⟨S.s.getW, rfl⟩, rfl, .inl J.sc0⟩
    · simp only [hm, ↓reduceIte]
      have hst := Step.trM (C := C) (D := D) (S.view w) x hfs hcp hq hid
      have hm' : ¬ (S.view w).mark x := hm
      simp only [hm', ↓reduceIte] at hst
      exact ⟨_, _, _, hst, J.inv.setW _, J.view w hw, J.tinv.setW _, ⟨S.ws w, rfl⟩, rfl,
        .inl hid⟩
  | wR w x f hw _ hsc hf hsd hcr =>
    exact ⟨_, _, _, Step.trR (C := C) (D := D) (S.view w) x f hfs hsc hf hsd hcr, J.inv.setW _,
      J.view w hw, J.tinv.setW _, ⟨S.ws w, rfl⟩, rfl, .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩
  | wC w x f v hw _ hsc hcr =>
    exact ⟨_, _, _, Step.trC (C := C) (D := D) (S.view w) x f v hfs hsc hcr, J.inv.setW _,
      J.view w hw, J.tinv.setW _, ⟨S.ws w, rfl⟩, rfl, .inr (.inl ⟨x, f, v, hsc, hcr, rfl⟩)⟩
  | wE w x hw _ hsc hall hcr =>
    exact ⟨_, _, _, Step.trE (C := C) (D := D) (S.view w) x hfs hsc hall hcr, J.inv.setW _,
      J.view w hw, J.tinv.setW _, ⟨S.ws w, rfl⟩, rfl, .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩
  | rSW hcp h0 =>
    exact ⟨_, _, _, Step.rS (C := C) (D := D) S.s hcp h0, J.inv, J.scan, J.tinv,
      ⟨S.s.getW, rfl⟩, rfl, .inl J.sc0⟩
  | rE5W h5 h2 hra hc hcb hwc _ =>
    exact ⟨_, _, _, Step.rE5 (C := C) (D := D) S.s h5 h2 hra hc (J.cnt_fixed hcb hwc) J.sc0,
      J.inv, J.scan, J.tinv, ⟨S.s.getW, rfl⟩, rfl, .inl J.sc0⟩

/-- Some measure loses an element (including a field of a live object that was not good), or
a context leaves a slow path. -/
def LossF (C : Cfg) (s s' : St) : Prop := Loss C s s' ∨ ∃ p, BF s p ∧ ¬ BF s' p

/-- During tracing every push comes with a loss, field-by-field heals included. -/
theorem tr_pushF (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (I0 : Inv C s) (S0 : ScanInv C s)
    (hk : BKind s s') (hcnt : (∃ c, s'.cnt c ≠ s.cnt c) ∨ s'.ccnt ≠ s.ccnt) : LossF C s s' := by
  rcases hk with hsc | ⟨x, f, v, hsc, hcr, rfl⟩ | ⟨h1, h2, _⟩
  · exact .inl (tr_push_inv hf4 hf5 hst htr I0 hsc hcnt)
  · by_cases hc : v.good s.ep = false ∧ s.fld x f = v
    · right
      have hq := ((S0.scan x hsc).2.1)
      refine ⟨(x, f), ⟨I0.r.live x (Rch.ofEntry (.inl hq)), by rw [hc.2]; exact hc.1⟩,
        fun hb => ?_⟩
      have hb2 := hb.2
      have hnn : s.fld x f ≠ .null := by
        rw [hc.2]; intro hv; rw [hv] at hc; exact absurd hc.1 (by simp [Ref.good])
      simp only [scC, hc, and_self, ↓reduceIte, upd_same] at hb2
      rw [good_healR s] at hb2; exact absurd hb2 (by simp)
    · exfalso
      simp only [scC, hc, ↓reduceIte] at hcnt
      rcases hcnt with ⟨c, h⟩ | h <;> exact h rfl
  · exfalso; rw [h1, h2] at hcnt
    rcases hcnt with ⟨c, h⟩ | h <;> exact h rfl

/-- A step with hand-offs is a step of the worker system or a hand-off to an idle worker. -/
theorem StepMH.cases' {S S' : SW} {l : Lbl} (h : StepMH C D nw S l S') :
    StepMW C D nw S l S' ∨
      ∃ w w', w < nw ∧ w' < nw ∧ w ≠ w' ∧ (S.ws w').sc = none ∧ S' = S.hand w w' := by
  cases h with
  | mw h => exact .inl h
  | wH w w' hw hw' hne hid => exact .inr ⟨w, w', hw, hw', hne, hid, rfl⟩

/-- Finitely many addresses are live in a reachable state of the system with hand-offs. -/
theorem liveMH_bnd (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (h : ReachMH C D nw S) : ∃ N, ∀ a, N ≤ a → ¬ S.s.live a := by
  induction h with
  | init => exact ⟨0, fun _ _ h => h⟩
  | step hR hst ih =>
    obtain ⟨N, hN⟩ := ih
    rcases hst.cases' with hst | ⟨w, w', _, _, _, _, rfl⟩
    · obtain ⟨s0, s1, _, h1, _, _, _, ⟨k, rfl⟩, he, _⟩ :=
        hst.bstep hfs (InvMW.ofReachMH hf4 hf5 hfs hR)
      obtain ⟨b, hb⟩ := step_live h1
      refine ⟨max N (b + 1), fun a ha hl => ?_⟩
      rw [he] at hl
      rcases hb a hl with h | h
      · exact hN a (by omega) h
      · omega
    · exact ⟨N, hN⟩

/-- Finitely many addresses are live in a reachable state of the system with workers. -/
theorem liveMW_bnd (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (h : ReachMW C D nw S) : ∃ N, ∀ a, N ≤ a → ¬ S.s.live a :=
  liveMH_bnd hf4 hf5 hfs h.toMH

end

end Binman
