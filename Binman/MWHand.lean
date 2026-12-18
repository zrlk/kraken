import Binman.ThmMW

/-!
# Chunked scans: a scan handed from worker to worker

A large object (a trace array) is scanned in chunks: a worker scans some fields, stops, and
another worker continues from the cursor. In the system with several tracing workers
(`Binman/MW.lean`) a worker's scan state (`WScan`: the object, the fields scanned, the read in
flight) is its cursor. `StepMH` is that system with one more step:

* `wH w w'`: worker `w` hands its scan state to the idle worker `w'` and becomes idle. The
  object stays claimed (by `w'` now), so no other worker can open a scan of it in between.

The hand-off may happen at any point of a scan, including between a read and its heal; a
runtime that hands off only at chunk boundaries (between two heals) takes a subset of these
behaviours.

**Theorem (`InvMW.ofReachMH`).** Every reachable state of `StepMH` satisfies `InvMW`, the
invariant of the worker system: the receiving worker's view is the giver's old view, the giver's
view has no scan, and the claim moves with the scan. So the safety theorems hold
(`T1MH`, `T2MH`, `T4MH`, `T5MH`, `claimMH`, `scanMH`). Counters: pushes made by `w` before the
hand-off stay in `wc w`, later ones go to `wc w'`; the final round reads every worker counter,
so the sum is what counts (`InvMW.cc`).

Liveness: a scan handed back and forth forever never ends. Under the hypothesis that the scan
of each object is handed off only finitely often (`HFinMH`), marking ends in every fair run with
hand-offs (`mark_endsMH`, `Binman/ProgressMW4.lean`). That hypothesis is the runtime's
obligation.
-/

namespace Binman

open Classical

noncomputable section

variable (C : Cfg) (D : Design) (nw : Nat)

/-- The hand-off of a scan state. -/
def SW.hand (S : SW) (w w' : Nat) : SW :=
  { S with ws := upd (upd S.ws w WScan.idle) w' (S.ws w) }

/-- The steps of the worker system with hand-offs. -/
inductive StepMH : SW → Lbl → SW → Prop
  | mw {S S' : SW} {l : Lbl} : StepMW C D nw S l S' → StepMH S l S'
  /-- worker `w` hands its scan state to the idle worker `w'` -/
  | wH (S : SW) (w w' : Nat) : w < nw → w' < nw → w ≠ w' → (S.ws w').sc = none →
      StepMH S {} (S.hand w w')

inductive ReachMH : SW → Prop
  | init : ReachMH initMW
  | step {S S' : SW} {l : Lbl} : ReachMH S → StepMH C D nw S l S' → ReachMH S'

variable {C D nw}

/-- Every behaviour of the worker system is one with hand-offs. -/
theorem ReachMW.toMH {S : SW} (h : ReachMW C D nw S) : ReachMH C D nw S := by
  induction h with
  | init => exact .init
  | step _ hst ih => exact .step ih (.mw hst)

theorem hand_ws {S : SW} {w w' v : Nat} (hne : w ≠ w') :
    (S.hand w w').ws v = if v = w' then S.ws w else if v = w then WScan.idle else S.ws v := by
  simp only [SW.hand, upd]

/-- **The hand-off keeps the invariant.** -/
theorem InvMW.hand {S : SW} (J : InvMW C nw S) {w w' : Nat} (hw : w < nw) (hw' : w' < nw)
    (hne : w ≠ w') (hid : (S.ws w').sc = none) : InvMW C nw (S.hand w w') := by
  refine ⟨J.inv, J.tinv, J.scan, J.sc0, fun v hv => ?_, fun v1 v2 x h1 h2 hn hx => ?_, J.cc,
    J.rc⟩
  · show ScanInv C (S.s.setW ((S.hand w w').ws v))
    rw [hand_ws hne]
    by_cases e1 : v = w'
    · rw [if_pos e1]; exact J.view w hw
    · rw [if_neg e1]
      by_cases e2 : v = w
      · rw [if_pos e2]
        exact J.scan.noscan (s' := S.s.setW WScan.idle) (fun x f h => J.scan.fnull x f h) rfl rfl rfl
      · rw [if_neg e2]; exact J.view v hv
  · rw [hand_ws hne] at hx ⊢
    by_cases a1 : v1 = w'
    · rw [if_pos a1] at hx
      by_cases b1 : v2 = w'
      · exact absurd (a1.trans b1.symm) hn
      · rw [if_neg b1]
        by_cases b2 : v2 = w
        · rw [if_pos b2]; simp [WScan.idle]
        · rw [if_neg b2]; exact J.claim w v2 x hw h2 (fun e => b2 e.symm) hx
    · rw [if_neg a1] at hx
      by_cases a2 : v1 = w
      · rw [if_pos a2] at hx; simp [WScan.idle] at hx
      · rw [if_neg a2] at hx
        by_cases b1 : v2 = w'
        · rw [if_pos b1]; exact J.claim v1 w x h1 hw a2 hx
        · rw [if_neg b1]
          by_cases b2 : v2 = w
          · rw [if_pos b2]; simp [WScan.idle]
          · rw [if_neg b2]; exact J.claim v1 v2 x h1 h2 hn hx

theorem InvMW.stepMH (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S S' : SW}
    {l : Lbl} (J : InvMW C nw S) (h : StepMH C D nw S l S') : InvMW C nw S' := by
  cases h with
  | mw h => exact J.step hf4 hf5 hfs h
  | wH w w' hw hw' hne hid => exact J.hand hw hw' hne hid

/-- Every reachable state of the worker system with hand-offs satisfies `InvMW`. -/
theorem InvMW.ofReachMH (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (h : ReachMH C D nw S) : InvMW C nw S := by
  induction h with
  | init => exact InvMW.init
  | step _ hst ih => exact ih.stepMH hf4 hf5 hfs hst

/-- **T1MH**: as `T1MW`, with hand-offs. -/
theorem T1MH (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (hR : ReachMH C D nw S) {l : Lbl} {S' : SW} (hst : StepMH C D nw S l S') {a : Nat}
    (ha : l.mu a) :
    S.s.live a ∧ ¬ S.s.moved a ∧
      ((S.s.cp = .copy ∨ S.s.cp = .done) → S.s.ev (C.reg a) → S.s.rs a = .pinned) := by
  have J := InvMW.ofReachMH hf4 hf5 hfs hR
  cases hst with
  | wH => exact absurd ha id
  | mw hst =>
    obtain ⟨s0, s1, h0, h⟩ := hst.base_of hfs J
    rcases h0 with rfl | ⟨w, _, rfl⟩
    · exact T1_inv J.inv J.tinv h ha
    · exact T1_inv (J.inv.setW _) (J.tinv.setW _) h ha

/-- **T2MH**: as `T2MW`, with hand-offs. -/
theorem T2MH (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (hR : ReachMH C D nw S) :
    (∀ x, Rch C S.s x → S.s.live x) ∧
    (postMark S.s → ∀ x, Rch C S.s x → S.s.mark x ∨ S.s.young (C.reg x)) ∧
    ((S.s.cp = .ended ∨ S.s.cp = .chosen) → ∀ x, Rch C S.s x → S.s.mark x) :=
  T2_inv (InvMW.ofReachMH hf4 hf5 hfs hR).inv

/-- **T4MH**: as `T4MW`, with hand-offs. -/
theorem T4MH (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (hR : ReachMH C D nw S)
    (h2 : S.s.rstage = 2) (hra : ∀ t, t < C.nt → S.s.rack t)
    (hc : ∀ c, c < C.nc → S.s.cnt c = S.s.r0 c) (hcb : S.cb = S.cb0)
    (hwc : ∀ w, w < nw → S.wc w = S.wr0 w) :
    (∀ x, Rch C S.s x → S.s.mark x) ∧ noSlow S.s ∧ entMarked C S.s := by
  have J := InvMW.ofReachMH hf4 hf5 hfs hR
  exact T4_inv J.inv h2 hra hc (J.cnt_fixed hcb hwc)

/-- **T5MH**: as `T5MW`, with hand-offs. -/
theorem T5MH (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (hR : ReachMH C D nw S) {l : Lbl} {S' : SW} (hst : StepMH C D nw S l S') {a : Nat}
    (ha : l.mu a ∨ l.co a ∨ l.hd a) : S.s.live a := by
  have J := InvMW.ofReachMH hf4 hf5 hfs hR
  cases hst with
  | wH => rcases ha with h | h | h <;> exact absurd h id
  | mw hst =>
    obtain ⟨s0, s1, h0, h⟩ := hst.base_of hfs J
    rcases h0 with rfl | ⟨w, hw, rfl⟩
    · exact T5_inv J.inv J.scan J.tinv h ha
    · exact T5_inv (J.inv.setW _) (J.view w hw) (J.tinv.setW _) h ha

/-- **The claim, with hand-offs**: no two workers ever scan the same object. -/
theorem claimMH (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (hR : ReachMH C D nw S) {w w' x : Nat} (hw : w < nw) (hw' : w' < nw) (hne : w ≠ w')
    (h : (S.ws w).sc = some x) : (S.ws w').sc ≠ some x :=
  (InvMW.ofReachMH hf4 hf5 hfs hR).claim w w' x hw hw' hne h

/-- Each worker's scan facts, with hand-offs. -/
theorem scanMH (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (hR : ReachMH C D nw S) {w : Nat} (hw : w < nw) : ScanInv C (S.view w) :=
  (InvMW.ofReachMH hf4 hf5 hfs hR).view w hw

end

end Binman
