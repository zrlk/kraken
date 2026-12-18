import Binman.MWInv

/-! # Several tracing workers: the safety theorems

T1MW to T6MW: the statements of T1 to T6 for every reachable state of the system with any
number `nw` of tracing workers, each with its own field-by-field scan. "The collector" now
includes every worker. Each step of the system is a base step from the base state or from a
worker's view, with the same label (`StepMW.base_of`), so T1 and T5 carry over through their
invariant forms; T2, T3, T4 and T6 are statements about one state. T4MW: when the round's end
`rE5W` is enabled (the collector's counter and every worker counter unchanged since the
round's start), everything reachable is marked. -/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design} {nw : Nat} {S : SW}

/-- No counter moved since the round's start: the ghost total did not move. -/
theorem InvMW.cnt_fixed (J : InvMW C nw S) (hcb : S.cb = S.cb0)
    (hwc : ∀ w, w < nw → S.wc w = S.wr0 w) : S.s.ccnt = S.s.rc0 := by
  rw [J.cc, J.rc, hcb, sumTo_congr hwc]

/-- Every step of the system is a base step, with the same label, from the base state or from
the view of a worker. -/
theorem StepMW.base_of (hfs : D.fs = true) (J : InvMW C nw S) {l : Lbl} {S' : SW}
    (h : StepMW C D nw S l S') :
    ∃ s0 s1, (s0 = S.s ∨ ∃ w, w < nw ∧ s0 = S.view w) ∧ Step C D s0 l s1 := by
  cases h with
  | base l s' _ hst _ _ => exact ⟨_, _, .inl rfl, hst⟩
  | wM w x hw _ hcp hq hid _ => exact ⟨_, _, .inr ⟨w, hw, rfl⟩, Step.trM _ x hfs hcp hq hid⟩
  | wR w x f hw _ hsc hf hsd hcr =>
    exact ⟨_, _, .inr ⟨w, hw, rfl⟩, Step.trR _ x f hfs hsc hf hsd hcr⟩
  | wC w x f v hw _ hsc hcr => exact ⟨_, _, .inr ⟨w, hw, rfl⟩, Step.trC _ x f v hfs hsc hcr⟩
  | wE w x hw _ hsc hall hcr => exact ⟨_, _, .inr ⟨w, hw, rfl⟩, Step.trE _ x hfs hsc hall hcr⟩
  | rSW hcp h0 => exact ⟨_, _, .inl rfl, Step.rS _ hcp h0⟩
  | rE5W h5 h2 hra hc hcb hwc _ =>
    exact ⟨_, _, .inl rfl, Step.rE5 _ h5 h2 hra hc (J.cnt_fixed hcb hwc) J.sc0⟩

/-- **T1MW**: a mutator context reads or writes only through an address that is live and not
moved; once copying may have started, an object of the evacuation set it uses is pinned. -/
theorem T1MW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) (hR : ReachMW C D nw S)
    {l : Lbl} {S' : SW} (hst : StepMW C D nw S l S') {a : Nat} (ha : l.mu a) :
    S.s.live a ∧ ¬ S.s.moved a ∧
      ((S.s.cp = .copy ∨ S.s.cp = .done) → S.s.ev (C.reg a) → S.s.rs a = .pinned) := by
  have J := InvMW.ofReach hf4 hf5 hfs hR
  obtain ⟨s0, s1, h0, h⟩ := hst.base_of hfs J
  rcases h0 with rfl | ⟨w, _, rfl⟩
  · exact T1_inv J.inv J.tinv h ha
  · exact T1_inv (J.inv.setW _) (J.tinv.setW _) h ha

/-- **T2MW**: everything reachable is live; after marking, everything reachable is marked or
young; at the end of marking and at choose, everything reachable is marked. -/
theorem T2MW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) (hR : ReachMW C D nw S) :
    (∀ x, Rch C S.s x → S.s.live x) ∧
    (postMark S.s → ∀ x, Rch C S.s x → S.s.mark x ∨ S.s.young (C.reg x)) ∧
    ((S.s.cp = .ended ∨ S.s.cp = .chosen) → ∀ x, Rch C S.s x → S.s.mark x) :=
  T2_inv (InvMW.ofReach hf4 hf5 hfs hR).inv

/-- **T3MW**: a runnable context's non-deep references denote the object at their address. -/
theorem T3MW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) (hR : ReachMW C D nw S)
    {t i j a1 e1 o1 a2 e2 o2 : Nat}
    (hr : S.s.runs C t) (hi : ¬ S.s.deep t i) (hj : ¬ S.s.deep t j)
    (h1 : S.s.slot t i = .ptr a1 e1 o1) (h2 : S.s.slot t j = .ptr a2 e2 o2) :
    S.s.oid a1 = o1 ∧ S.s.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) :=
  T3_inv (InvMW.ofReach hf4 hf5 hfs hR).inv hr hi hj h1 h2

/-- **T4MW**: when the round's end is enabled (every thread acknowledged, no per-CPU counter,
no worker counter and not the collector's counter moved since the round's start), everything
reachable is marked, no context is between a load and its push, and every grey entry is
marked. -/
theorem T4MW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) (hR : ReachMW C D nw S)
    (h2 : S.s.rstage = 2) (hra : ∀ t, t < C.nt → S.s.rack t)
    (hc : ∀ c, c < C.nc → S.s.cnt c = S.s.r0 c) (hcb : S.cb = S.cb0)
    (hwc : ∀ w, w < nw → S.wc w = S.wr0 w) :
    (∀ x, Rch C S.s x → S.s.mark x) ∧ noSlow S.s ∧ entMarked C S.s := by
  have J := InvMW.ofReach hf4 hf5 hfs hR
  exact T4_inv J.inv h2 hra hc (J.cnt_fixed hcb hwc)

/-- **T5MW**: no step touches a freed address (mutators, every worker, the collector). -/
theorem T5MW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) (hR : ReachMW C D nw S)
    {l : Lbl} {S' : SW} (hst : StepMW C D nw S l S') {a : Nat} (ha : l.mu a ∨ l.co a ∨ l.hd a) :
    S.s.live a := by
  have J := InvMW.ofReach hf4 hf5 hfs hR
  obtain ⟨s0, s1, h0, h⟩ := hst.base_of hfs J
  rcases h0 with rfl | ⟨w, hw, rfl⟩
  · exact T5_inv J.inv J.scan J.tinv h ha
  · exact T5_inv (J.inv.setW _) (J.view w hw) (J.tinv.setW _) h ha

/-- **T6MW** (rule F-2): a slow path is entered with the mask of the current phase or the one
before, does not read the mask, and preserves the invariant. -/
theorem T6MW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) (hR : ReachMW C D nw S)
    {t : Nat} {h : Bool} {a f j : Nat} {sr : Ref} {x e o : Nat}
    (hp : S.s.pc t h = .slow a f j sr (.ptr x e o)) :
    (S.s.seen t + 1 = S.s.ep ∨ S.s.seen t = S.s.ep) ∧
    (∀ m : Nat → Nat, slSt C { S.s with seen := m } t h a f j sr x e o =
      { slSt C S.s t h a f j sr x e o with seen := m }) ∧
    Inv C (slSt C S.s t h a f j sr x e o) :=
  T6 (D := D) hf4 hf5 (InvMW.ofReach hf4 hf5 hfs hR).inv hp

/-- **The claim**: no two workers ever scan the same object. -/
theorem claimMW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) (hR : ReachMW C D nw S)
    {w w' x : Nat} (hw : w < nw) (hw' : w' < nw) (hne : w ≠ w') (h : (S.ws w).sc = some x) :
    (S.ws w').sc ≠ some x :=
  (InvMW.ofReach hf4 hf5 hfs hR).claim w w' x hw hw' hne h

/-- Each worker's scan facts: the object under scan is queued and unmarked, and its scanned
fields carry the current epoch. -/
theorem scanMW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) (hR : ReachMW C D nw S)
    {w : Nat} (hw : w < nw) : ScanInv C (S.view w) :=
  (InvMW.ofReach hf4 hf5 hfs hR).view w hw

end

end Binman
