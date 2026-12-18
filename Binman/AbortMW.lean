import Binman.BackstopMW

/-!
# The backstop's part (a) and wake-or-abort on the worker system

The ghost of `Backstop` on the worker system: `SWH` pairs a worker-system state with `seen`, the
set of addresses reachable at some state since this cycle's H1 (reset at H1, grown by the
reachable set of every later state, as `StepHB` does). Every worker-system step is a base step of
a view of its base part (`StepMW.bstep`), and a view differs from the base part only in the
scan registers, which neither `Rch` nor `HInvB` reads; so `HInvB.step_of` carries the ghost
invariant over every step. A new mark from a worker's `wE` lies on its scanned object, queued by
the view's `ScanInv`, hence reachable, as in the base `trE` case of `mark_src`.
-/

namespace Binman

variable {C : Cfg} {D : Design} {nw : Nat}

/-- A worker-system state with the ghost of objects reachable since this cycle's H1. -/
structure SWH where
  S : SW
  seen : Nat → Prop

/-- The worker system's steps with the ghost, updated as in `StepHB`. -/
inductive StepSWH (C : Cfg) (D : Design) (nw : Nat) : SWH → Lbl → SWH → Prop
  | mk (G : SWH) (l : Lbl) (S' : SW) : StepMW C D nw G.S l S' →
      StepSWH C D nw G l ⟨S', fun a => (¬ isH1 G.S.s S'.s ∧ G.seen a) ∨ Rch C S'.s a⟩

inductive ReachSWH (C : Cfg) (D : Design) (nw : Nat) : SWH → Prop
  | init : ReachSWH C D nw ⟨initMW, Rch C Binman.init⟩
  | step {G G' : SWH} {l : Lbl} : ReachSWH C D nw G → StepSWH C D nw G l G' → ReachSWH C D nw G'

theorem ReachSWH.base {G : SWH} (h : ReachSWH C D nw G) : ReachMW C D nw G.S := by
  induction h with
  | init => exact .init
  | step _ hst ih => cases hst with
    | mk _ h => exact .step ih h

theorem StepSWH.seen {G G' : SWH} {l : Lbl} (h : StepSWH C D nw G l G') {a : Nat} (ha : G'.seen a) :
    (¬ isH1 G.S.s G'.S.s ∧ G.seen a) ∨ Rch C G'.S.s a := by
  cases h with
  | mk _ _ => exact ha

/-- `HInvB` over one worker-system step with the ghost. -/
theorem HInvB.stepMW (hfs : D.fs = true) {G G' : SWH} {l : Lbl} (J : InvMW C nw G.S)
    (H : HInvB C ⟨G.S.s, G.seen⟩) (hst : StepSWH C D nw G l G') : HInvB C ⟨G'.S.s, G'.seen⟩ := by
  cases hst with
  | mk S' h =>
    obtain ⟨s0, s1, _, h1, I0, S0, _, ⟨k, rfl⟩, he, _⟩ := h.bstep hfs J
    have H0 : HInvB C ⟨G.S.s.setW k, G.seen⟩ := ⟨H.rch, H.mkd⟩
    have H1 := HInvB.step_of I0.ep S0 H0 h1
    dsimp only
    rw [he]
    exact ⟨H1.rch, H1.mkd⟩

theorem HInvB.ofReachSWH (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {G : SWH}
    (h : ReachSWH C D nw G) : HInvB C ⟨G.S.s, G.seen⟩ := by
  induction h with
  | init => exact ⟨fun _ h => h, fun _ a hm => absurd hm id⟩
  | step hR hst ih => exact ih.stepMW hfs (InvMW.ofReach hf4 hf5 hfs hR.base) hst

/-- **Part (a) of the backstop on the worker system.** Right after a choose with evacuation set
`E`, every address not available for allocation lies in a region of `E`, in a young region, or
in a region that holds an object reachable at some state of this cycle. -/
theorem abort_justifiedMW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {G : SWH}
    (hR : ReachSWH C D nw G) {E : Nat → Prop} (hcp : G.S.s.cp = .ended) {b : Nat}
    (hb : ¬ (chSt C G.S.s E).avail C b) :
    E (C.reg b) ∨ G.S.s.young (C.reg b) ∨ ∃ a, C.reg a = C.reg b ∧ G.seen a :=
  abort_justified_of (S := ⟨G.S.s, G.seen⟩) (HInvB.ofReachSWH hf4 hf5 hfs hR) hcp hb

/-- **Wake or abort on the worker system** (`wake_or_abort` with tracing workers). -/
theorem wake_or_abortMW {σ : Nat → SWH} (h0 : ReachSWH C D nw (σ 0))
    (hσ : ∀ k, ∃ l, StepSWH C D nw (σ k) l (σ (k + 1))) (K : BCtxMW C D nw (fun k => (σ k).S))
    (n : Nat) :
    ∃ h m E, n ≤ h ∧ h < m ∧ isH1 (σ h).S.s (σ (h + 1)).S.s ∧ (σ (m + 1)).S.s = chSt C (σ m).S.s E ∧
      ∀ b, (σ (m + 1)).S.s.avail C b ∨ E (C.reg b) ∨ (σ m).S.s.young (C.reg b) ∨
        ∃ a, C.reg a = C.reg b ∧ ∃ j, h < j ∧ j ≤ m ∧ Rch C (σ j).S.s a := by
  have hR : ∀ k, ReachSWH C D nw (σ k) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => obtain ⟨_, hs⟩ := hσ k; exact .step ih hs
  refine wake_or_abortJ K.toJ (fun k => (σ k).seen)
    (fun k => HInvB.ofReachSWH K.f4 K.f5 K.fs (hR k)) (fun k _ ha => let ⟨_, hs⟩ := hσ k; hs.seen ha) n

end Binman
