import Binman.MWInv
import Binman.ProgressMW
import Binman.BackstopB

/-!
# The cycle argument's state facts on the worker system

`BCtxJ` (`Binman/BackstopB.lean`) asks for `JB` at every state of a run: the invariant groups, the
CPU facts of the handshakes (`CpuOK`), no young region in the evacuation set, and no copy in
flight outside the copy phase. For the worker system they hold of the base part of every
reachable state, inside tracing as well: base steps, `rSW` and `rE5W` preserve them as base steps
do (`JB.step`), and the worker steps write none of the fields they read besides those of `Inv`
and `ScanInv`, which `InvMW` already carries (`JB.frame`).
-/

namespace Binman

variable {C : Cfg} {D : Design} {nw : Nat}

/-- `InvMW` with the cycle argument's state facts of the base part. -/
structure JBMW (C : Cfg) (nw : Nat) (S : SW) : Prop where
  mw : InvMW C nw S
  jb : JB C S.s

theorem JBMW.init (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) :
    JBMW C nw initMW :=
  ⟨InvMW.init, JB.ofReach hf4 hf5 hnc (Reach.init (C := C) (D := D))⟩

section
variable (s : St) (x f : Nat) (v : Ref)
theorem scC_parked : (scC s x f v).parked = s.parked := by unfold scC; split <;> rfl
theorem scC_seen : (scC s x f v).seen = s.seen := by unfold scC; split <;> rfl
theorem scC_cseen : (scC s x f v).cseen = s.cseen := by unfold scC; split <;> rfl
theorem scC_cpu : (scC s x f v).cpu = s.cpu := by unfold scC; split <;> rfl
theorem scC_ev : (scC s x f v).ev = s.ev := by unfold scC; split <;> rfl
theorem scC_cop : (scC s x f v).cop = s.cop := by unfold scC; split <;> rfl
end

theorem JBMW.step (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S S' : SW}
    {l : Lbl} (J : JBMW C nw S) (h : StepMW C D nw S l S') : JBMW C nw S' := by
  have M := J.mw.step hf4 hf5 hfs h
  refine ⟨M, ?_⟩
  cases h with
  | base l s' cb' hst _ _ => exact (JB.step hf4 hf5 J.jb J.mw.tinv hst).1
  | wM w x _ _ _ _ _ _ =>
    split
    · exact JB.frame J.jb (by rename_i hm; simpa [hm] using M.inv)
        (by rename_i hm; simpa [hm] using M.scan) rfl rfl rfl rfl rfl rfl rfl rfl
    · exact JB.frame J.jb (by rename_i hm; simpa [hm] using M.inv)
        (by rename_i hm; simpa [hm] using M.scan) rfl rfl rfl rfl rfl rfl rfl rfl
  | wR => exact J.jb
  | wC w x f v _ _ _ _ =>
    exact JB.frame J.jb M.inv M.scan (scC_parked _ _ _ _) (scC_seen _ _ _ _) (scC_cseen _ _ _ _)
      (scC_cpu _ _ _ _) (scC_ev _ _ _ _) (scC_young _ _ _ _) (scC_cop _ _ _ _) (scC_cp _ _ _ _)
  | wE w x _ _ _ _ _ => exact JB.frame J.jb M.inv M.scan rfl rfl rfl rfl rfl rfl rfl rfl
  | rSW hcp h0 => exact (JB.step hf4 hf5 J.jb J.mw.tinv (Step.rS (C := C) (D := D) S.s hcp h0)).1
  | rE5W h5 h2 hra hc hcb hwc _ =>
    have hcc : S.s.ccnt = S.s.rc0 := by rw [J.mw.cc, J.mw.rc, hcb, sumTo_congr hwc]
    exact (JB.step hf4 hf5 J.jb J.mw.tinv (Step.rE5 (C := C) (D := D) S.s h5 h2 hra hc hcc J.mw.sc0)).1

/-- The base part of every reachable state of the worker system satisfies `JB`, in
every phase. -/
theorem JBMW.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) (hnc : 0 < C.nc)
    {S : SW} (h : ReachMW C D nw S) : JBMW C nw S := by
  induction h with
  | init => exact JBMW.init hf4 hf5 hnc
  | step _ hst ih => exact ih.step hf4 hf5 hfs hst

/-- On a run of the worker system, the base parts satisfy `JB` at every step (`BCtxJ.jb`)… -/
theorem RunMW.jb (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) (hnc : 0 < C.nc)
    {ρ : Nat → SW} (hr : RunMW C D nw ρ) (m : Nat) : JB C (ρ m).s :=
  (JBMW.ofReach hf4 hf5 hfs hnc (RunMW.reach hr m)).jb

/-- … and every step outside tracing is a base step of the base parts (`BCtxJ.stp`). -/
theorem RunMW.base_off_trace (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true)
    {ρ : Nat → SW} (hr : RunMW C D nw ρ) (m : Nat) (hcp : (ρ m).s.cp ≠ .trace) :
    ∃ l, Step C D (ρ m).s l (ρ (m + 1)).s :=
  let ⟨l, h⟩ := hr.2 m
  ⟨l, StepMW.base_off_trace (InvMW.ofReach hf4 hf5 hfs (RunMW.reach hr m)) h hcp⟩

end Binman
