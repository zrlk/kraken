import Binman.JMW
import Binman.ProgressMW4

/-!
# The cycle argument on the worker system

`BCtxMW`: the hypotheses of the cycle argument on a run of the system with tracing workers
scanning field by field (`StepMW`, `fs = true`). Marking is fair on effects with the workers
(`MFairMW`, `AbandonMW`); the other phases' fairness, priority and finiteness hypotheses are
those of `BCtx`, on the run's base parts. `BCtxMW.toJ` gives `BCtxJ` on the base parts: `JB` from
`RunMW.jb`, the base steps outside tracing from `RunMW.base_off_trace`, tracing left only for
`ended` from `RunMW.trn`, and tracing left from `mark_endsMW`. Then `choose_followsMW`.
-/

namespace Binman

variable {C : Cfg} {D : Design} {nw : Nat}

/-- From tracing, a worker-system step stays in tracing or ends marking. -/
theorem RunMW.trn (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true)
    {ρ : Nat → SW} (hr : RunMW C D nw ρ) (m : Nat) (hcp : (ρ m).s.cp = .trace) :
    (ρ (m + 1)).s.cp = .trace ∨ (ρ (m + 1)).s.cp = .ended := by
  obtain ⟨_, hs⟩ := hr.2 m
  obtain ⟨s0, s1, _, h1, _, _, _, ⟨k, rfl⟩, he, _⟩ :=
    hs.bstep hfs (InvMW.ofReach hf4 hf5 hfs (RunMW.reach hr m))
  rw [he]; exact (tr_cp h1 hcp).1

/-- The hypotheses of the cycle argument on a run of the worker system. -/
structure BCtxMW (C : Cfg) (D : Design) (nw : Nat) (ρ : Nat → SW) : Prop where
  f4 : D.f4 = true
  f5 : D.f5 = true
  fs : D.fs = true
  nc : 0 < C.nc
  run : RunMW C D nw ρ
  fair : MFairMW C D nw ρ
  ab : AbandonMW C nw ρ
  hf : HFair C D (fun m => (ρ m).s)
  cf : CFair C D (fun m => (ρ m).s)
  ch : WFair (fun n => (ρ n).s.cp = .ended) (fun n => (ρ (n + 1)).s.cp = .chosen)
  h3 : WFair (fun n => (ρ n).s.cp = .chosen ∧ (ρ n).s.hsDone C) (fun n => (ρ (n + 1)).s.cp = .h3wait)
  h1 : WFair (fun n => (ρ n).s.cp = .done ∧ (ρ n).s.hsDone C ∧ ∀ x, (ρ n).s.cop x = none)
    (fun n => (ρ (n + 1)).s.cp = .h1wait)
  prio : FPrio C (fun m => (ρ m).s)
  dfin : DFin (fun m => (ρ m).s)
  room : Room C (fun m => (ρ m).s)
  cfin : CopyFin C (fun m => (ρ m).s)

theorem BCtxMW.toJ {ρ : Nat → SW} (K : BCtxMW C D nw ρ) : BCtxJ C D (fun m => (ρ m).s) :=
  ⟨K.f4, K.f5, K.nc, RunMW.jb K.f4 K.f5 K.fs K.nc K.run, RunMW.base_off_trace K.f4 K.f5 K.fs K.run,
    RunMW.trn K.f4 K.f5 K.fs K.run, fun _ h => mark_endsMW K.f4 K.f5 K.fs K.run K.fair K.ab K.dfin h,
    K.hf, K.cf, K.ch, K.h3, K.h1, K.prio, K.dfin, K.room, K.cfin⟩

/-- **After any step a choose follows whose H1 came later**, on a run of the worker system. -/
theorem choose_followsMW {ρ : Nat → SW} (K : BCtxMW C D nw ρ) (n : Nat) :
    ∃ h m, n ≤ h ∧ h < m ∧ isH1 (ρ h).s (ρ (h + 1)).s ∧ (ρ m).s.cp = .ended ∧
      (∀ j, h < j → j ≤ m → inWin (ρ j).s) ∧ ∃ E, (ρ (m + 1)).s = chSt C (ρ m).s E :=
  choose_followsJ K.toJ n

end Binman
