import Scc.Sem.ExtSim

/-!
**`Correct` from a step-wise simulation whose source may run ahead** (ISA-free): `StepSim`
(`Scc/Sem/ExtSim.lean`) asks every target step to be matched by a source run with exactly its
observable events. `Correct` asks less: the target's observable trace is a prefix of a related source
configuration's (`Sim.sim`), and exact only at an abort (`Sim.abort`). Here each related pair carries
the events the source has produced and the target has not yet (`pend t s`, e.g. `main`'s exit, produced
by the source when it reaches `main`'s `ret` and by the target only at its `exit_group`).

- `StepSimP`: the loaded configuration related to a start with nothing pending, and every step of a
  related configuration matched by a source run whose events, after the pending ones, are the step's
  observable events followed by what is pending after it;
- `StepSimP.run`, `StepSimP.reach`: every reachable target configuration is related to a source
  configuration reachable with the target's observable trace followed by what is pending;
- `StepSimP.ofStepSim`: a `StepSim` is a `StepSimP` with nothing pending;
- `correct_of_stepSimP`: `Correct` from a `StepSimP`, progress, the explicit witness, and at each abort
  step from a reachable configuration nothing pending and the abort justified.
-/

namespace Spike.Lib

open Scc.Sem

variable {T : Target} {S : SrcSem} {Λ : Layout} {asm : T.Asm}

/-- **A step-wise simulation with pending source events** `pend` (see the module docstring). -/
structure StepSimP (T : Target) (S : SrcSem) (Λ : Layout) (asm : T.Asm) (R : T.M.Cfg → S.Cfg → Prop)
    (pend : T.M.Cfg → S.Cfg → List Ev) : Prop where
  init : ∀ t0, T.load asm Λ = some t0 → ∃ s0, S.init s0 ∧ R t0 s0 ∧ pend t0 s0 = []
  step : ∀ tid t es t' s, R t s → T.M.Step (T.marks asm Λ) tid t es t' →
    ∃ s' tr, S.Run s tr s' ∧ R t' s' ∧ pend t s ++ tr = obs es ++ pend t' s'

namespace StepSimP

variable {R : T.M.Cfg → S.Cfg → Prop} {pend : T.M.Cfg → S.Cfg → List Ev}

/-- A run from a related configuration is matched by a source run whose events, after the pending
ones, are the run's observable trace followed by what is pending at its end. -/
theorem run (h : StepSimP T S Λ asm R pend) {t t' : T.M.Cfg} {tr : List Ev}
    (hr : T.M.Run (T.marks asm Λ) t tr t') {s : S.Cfg} (hR : R t s) :
    ∃ s' tr', S.Run s tr' s' ∧ R t' s' ∧ pend t s ++ tr' = obs tr ++ pend t' s' := by
  induction hr generalizing s with
  | refl => exact ⟨s, [], .refl _, hR, by simp⟩
  | step hs _ ih =>
    obtain ⟨tid, hs⟩ := hs
    obtain ⟨s1, tr1, hr1, hR1, he1⟩ := h.step _ _ _ _ _ hR hs
    obtain ⟨s2, tr2, hr2, hR2, he2⟩ := ih hR1
    refine ⟨s2, tr1 ++ tr2, hr1.trans hr2, hR2, ?_⟩
    rw [obs_append, ← List.append_assoc, he1, List.append_assoc, he2, List.append_assoc]

/-- **Every reachable target configuration is related** to a source configuration reachable with the
target's observable trace followed by what is pending. -/
theorem reach (h : StepSimP T S Λ asm R pend) {t0 t : T.M.Cfg} {tr : List Ev}
    (h0 : T.load asm Λ = some t0) (hr : T.M.Run (T.marks asm Λ) t0 tr t) :
    ∃ s, S.Reach (obs tr ++ pend t s) s ∧ R t s := by
  obtain ⟨s0, hi, hR0, hp0⟩ := h.init t0 h0
  obtain ⟨s, tr', hrun, hR, he⟩ := h.run hr hR0
  rw [hp0, List.nil_append] at he
  exact ⟨s, ⟨s0, hi, he ▸ hrun⟩, hR⟩

/-- **A `StepSim` is a `StepSimP` with nothing pending.** -/
theorem ofStepSim (h : StepSim T S Λ asm R) : StepSimP T S Λ asm R (fun _ _ => []) where
  init t0 h0 := let ⟨s0, hi, hR⟩ := h.init t0 h0; ⟨s0, hi, hR, rfl⟩
  step tid t es t' s hR hs := let ⟨s', hr, hR'⟩ := h.step tid t es t' s hR hs; ⟨s', obs es, hr, hR', by simp⟩

end StepSimP

/-- **`Correct` from a step-wise simulation with pending source events.** Besides the `StepSimP`: the
layout is well formed, every reachable configuration has progress and stays in the layout, at each
abort step from a reachable configuration nothing is pending and the abort is justified at the related
source configuration, and `R` is explicit. -/
theorem correct_of_stepSimP {B : Budget} {R : T.M.Cfg → S.Cfg → Prop} {pend : T.M.Cfg → S.Cfg → List Ev}
    (h : StepSimP T S Λ asm R pend) (hwf : Λ.WF)
    (hstart : ∃ t0, T.load asm Λ = some t0)
    (hprog : ∀ t0 tr t, T.load asm Λ = some t0 → T.M.Run (T.marks asm Λ) t0 tr t →
      T.M.Progress (T.marks asm Λ) t ∧ InLayout Λ t)
    (habort : ∀ t0 tr t tid es t' k s, T.load asm Λ = some t0 → T.M.Run (T.marks asm Λ) t0 tr t →
      S.Reach (obs tr ++ pend t s) s → R t s → T.M.Step (T.marks asm Λ) tid t es t' → Ev.abort k ∈ es →
      pend t s = [] ∧ ∃ w i, Components T.M Λ w t (S.core s) ∧ w.thr i = some tid ∧ AbortJustified B S tr s i k)
    (hexp : ∀ t s, R t s → ∃ w : Witness T.M, Components T.M Λ w t (S.core s)) :
    Correct T S Λ B asm := by
  obtain ⟨t0, h0⟩ := hstart
  refine ⟨{
    R := R
    layout := hwf
    start := let ⟨s0, hi, hR, _⟩ := h.init t0 h0; ⟨t0, s0, h0, hi, hR⟩
    progress := hprog
    sim := fun t0 tr t h0 hr => let ⟨s, hs, hR⟩ := h.reach h0 hr; ⟨_, s, hs, hR, List.prefix_append _ _⟩
    abort := fun t0 tr t tid es t' k h0 hr hs hk => ?_
    explicit := hexp }⟩
  obtain ⟨s, hreach, hR⟩ := h.reach h0 hr
  obtain ⟨hp, w, i, hc, hi, hj⟩ := habort t0 tr t tid es t' k s h0 hr hreach hR hs hk
  rw [hp, List.append_nil] at hreach
  exact ⟨s, w, i, hreach, hR, hc, hi, hj⟩

end Spike.Lib

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.StepSimP.reach' depends on axioms: [propext] -/
#guard_msgs in #print axioms Spike.Lib.StepSimP.reach

/-- info: 'Spike.Lib.correct_of_stepSimP' depends on axioms: [propext] -/
#guard_msgs in #print axioms Spike.Lib.correct_of_stepSimP
