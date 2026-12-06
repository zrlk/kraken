import WeakCore.TermLiveCert
/-! # TermLiveMachH — (Dev, V3 step 0) `machineH` run facts shared by the liveness finals

`machineH` (`TermLiveCert.machineH`) is `machineE` plus havoc reads of device memory as thread moves. Every
`machineE` move is a `machineH` move (`mstepE_mstepH`), so every `machineE` run is a `machineH` run
(`machineH_run_of_E`); a havoc move is an EM0 step (`Step.havoc`), so every prefix of a `machineH` run is a `StepsE`
run (`machineH_run_stepsE`). -/

namespace TermLiveCert
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermLiveMach TermLiveL3
open WeakMem (Arch)

variable {p : Prog} {k : Promises.Knobs} {arch : Arch}

/-- A `machineE` move is a `machineH` move. -/
theorem mstepE_mstepH {c c' : Cfg} {l : Nat × Lbl} (h : mstepE p k arch c l c') : mstepH p k arch c l c' := by
  obtain ⟨i, b⟩ := l
  cases b with
  | thr => exact .inl h
  | prom => exact h
  | env => exact h

/-- A `machineH` move is a `machineE` move or a certified havoc move of the label's thread (a thread label). -/
theorem mstepH_cases {c c' : Cfg} {l : Nat × Lbl} (h : mstepH p k arch c l c') :
    mstepE p k arch c l c' ∨ (l.2 = .thr ∧ HavocStep k arch c l.1 c' ∧ Certified p k arch c' l.1) := by
  obtain ⟨i, b⟩ := l
  cases b with
  | thr =>
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨rfl, h⟩
  | prom => exact .inl h
  | env => exact .inl h

/-- A havoc move's thread exists. -/
theorem havoc_lt {c c' : Cfg} {i : Nat} (h : HavocStep k arch c i c') : i < c.ths.size := by
  obtain ⟨th, -, -, -, -, -, hth, -⟩ := h.frame
  exact TermLiveProps.lt_of_get hth

/-- Every `machineE` run is a `machineH` run. -/
theorem machineH_run_of_E {r : LRun (machineE p k arch).L} (hr : (machineE p k arch).Run r) :
    (machineH p k arch).Run r := by
  intro n
  have hm := hr n
  show (machineH p k arch).Move _ (r.lbl n) _
  cases hl : r.lbl n with
  | none =>
    rw [hl] at hm
    exact hm
  | some l =>
    rw [hl] at hm
    have hm' : mstepE p k arch (r.cfg n) l (r.cfg (n + 1)) := hm
    exact mstepE_mstepH hm'

/-- A `machineH` move is a machine step (a havoc move is `Step.havoc`), a spawn, or an extern step. -/
theorem mstepH_step {c c' : Cfg} {l : Nat × Lbl} (h : mstepH p k arch c l c') :
    Step p k arch c c' ∨ TrustedStep p k arch c c' ∨ Ext p k arch c c' := by
  rcases mstepH_cases h with h | ⟨-, hh, hc⟩
  · exact mstepE_step h
  · exact .inl (.havoc _ (havoc_lt hh) hh hc)

/-- **Every prefix of a `machineH` run is an EM0 run** (`StepsE`). -/
theorem machineH_run_stepsE {r : LRun (machineH p k arch).L} (hr : (machineH p k arch).Run r) (n : Nat) :
    StepsE p k arch (r.cfg 0) (r.cfg n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
      have hm := hr n
      cases hl : r.lbl n with
      | none =>
          rw [hl] at hm
          have he : r.cfg (n + 1) = r.cfg n := hm
          rw [he]; exact ih
      | some l =>
          rw [hl] at hm
          have hm' : mstepH p k arch (r.cfg n) l (r.cfg (n + 1)) := hm
          rcases mstepH_step hm' with h | h | h
          · exact stepsG_snoc ih (.inl h)
          · exact stepsG_snoc ih (.inr (.inl h))
          · exact stepsG_snoc ih (.inr (.inr h))


/-- Fairness judged on `machineH` moves implies fairness judged on `machineE` moves: every `machineE`
move is a `machineH` move, so an `machineE`-enabled thread is `machineH`-enabled (weak and progress clauses). -/
theorem fairS_E_of_H {r : LRun (machineH p k arch).L} {D : Nat → Option Nat} (hf : FairS (machineH p k arch) r D) :
    FairS (machineE p k arch) r D where
  weak i hl hev := hf.weak i hl (by
    obtain ⟨n, hn⟩ := hev
    exact ⟨n, fun m hm => by
      obtain ⟨c', hc⟩ := hn m hm
      exact ⟨c', mstepE_mstepH (p := p) (k := k) (arch := arch) (l := (i, .thr)) hc⟩⟩)
  prog i hl ho := hf.prog i hl (fun n => by
    obtain ⟨m, hm, c', hc, hp⟩ := ho n
    exact ⟨m, hm, c', mstepE_mstepH (p := p) (k := k) (arch := arch) (l := (i, .thr)) hc, hp⟩)

end TermLiveCert
#print axioms TermLiveCert.mstepE_mstepH
#print axioms TermLiveCert.mstepH_cases
#print axioms TermLiveCert.machineH_run_of_E
#print axioms TermLiveCert.mstepH_step
#print axioms TermLiveCert.machineH_run_stepsE
#print axioms TermLiveCert.fairS_E_of_H
