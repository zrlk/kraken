import Binman.Model

/-!
# Handler-reachable objects kept out of the evacuation set

A handler cannot copy, so a handler slow path that meets an untouched object of the evacuation
set must pin it. The rule under test: at choose, no region of the evacuation set holds an object
reachable from the CPUs' line-slot closures (the handlers' roots), `HRch`. The guarded system
`StepR` is the base system with this extra guard on `ch`; it only removes behaviours, so every
invariant of `Reach` holds on `ReachR` (`ReachR.base`).

`Binman/CexR1.lean` shows that the rule alone does not keep handlers from pinning.
-/

namespace Binman

open Classical

noncomputable section

variable (C : Cfg) (D : Design)

/-- Objects reachable from the closures alone (the handlers' roots), through fields. -/
abbrev HRch (s : St) : Nat → Prop :=
  RchG C (fun _ _ => .null) s.cl (fun _ _ => .idle) (fun _ => False) (fun _ _ => False) s.fld s.rs

/-- The base steps with the extra guard on choose: no region of the evacuation set holds a
handler-reachable object. -/
inductive StepR : St → Lbl → St → Prop
  | base {s s' : St} {l : Lbl} : Step C D s l s' → ¬ (s.cp = .ended ∧ s'.cp = .chosen) →
      StepR s l s'
  | ch (s : St) (E : Nat → Prop) :
      s.cp = .ended → (∀ r, E r → ¬ s.young r) → (∀ r, E r → ∀ u, C.reg (C.tid u) ≠ r) →
      (∀ r, E r → ∀ a, C.reg a = r → ¬ HRch C s a) →
      StepR s {} (chSt C s E)

inductive ReachR : St → Prop
  | init : ReachR init
  | step {s s' : St} {l : Lbl} : ReachR s → StepR C D s l s' → ReachR s'

variable {C D}

theorem StepR.base_step {s s' : St} {l : Lbl} (h : StepR C D s l s') : Step C D s l s' := by
  cases h with
  | base h _ => exact h
  | ch E h1 h2 h3 _ => exact Step.ch _ E h1 h2 h3

/-- The guarded system is a restriction of the base system. -/
theorem ReachR.base {s : St} (h : ReachR C D s) : Reach C D s := by
  induction h with
  | init => exact .init
  | step _ hst ih => exact .step ih hst.base_step

end

end Binman
