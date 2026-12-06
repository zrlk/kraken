import WeakCore.S4OwnSteps
/-! The own-step counter `HandlerS4.ownSteps` equals `TermLiveRel.ownSteps` over the same range. -/
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermLiveMach TermLiveL3 TermLiveCert
open WeakMem (Arch)

namespace HandlerS4

def ownSteps (r : LRun (Nat × Lbl)) (i a b : Nat) : Nat :=
  ((List.range (b - a)).filter fun t => decide (r.lbl (a + t) = some (i, .thr))).length

/-- The own-step counter over `d` moves from `a`, as a recursion (the shape of `ownStepsD`). -/
theorem ownSteps_range_succ (r : LRun (Nat × Lbl)) (i a d : Nat) :
    ((List.range (d + 1)).filter fun t => decide (r.lbl (a + t) = some (i, .thr))).length =
      ((List.range d).filter fun t => decide (r.lbl (a + t) = some (i, .thr))).length +
        (if r.lbl (a + d) = some (i, .thr) then 1 else 0) := by
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : r.lbl (a + d) = some (i, .thr) <;> simp [h]

/-- **The ownSteps equivalence lemma.** On a run of the machine, `HandlerS4.ownSteps` and
`TermLiveRel.ownSteps` count the same moves over the same range `[a, b)`. -/
theorem ownSteps_eq {p : Prog} {k : Promises.Knobs} {arch : Arch} (r : LRun (machineH p k arch).L) (i a b : Nat) :
    ownSteps r i a b = TermLiveRel.ownStepsH r i a b := by
  unfold ownSteps TermLiveRel.ownStepsH
  generalize b - a = d
  induction d with
  | zero => rfl
  | succ d ih =>
    refine (ownSteps_range_succ r i a d).trans ?_
    simp only [TermLiveRel.ownStepsDH, ← ih]
    congr 1
    cases hl : r.lbl (a + d) with
    | none => simp
    | some x =>
      obtain ⟨j, l⟩ := x
      cases l <;> by_cases hj : j = i <;> simp [hj] <;>
        first
        | rfl
        | (intro h; injection h with h1; injection h1 with h2 h3; first | exact hj h2 | cases h3)

end HandlerS4

#print axioms HandlerS4.ownSteps_eq
