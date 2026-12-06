import WeakCore.TermLiveG3
import WeakCore.TermLiveCertRun
/-! # S4OwnSteps: a thread's own moves in a run (`ownStepsD`, `ownSteps`) and the step facts the fuel bound reads.
Shared by the held-state liveness theorems and the restricted-function theorems. -/
namespace TermLiveRel
open CoreLang CoreTerm CoreTyping TermRun TermLiveMach TermLiveL3 TermLiveCert TermLiveProps TermLiveC
open TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain TermSpawn TermSpawnStep TermExtStep
open TermLiveHeld
open WeakMem (Arch Address Ts Val Msg Memory)

variable {p : Prog} {k : Promises.Knobs} {arch : Arch}

/-- The companion of `ownStepsD` over `machineH` runs (`machineE` plus havoc moves of device cells). -/
def ownStepsDH (r : LRun (machineH p k arch).L) (i n : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => ownStepsDH r i n d + (match r.lbl (n + d) with
      | some (j, .thr) => if j = i then 1 else 0
      | _ => 0)
/-- The companion of `ownSteps` over `machineH` runs (`machineE` plus havoc moves of device cells). -/
def ownStepsH (r : LRun (machineH p k arch).L) (i n m : Nat) : Nat := ownStepsDH r i n (m - n)
/-- Thread steps of `i` among the `d` moves from `n` on (labels `(i, .thr)`). -/
def ownStepsD (r : LRun (machineE p k arch).L) (i n : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => ownStepsD r i n d + (match r.lbl (n + d) with
      | some (j, .thr) => if j = i then 1 else 0
      | _ => 0)
/-- Thread steps of `i` in `[n, m)`. -/
def ownSteps (r : LRun (machineE p k arch).L) (i n m : Nat) : Nat := ownStepsD r i n (m - n)
/-- `ownStepsD` and `ownStepsDH` count the same moves (both read only the labels). -/
theorem ownStepsD_eq_H {r : LRun (machineE p k arch).L} {i n : Nat} :
    ∀ d, ownStepsD r i n d = ownStepsDH (p := p) (k := k) (arch := arch) r i n d
  | 0 => rfl
  | d + 1 => by simp only [ownStepsD, ownStepsDH, ownStepsD_eq_H d] <;> rfl
/-- `ownSteps` = `ownStepsH` on the same labels. -/
theorem ownSteps_eq_H {r : LRun (machineE p k arch).L} {i n m : Nat} :
    ownSteps r i n m = ownStepsH (p := p) (k := k) (arch := arch) r i n m := ownStepsD_eq_H _
theorem ownStepsD_succ_thr {r : LRun (machineH p k arch).L} {i n d : Nat}
    (h : r.lbl (n + d) = some (i, .thr)) : ownStepsDH r i n (d + 1) = ownStepsDH r i n d + 1 := by
  simp [ownStepsDH, h]
theorem ownStepsD_succ_other {r : LRun (machineH p k arch).L} {i n d : Nat}
    (h : r.lbl (n + d) ≠ some (i, .thr)) : ownStepsDH r i n (d + 1) = ownStepsDH r i n d := by
  simp only [ownStepsDH]
  cases hl : r.lbl (n + d) with
  | none => rfl
  | some l =>
    obtain ⟨j, lb⟩ := l
    cases lb with
    | thr =>
      have hj : j ≠ i := fun e => h (by subst e; exact hl)
      simp [hj]
    | prom => rfl
    | env => rfl
/-- A move by a thread other than `j` leaves `j`'s term, environment, stack and promises unchanged (an `unpark`
may set `j`'s permit). -/
theorem mstepE_get_other {c c' : Cfg} {l : Nat × Lbl} (h : mstepE p k arch c l c') {j : Nat} {th : TTh}
    (hth : c.ths[j]? = some th) (hne : l.1 ≠ j) :
    ∃ th', c'.ths[j]? = some th' ∧ th'.term = th.term ∧ th'.env = th.env ∧ th'.stack = th.stack ∧
      th'.promises = th.promises := by
  have hj : j < c.ths.size := TermLiveProps.lt_of_get hth
  obtain ⟨i, lb⟩ := l
  have hij : i ≠ j := hne
  cases lb with
  | thr =>
    rcases h with ⟨h1, -⟩ | (⟨x, f, a, T, ts, e, th0, rt, ws, h1, -, -, -, -, rfl⟩ |
        ⟨x, f, is, a, T, ts, e, th0, d, rt, ws, h1, -, -, -, -, -, rfl⟩) |
        ⟨x, n, a, e, th0, rt, ws, rs, h1, -, -, -, -, -, -, rfl⟩
    · exact ⟨th, by rw [threadSteps_get_ne h1 (Ne.symm hij)]; exact hth, rfl, rfl, rfl, rfl⟩
    · have hi : i < c.ths.size := TermLiveProps.lt_of_get h1
      refine ⟨th, ?_, rfl, rfl, rfl, rfl⟩
      rw [TermLiveX.spawnCfg_get hi]
      have hjs : j ≠ c.ths.size := Nat.ne_of_lt hj
      simp [hjs, hij, hth]
    · have hi : i < c.ths.size := TermLiveProps.lt_of_get h1
      refine ⟨th, ?_, rfl, rfl, rfl, rfl⟩
      rw [TermLiveX.spawnTI_get hi]
      have hjs : j ≠ c.ths.size := Nat.ne_of_lt hj
      simp [hjs, hij, hth]
    · rcases wake_get (extCfg c i th0 x n e ws rs) i (relView th0.vs) n ws j with h2 | ⟨th1, u, h2, h3⟩
      · exact ⟨th, by rw [h2, extCfg_ths_ne c th0 x n e ws rs (Ne.symm hij)]; exact hth, rfl, rfl, rfl, rfl⟩
      · rw [extCfg_ths_ne c th0 x n e ws rs (Ne.symm hij), hth] at h2
        cases h2
        exact ⟨_, h3, rfl, rfl, rfl, rfl⟩
  | prom =>
    obtain ⟨a, v, w, -, -, -, rfl⟩ := h
    exact ⟨th, by rw [promise_get_ne (Ne.symm hij)]; exact hth, rfl, rfl, rfl, rfl⟩
  | env =>
    obtain ⟨x, a, e, th0, rt, ws, -, -, -, -, rfl⟩ := spuriousWake_elim h
    exact ⟨th, by rw [extCfg_ths_ne c th0 x .park e ws [] (Ne.symm hij)]; exact hth, rfl, rfl, rfl, rfl⟩
/-- The thread step of `j` from `c` to `c'`, with `c.ths[j]? = some th`: its `tstep` record. -/
theorem threadSteps_rec {c c' : Cfg} {j : Nat} {th : TTh} (hth : c.ths[j]? = some th)
    (hc' : c' ∈ threadSteps p k arch c j) :
    ∃ r ∈ tstep (gOf p k arch c j) c.mem c.pairs th, c'.mem = r.1 ∧ c'.ths[j]? = some r.2.2 := by
  unfold threadSteps at hc'
  rw [hth] at hc'
  obtain ⟨⟨mem, pairs, th'⟩, hin, rfl⟩ := List.mem_map.1 hc'
  refine ⟨(mem, pairs, th'), hin, rfl, ?_⟩
  simp only [getElem?_set!, TermLiveProps.lt_of_get hth, ↓reduceIte]

end TermLiveRel
