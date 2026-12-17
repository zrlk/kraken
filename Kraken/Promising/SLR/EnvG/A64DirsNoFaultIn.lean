/-
Worked examples of the address-relative no-fault check `DirsNoFaultIn S`
(`Promising/EnvLinkTermAArch64.lean`) under rule H, AArch64.

`DirsNoFault` (every machine state) is false under rule H for a program that
reaches shared memory through a register: a state with a misaligned register
value faults. `DirsNoFaultIn S` asks only at the states where the trivial
invariant environment on `S` runs the cell, so every shared access is a
location of `S`; with `SharedEnv.Layout.Aligned S` (decidable on a concrete
layout) the alignment check passes. Both examples hold for every aligned `S`.

- `swpWorker_noFaultIn`: the `SWP` spinlock worker (lock at `x0`, counter at
  `x1`; `Kraken.AArch64.Examples.InvEnv.swpWorker`).
- `treiber2Worker_noFaultIn`: the Treiber stack worker of `treiber2_nodes.kl`
  (pointer program: loads and a `casal` through `x0`, `x1` and the loaded
  node `x2`).
- Aligned layouts by `decide`, and a misaligned one refuted.
-/
import Kraken.Promising.SLR.EnvG.Treiber2Smoke
import Kraken.AArch64.Examples.InvEnv

namespace Kraken.Promising.AArch64.EnvG.DirsNoFaultInExamples

open Kraken Kraken.Promising Kraken.Promising.AArch64

variable [layout : _root_.Layout]

/-- **The `SWP` spinlock worker never faults where `SharedEnv.inv S ⊤` runs
it**, for every aligned `S`. -/
theorem swpWorker_noFaultIn {S : SharedEnv.Layout} (hS : S.Aligned) :
    DirsNoFaultIn S (layout Kraken.AArch64.Examples.InvEnv.swpWorker) := by
  dirs_no_fault_in Kraken.AArch64.Examples.InvEnv.swpWorker hS

/-- **The Treiber stack worker never faults where `SharedEnv.inv S ⊤` runs
it**, for every aligned `S`. -/
theorem treiber2Worker_noFaultIn {S : SharedEnv.Layout} (hS : S.Aligned) :
    DirsNoFaultIn S (layout Kraken.Promising.SLR.EnvG.Treiber2.treiber2Worker) := by
  dirs_no_fault_in Kraken.Promising.SLR.EnvG.Treiber2.treiber2Worker hS

/-- The runner's lock and counter words (`spinlock_swp2.kl`). -/
example : SharedEnv.Layout.Aligned [(0x1000, 4), (0x1100, 4)] := by decide

/-- `top` and both nodes' data words and links (`treiber2.kl`). -/
example : SharedEnv.Layout.Aligned [(0x1000, 8), (0x2000, 4), (0x2008, 8), (0x3000, 4), (0x3008, 8)] := by
  decide

/-- An 8-byte word at `0x1004` is not naturally aligned. -/
example : ¬ SharedEnv.Layout.Aligned [(0x1004, 8)] := by decide

end Kraken.Promising.AArch64.EnvG.DirsNoFaultInExamples

#print axioms Kraken.Promising.AArch64.EnvG.DirsNoFaultInExamples.swpWorker_noFaultIn
#print axioms Kraken.Promising.AArch64.EnvG.DirsNoFaultInExamples.treiber2Worker_noFaultIn
