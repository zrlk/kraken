/-
Worked examples of the address-relative no-fault check `DirsNoFaultIn S`
(`Promising/EnvLinkTermX64.lean`) under rule H, x86-64.

As on AArch64 (`A64DirsNoFaultIn.lean`): `DirsNoFault` is false under rule H
for an access through a register; `DirsNoFaultIn S` asks only where the
trivial invariant environment on `S` runs the cell, and
`SharedEnv.Layout.Aligned S` passes the check.

- `spinWorkerG_noFaultIn`: the x64 spinlock worker (`lock cmpxchg` on the
  lock word, plain accesses to the counter).
- `treiberPusherX_noFaultIn`, `treiberPopperX_noFaultIn`: the x64 Treiber
  stack (pointer program: the popper reads through the loaded node `%rax`).
-/
import Kraken.Promising.SLR.EnvG.X64SpinLink
import Kraken.Promising.SLR.EnvG.X64TreiberSmoke

namespace Kraken.Promising.X64.EnvG.DirsNoFaultInExamples

open Kraken Kraken.Promising Kraken.Promising.X64

variable [layout : _root_.Layout]

/-- **The x64 spinlock worker never faults where `SharedEnv.inv S ⊤` runs
it**, for every aligned `S`. -/
theorem spinWorkerG_noFaultIn {S : SharedEnv.Layout} (hS : S.Aligned) :
    DirsNoFaultIn S (layout Kraken.Promising.X64.EnvG.Spin.spinWorkerG) := by
  dirs_no_fault_in Kraken.Promising.X64.EnvG.Spin.spinWorkerG hS

/-- **The x64 Treiber pusher never faults where `SharedEnv.inv S ⊤` runs it.** -/
theorem treiberPusherX_noFaultIn {S : SharedEnv.Layout} (hS : S.Aligned) :
    DirsNoFaultIn S (layout Kraken.Promising.X64.EnvG.TreiberX.treiberPusherX) := by
  dirs_no_fault_in Kraken.Promising.X64.EnvG.TreiberX.treiberPusherX hS

/-- **The x64 Treiber popper never faults where `SharedEnv.inv S ⊤` runs it.** -/
theorem treiberPopperX_noFaultIn {S : SharedEnv.Layout} (hS : S.Aligned) :
    DirsNoFaultIn S (layout Kraken.Promising.X64.EnvG.TreiberX.treiberPopperX) := by
  dirs_no_fault_in Kraken.Promising.X64.EnvG.TreiberX.treiberPopperX hS

/-- The runner's lock and counter words. -/
example : SharedEnv.Layout.Aligned [(0x1000, 4), (0x1100, 4)] := by decide

end Kraken.Promising.X64.EnvG.DirsNoFaultInExamples

#print axioms Kraken.Promising.X64.EnvG.DirsNoFaultInExamples.spinWorkerG_noFaultIn
#print axioms Kraken.Promising.X64.EnvG.DirsNoFaultInExamples.treiberPusherX_noFaultIn
#print axioms Kraken.Promising.X64.EnvG.DirsNoFaultInExamples.treiberPopperX_noFaultIn
