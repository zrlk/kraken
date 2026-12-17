/-
**`lowerAll`'s IR at the program facts `SFacts`** (AArch64): the twin of
`Spike/Lib/LowerX64/LowerProgC2X.lean`'s `lowerAll_x64F` (the `Accepted2`
statement is `Spike/Lib/LowerProgC2.lean`'s `lowerAll_accepted2_a64`).

- `lowerAll_a64F`.
-/
import Spike.Lib.LowerProgC2
import Spike.Lib.Src.SFacts

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Scc Scc.IR
open Scc.Lower
open Scc.Lower.Inv
open Spike.Lib.LowerShape

/-- **`lowerAll`'s IR at the program facts `SFacts`** (AArch64; `SFacts.low`). -/
theorem lowerAll_a64F (cfg : Config) {p : Prog} (H : SFacts p)
    {e : Scc.Lower.A64.Emitted} (h : Scc.Lower.A64.lowerAll? cfg p = .ok e) :
    ∃ ws rt, Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      rtFuncs cfg.arch cfg.layout (entry2 p) (setupWords2 p) (setupMask2 p) = .ok rt ∧
      (Scc.Lower.A64.lowerAll cfg p).low.checked = checked2 p ∧
      (Scc.Lower.A64.lowerAll cfg p).low.ir = progOf cfg.layout rt (funcs2 p ws) ∧
      (Scc.Lower.A64.lowerAll cfg p).low.marks = marksAll2 p ws := by
  obtain ⟨ws, rt, hws, hrt, hc, hir, hm⟩ := H.low cfg (Scc.Lower.InvA64.lowerAll?_low_a64 h)
  refine ⟨ws, rt, hws, hrt, ?_, ?_, ?_⟩ <;> simp only [Scc.Lower.A64.lowerAll, h]
  · exact hc
  · exact hir
  · exact hm

end Spike.Lib.LowerNode

/-- info: 'Spike.Lib.LowerNode.lowerAll_a64F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.lowerAll_a64F
