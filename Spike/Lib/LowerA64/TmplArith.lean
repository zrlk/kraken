/-
**The AArch64 templates of the scalar IR steps** (`Spike.Lib.IR.IRArith`):
the instructions of `print`'s argument block
(`Spike/Lib/LowerA64/PrintArgs.lean`), run from a slot file where the IR
valuation `ι` sits at `rsOf` (`LocOk`), perform the step, and the next
valuation sits at `rsOf` after the code; the twin of
`Spike/Lib/LowerX64/TmplArith.lean`.

- `ext32_tmpl`: `ext false .w32` (`ubfm` and the store).
- `binW_tmpl`: `bin .add` and `bin .mul` (wrapping).
- `selUlt_tmpl`: `select .ult` (`cmp`, `csel lo` and the store).
-/
import Spike.Lib.LowerA64.PrintArgs
import Spike.Lib.LowerA64.Tmpl
import Spike.Lib.IR.StepArith

namespace Spike.Lib.LowerA64

open Kraken Kraken.AArch64.Parser Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Spike.Lib Spike.Lib.A64.Flow
open Scc.Emit.A64 Scc.Lower.InvA64
open Spike.Lib.Form (opdVal irVal LocOk)
open Spike.Lib.LowerNode (setV)
open Spike.Lib.IR (IROut IRArith)

section Tmpl

variable {c : FnCtx} (hf : FrameOk c) (h1 : c.frame ≤ 4095)

theorem toNat_take32 (v : BitVec 64) : ((v.take 32).setWidth 64).toNat = v.toNat % 2 ^ 32 := by
  simp [BitVec.take, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  omega

theorem rsOf_of_slotOff {d : Scc.IR.Reg} {off : Int} (hd : c.slotOff d = .ok off) :
    rsOf c d = some (off - c.frame) := by
  simp [rsOf, hd]

include hf h1 in
/-- **`ext false .w32`'s template**: from `ι` at the slots, the code runs
into slots where the step's next valuation sits. -/
theorem ext32_tmpl {k : Nat} {d : Scc.IR.Reg} {o : Scc.IR.Operand} {l : List Item}
    (h : c.inst k (.ext false .w32 d o) = .ok l) (lab : Label → Int64) (pc : Int64) (σ : AS)
    {ι : Scc.IR.Reg → Option Nat} (hl : LocOk (rsOf c) ι σ.slot) {vo : Nat} (hvo : irVal ι o = some vo) :
    ∃ ι', IRArith (.ext false .w32 d o) ι (.next ι') ∧ ∃ σ' : AS,
      arun lab (directives l) ⟨pc, oF c, σ⟩ = ⟨pc + Int64.ofNat (4 * (directives l).length), oF c, σ'⟩ ∧
      LocOk (rsOf c) ι' σ'.slot := by
  obtain ⟨off, hd, w, hw, rg, hr⟩ := ext32_step hf h1 h lab pc σ
  have hwv := opdVal_of_locOk hl hvo hw
  refine ⟨_, .ext32 hvo, _, hr, ?_⟩
  have h := locOk_bind_rsOf hl (rsOf_of_slotOff hd) ((w.take 32).setWidth 64)
  rwa [toNat_take32, hwv] at h

include hf h1 in
/-- **`bin .add`'s and `bin .mul`'s template** (wrapping). -/
theorem binW_tmpl {k : Nat} {op : Scc.IR.BinOp} (hop : op = .add ∨ op = .mul) {d : Scc.IR.Reg}
    {a b : Scc.IR.Operand} {l : List Item}
    (h : c.inst k (.bin op d a b) = .ok l) (lab : Label → Int64) (pc : Int64) (σ : AS)
    {ι : Scc.IR.Reg → Option Nat} (hl : LocOk (rsOf c) ι σ.slot) {va vb : Nat}
    (hva : irVal ι a = some va) (hvb : irVal ι b = some vb) :
    ∃ ι', IRArith (.bin op d a b) ι (.next ι') ∧ ∃ σ' : AS,
      arun lab (directives l) ⟨pc, oF c, σ⟩ = ⟨pc + Int64.ofNat (4 * (directives l).length), oF c, σ'⟩ ∧
      LocOk (rsOf c) ι' σ'.slot := by
  obtain ⟨off, hd, wa, wb, hwa, hwb, rg, hr⟩ := bin_step hf h1 hop h lab pc σ
  have ea := opdVal_of_locOk hl hva hwa
  have eb := opdVal_of_locOk hl hvb hwb
  rcases hop with rfl | rfl
  · refine ⟨_, .add hva hvb, _, hr, ?_⟩
    have h := locOk_bind_rsOf hl (rsOf_of_slotOff hd) (wa + wb)
    simpa only [ite_true, BitVec.toNat_add, ea, eb] using h
  · refine ⟨_, .mul hva hvb, _, hr, ?_⟩
    have h := locOk_bind_rsOf hl (rsOf_of_slotOff hd) (wa * wb)
    simpa only [show (Scc.IR.BinOp.mul = .add) = False by simp, ite_false, BitVec.toNat_mul, ea, eb] using h

include hf h1 in
/-- **`select .ult`'s template**. -/
theorem selUlt_tmpl {k : Nat} {d : Scc.IR.Reg} {a b t f : Scc.IR.Operand} {l : List Item}
    (h : c.inst k (.select .ult d a b t f) = .ok l) (lab : Label → Int64) (pc : Int64) (σ : AS)
    {ι : Scc.IR.Reg → Option Nat} (hl : LocOk (rsOf c) ι σ.slot) {va vb vt vf : Nat}
    (hva : irVal ι a = some va) (hvb : irVal ι b = some vb) (hvt : irVal ι t = some vt)
    (hvf : irVal ι f = some vf) :
    ∃ ι', IRArith (.select .ult d a b t f) ι (.next ι') ∧ ∃ σ' : AS,
      arun lab (directives l) ⟨pc, oF c, σ⟩ = ⟨pc + Int64.ofNat (4 * (directives l).length), oF c, σ'⟩ ∧
      LocOk (rsOf c) ι' σ'.slot := by
  obtain ⟨off, hd, wa, wb, wt, wf, hwa, hwb, hwt, hwf, rg, st, hr⟩ := select_step hf h1 h lab pc σ
  have ea := opdVal_of_locOk hl hva hwa
  have eb := opdVal_of_locOk hl hvb hwb
  have et := opdVal_of_locOk hl hvt hwt
  have ef := opdVal_of_locOk hl hvf hwf
  refine ⟨_, .selUlt hva hvb hvt hvf, _, hr, ?_⟩
  have hc' : (wa.toNat < wb.toNat) = (va < vb) := by rw [ea, eb]
  by_cases hc : va < vb
  · have h := locOk_bind_rsOf hl (rsOf_of_slotOff hd) wt
    rw [et] at h
    simpa only [hc', hc, ite_true] using h
  · have h := locOk_bind_rsOf hl (rsOf_of_slotOff hd) wf
    rw [ef] at h
    simpa only [hc', hc, ite_false] using h

end Tmpl

end Spike.Lib.LowerA64
