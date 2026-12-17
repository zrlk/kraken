/-
**The x86-64 templates of the scalar IR steps** (`Spike.Lib.IR.IRArith`):
the blocks of `print`'s argument block (`Spike/Lib/LowerX64/PrintArgs.lean`),
run from a slot file where the IR valuation `ι` sits at `rsOf` (`LocOk`),
perform the step, and the next valuation sits at `rsOf` after the block.

- `ext32_tmpl`: `ext false .w32` (`movl %eax, %eax` and the store).
- `addW_tmpl`: `bin .add` (`addq` and the store).
- `selUlt_tmpl`: `select .ult` (`cmpq`, `movq`, `cmovb` and the store).
-/
import Spike.Lib.LowerX64.PrintArgs
import Spike.Lib.LowerX64.Tmpl
import Spike.Lib.IR.StepArith

namespace Spike.Lib.LowerX64

open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Spike.Lib Spike.Lib.X64
open Scc.Emit.X64 (Item)
open Spike.Lib.Form (opdVal irVal LocOk)
open Spike.Lib.LowerNode (setV)
open Spike.Lib.IR (IROut IRArith)

section Tmpl

variable {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31) (lab : String → Int64)

theorem toNat_take32 (v : BitVec 64) : ((v.take 32).setWidth 64).toNat = v.toNat % 2 ^ 32 := by
  simp [BitVec.take, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  omega

include hf h1 in
/-- **`ext false .w32`'s template**: from `ι` at the slots, the block runs into
slots where the step's next valuation sits. -/
theorem ext32_tmpl {a : Scc.IR.Operand} {la : List Item} (ha : getOp fr .rax a = .ok la) {d : Scc.IR.Reg}
    {off : Int} (hd : rsOf fr d = some off) (σ : AS) {ι : Scc.IR.Reg → Option Nat}
    (hl : LocOk (rsOf fr) ι σ.slot) {va : Nat} (hva : irVal ι a = some va) :
    ∃ ι', IRArith (.ext false .w32 d a) ι (.next ι') ∧
      RunsP lab (oB fr) (dirs la ++ [ext32D, stDir off]) σ (fun σ' => LocOk (rsOf fr) ι' σ'.slot) := by
  obtain ⟨w, hw, hr⟩ := ext32_runs hf h1 lab ha hd σ
  have hwv := opdVal_of_locOk hl hva hw
  refine ⟨_, .ext32 hva, hr.mono fun σ' e => ?_⟩
  rw [e]
  have h := locOk_bind_rsOf hf hl hd ((w.take 32).setWidth 64)
  rwa [toNat_take32, hwv] at h

include hf h1 in
/-- **`bin .add`'s template** (the wrapping sum). -/
theorem addW_tmpl {a b : Scc.IR.Operand} {la lb : List Item} (ha : getOp fr .rax a = .ok la)
    (hb : getOp fr .rcx b = .ok lb) {d : Scc.IR.Reg} {off : Int} (hd : rsOf fr d = some off) (σ : AS)
    {ι : Scc.IR.Reg → Option Nat} (hl : LocOk (rsOf fr) ι σ.slot) {va vb : Nat}
    (hva : irVal ι a = some va) (hvb : irVal ι b = some vb) :
    ∃ ι', IRArith (.bin .add d a b) ι (.next ι') ∧
      RunsP lab (oB fr) (dirs la ++ dirs lb ++ [addD, stDir off]) σ (fun σ' => LocOk (rsOf fr) ι' σ'.slot) := by
  obtain ⟨wa, wb, hwa, hwb, hr⟩ := add_runs hf h1 lab ha hb hd σ
  have ea := opdVal_of_locOk hl hva hwa
  have eb := opdVal_of_locOk hl hvb hwb
  refine ⟨_, .add hva hvb, hr.mono fun σ' e => ?_⟩
  rw [e]
  have h := locOk_bind_rsOf hf hl hd (wa + wb)
  rwa [BitVec.toNat_add, ea, eb] at h

include hf h1 in
/-- **`select .ult`'s template**. -/
theorem selUlt_tmpl {a b t f : Scc.IR.Operand} {la lb lt lf : List Item} (ht : getOp fr .rdx t = .ok lt)
    (hfo : getOp fr .rsi f = .ok lf) (ha : getOp fr .rax a = .ok la) (hb : getOp fr .rcx b = .ok lb)
    {d : Scc.IR.Reg} {off : Int} (hd : rsOf fr d = some off) (σ : AS)
    {ι : Scc.IR.Reg → Option Nat} (hl : LocOk (rsOf fr) ι σ.slot) {va vb vt vf : Nat}
    (hva : irVal ι a = some va) (hvb : irVal ι b = some vb) (hvt : irVal ι t = some vt)
    (hvf : irVal ι f = some vf) :
    ∃ ι', IRArith (.select .ult d a b t f) ι (.next ι') ∧
      RunsP lab (oB fr) (dirs lt ++ dirs lf ++ dirs la ++ dirs lb ++ [cmpD, movRsiD, cmovD .c, stDir off]) σ
        (fun σ' => LocOk (rsOf fr) ι' σ'.slot) := by
  obtain ⟨wa, wb, wt, wf, hwa, hwb, hwt, hwf, hr⟩ := select_runs hf h1 lab ht hfo ha hb hd σ
  have ea := opdVal_of_locOk hl hva hwa
  have eb := opdVal_of_locOk hl hvb hwb
  have et := opdVal_of_locOk hl hvt hwt
  have ef := opdVal_of_locOk hl hvf hwf
  refine ⟨_, .selUlt hva hvb hvt hvf, hr.mono fun σ' e => ?_⟩
  rw [e]
  have hc' : (wa.toNat < wb.toNat) = (va < vb) := by rw [ea, eb]
  by_cases hc : va < vb
  · have h := locOk_bind_rsOf hf hl hd wt
    rw [et] at h
    simpa only [hc', hc, ite_true] using h
  · have h := locOk_bind_rsOf hf hl hd wf
    rw [ef] at h
    simpa only [hc', hc, ite_false] using h

end Tmpl

end Spike.Lib.LowerX64
