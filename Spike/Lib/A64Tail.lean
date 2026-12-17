/-
**A tail call's frame exit** (AArch64): the epilogue with its `ret`
replaced by `b f` (`x29`, `x30` restored, `sp` popped, `b f`).

- `tepi`, `arun_tepi`, `okBlk_tepi`: the exit and the jump, its run and
  cover;
- `directives_leaveT`: a tail call's code after its argument loads is
  `tepi` (the function's `leave` and `b f`).
-/
import Spike.Lib.A64Ret
import Spike.Lib.LowerA64.Node

open Kraken Kraken.AArch64.Parser Spike.Lib.A64.Flow Spike.Lib
open Scc.Emit.A64 Scc.Lower.InvA64

set_option linter.unusedSimpArgs false

namespace Spike.Lib.LowerA64

/-- **The frame's exit and the jump**: `epi F` with its `ret` replaced by
`b f`. -/
def tepi (F : Int64) (f : Label) : List Directive := (epi F).take 3 ++ jmpDirs f

theorem arun_tepi (lab : Label → Int64) (pc : Int64) (sp : Int) (σ : AS) (F : Int64) (f : Label) :
    (arun lab (tepi F f) ⟨pc, ⟨sp, []⟩, σ⟩).pc = lab f ∧
    (arun lab (tepi F f) ⟨pc, ⟨sp, []⟩, σ⟩).so = ⟨sp + F.toInt, []⟩ ∧
    (arun lab (tepi F f) ⟨pc, ⟨sp, []⟩, σ⟩).σ.slot = σ.slot ∧
    (arun lab (tepi F f) ⟨pc, ⟨sp, []⟩, σ⟩).σ.status = σ.status ∧
    (arun lab (tepi F f) ⟨pc, ⟨sp, []⟩, σ⟩).σ.regs.X29.toBitVec = σ.slot (sp + (F - 16).toInt) ∧
    (arun lab (tepi F f) ⟨pc, ⟨sp, []⟩, σ⟩).σ.regs.X30.toBitVec = σ.slot (sp + (F - 8).toInt) ∧
    ∀ r, r ≠ .X29 → r ≠ .X30 → (arun lab (tepi F f) ⟨pc, ⟨sp, []⟩, σ⟩).σ.regs.getXReg r = σ.regs.getXReg r := by
  simp only [tepi, epi, List.take, arun, List.foldl_append, List.foldl, dstep_rw]
  simp [jmpDirs, directives, jmp, ins, A64.Flow.dstep, classify, RegOnly, AI.so, AI.step, AI.tgt, soReg, regRes, AI.toDir,
    RW.val, Operation.interp, MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64, ConstExpr.interp,
    SO.set, ExtOrImmReg.interp, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, SO.get]
  intro r h1 h2
  cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem okBlk_tepi {F : Int64} (h16 : F.toInt % 16 = 0) (hF : 16 ≤ F.toInt) (f : Label) :
    okBlk (-F.toInt) 0 ⟨-F.toInt, []⟩ (tepi F f) = true := by
  simp [tepi, epi, jmpDirs, directives, jmp, ins, RW.dir, AI.toDir, okBlk, classify, RegOnly, AI.ok, AI.so,
    AI.isTerm, soReg, SO.kill, SO.killZ, rm, offOk, SO.set, SO.get, bmod_sub (by omega : (0:Int) ≤ 16) hF,
    bmod_sub (by omega : (0:Int) ≤ 8) (by omega : (8:Int) ≤ F.toInt)]
  all_goals (repeat' constructor) <;> first | omega | exact decide_eq_true (by omega)

/-- **A tail call's code after its argument loads** is the frame's exit and
`b f`. -/
theorem directives_leaveT {cx : FnCtx} (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (l : List Item) (f : Label) :
    directives (l ++ cx.leave ++ [jmp f]) = directives l ++ tepi (Int64.ofInt cx.frame) f := by
  have hs : cx.frame ≤ 32768 := by omega
  rw [leave_eq hf hs, addImm_small _ (by omega) (by omega)]
  simp [directives_append, directives, tepi, epi, jmpDirs, RW.dir, AI.toDir, i64, ins, rz, spW64, ofInt_sub_lit]

end Spike.Lib.LowerA64
