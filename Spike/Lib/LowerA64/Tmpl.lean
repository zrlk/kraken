/-
**The AArch64 templates of the IR steps** (the machine side of an edge).

Each closed-form block of `Spike/Lib/LowerA64/Construct.lean` and
`Construct1.lean`, run from a slot file where the IR valuation `ι` sits at
`rsOf` (`LocOk`), performs the IR step (`Spike.Lib.IR.IRStep`,
`Spike.Lib.IR.IRTerm`) of its instruction at `ι`: the outcome fixes the pc
after the block, and a next valuation sits at `rsOf` again once the pending
result is stored. The twin of `Spike/Lib/LowerX64/Tmpl.lean`.

- `add_tmpl`: the checked `+` (`addChk`): falls through with the sum in
  `x9` (its store pending) or branches to the overflow label.
- `sub_tmpl`: the saturating `-` (`subSat`), the difference in `x9`.
- `br_tmpl`: the integer `if`'s compare (`br eq`): branches to `T` or falls
  through, slots unchanged.
- `ret_tmpl`: `ret a` (`ret [pa]`): the value in `x0`, the frame popped.
-/
import Spike.Lib.LowerA64.LocOk
import Spike.Lib.LowerA64.Construct1
import Spike.Lib.IR.Step

namespace Spike.Lib.LowerA64

open Kraken Kraken.AArch64.Parser Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Spike.Lib Spike.Lib.A64.Flow
open Scc.Emit.A64 Scc.Lower.InvA64
open Spike.Lib.Form (opdVal irVal LocOk locOk_iff)
open Spike.Lib.IR (IROut IRStep IRTerm)

/-- An operand `ι` values is at its slot's value (`LocOk`). -/
theorem opdVal_of_locOk {ι : Scc.IR.Reg → Option Nat} {sl : Int → BitVec 64} {cx : FnCtx}
    (hl : LocOk (rsOf cx) ι sl) {a : Scc.IR.Operand} {v : Nat} {w : BitVec 64}
    (hv : irVal ι a = some v) (hw : opdVal (rsOf cx) sl a = some w.toNat) : w.toNat = v := by
  rw [locOk_iff.mp hl a v hv] at hw
  exact (Option.some.inj hw).symm

/-- **The checked `+`'s template**: the block `la ++ lb ++ adds; b.cs L` at
`ι` (operands valued `va`, `vb`) performs `addChk d a b`: a next valuation
falls through past the block, sitting at `rsOf` once `x9` is stored at
`d`'s slot; the overflow abort branches to `L`. Static offsets and slots
unchanged. -/
theorem add_tmpl {cx : FnCtx} (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0)
    {a b : Scc.IR.Operand} {la lb : List Item} (ha : cx.getOp .X9 a = .ok la) (hb : cx.getOp .X10 b = .ok lb)
    {d : Scc.IR.Reg} {k : Int} (hd : rsOf cx d = some k) (L : Label) (lab : Label → Int64) (pc : Int64) (σ : AS)
    {am : AM} (ham : arun lab (directives (la ++ lb ++ addChecked .X9 .X9 .X10 L)) ⟨pc, ⟨-(cx.frame : Int), []⟩, σ⟩ = am)
    {ι : Scc.IR.Reg → Option Nat} {va vb : Nat} (hl : LocOk (rsOf cx) ι σ.slot)
    (hva : irVal ι a = some va) (hvb : irVal ι b = some vb) :
    am.so = ⟨-(cx.frame : Int), []⟩ ∧ am.σ.slot = σ.slot ∧ ∃ out, IRStep (.addChk d a b) ι out ∧
      (∀ ι', out = .next ι' →
        am.pc = pc + Int64.ofNat (4 * (directives (la ++ lb ++ addChecked .X9 .X9 .X10 L)).length) ∧
        LocOk (rsOf cx) ι' (upd σ.slot k am.σ.regs.X9.toBitVec)) ∧
      (out = .abort .overflow → am.pc = lab L) := by
  subst ham
  obtain ⟨-, wa, wb, hwa, hwb, hpc, hso, h9, hsl⟩ := add_block hf h1 h16 ha hb L lab pc σ
  have ea := opdVal_of_locOk hl hva hwa
  have eb := opdVal_of_locOk hl hvb hwb
  subst ea eb
  refine ⟨hso, hsl, ?_⟩
  by_cases hlt : wa.toNat + wb.toNat < 2 ^ 64
  · refine ⟨_, .addOk hva hvb hlt, fun ι' he => ?_, fun he => by cases he⟩
    injection he with he
    subst he
    refine ⟨by rw [hpc]; simp [hlt], ?_⟩
    have hs : (wa + wb).toNat = wa.toNat + wb.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hlt
    rw [h9, ← hs]
    exact locOk_bind_rsOf hl hd _
  · refine ⟨_, .addOvf hva hvb (by omega), fun _ he => (by cases he), fun _ => ?_⟩
    rw [hpc]; simp [hlt]

/-- **The saturating `-`'s template**: the block `la ++ lb ++ subs; csel`
at `ι` (operands valued `va`, `vb`) performs `subSat d a b`, falling through
past the block; the next valuation sits at `rsOf` once `x9` is stored at
`d`'s slot. Static offsets and slots unchanged. -/
theorem sub_tmpl {cx : FnCtx} (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0)
    {a b : Scc.IR.Operand} {la lb : List Item} (ha : cx.getOp .X9 a = .ok la) (hb : cx.getOp .X10 b = .ok lb)
    {d : Scc.IR.Reg} {k : Int} (hd : rsOf cx d = some k) (lab : Label → Int64) (pc : Int64) (σ : AS)
    {am : AM} (ham : arun lab (directives (la ++ lb ++ subSat .X9 .X9 .X10)) ⟨pc, ⟨-(cx.frame : Int), []⟩, σ⟩ = am)
    {ι : Scc.IR.Reg → Option Nat} {va vb : Nat} (hl : LocOk (rsOf cx) ι σ.slot)
    (hva : irVal ι a = some va) (hvb : irVal ι b = some vb) :
    am.so = ⟨-(cx.frame : Int), []⟩ ∧ am.σ.slot = σ.slot ∧
      am.pc = pc + Int64.ofNat (4 * (directives (la ++ lb ++ subSat .X9 .X9 .X10)).length) ∧
      ∃ ι', IRStep (.subSat d a b) ι (.next ι') ∧ LocOk (rsOf cx) ι' (upd σ.slot k am.σ.regs.X9.toBitVec) := by
  subst ham
  obtain ⟨-, wa, wb, hwa, hwb, hpc, hso, h9, hsl⟩ := sub_block hf h1 h16 ha hb lab pc σ
  have ea := opdVal_of_locOk hl hva hwa
  have eb := opdVal_of_locOk hl hvb hwb
  subst ea eb
  refine ⟨hso, hsl, hpc, _, .subSat hva hvb, ?_⟩
  rw [← h9]
  exact locOk_bind_rsOf hl hd _

/-- **The `if`'s compare template**: the block `la ++ lb ++ cmp; b.eq T` at
`ι` (operands valued `va`, `vb`) performs `br eq a b T F`: on equal values
it branches to `T`, else it falls through past the block (the code at `F`).
Static offsets and slots unchanged. -/
theorem br_tmpl {cx : FnCtx} (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0)
    {a b : Scc.IR.Operand} {la lb : List Item} (ha : cx.getOp .X9 a = .ok la) (hb : cx.getOp .X10 b = .ok lb)
    (T Fl : Label) (lab : Label → Int64) (pc : Int64) (σ : AS)
    {am : AM} (ham : arun lab (brDirs la lb T) ⟨pc, ⟨-(cx.frame : Int), []⟩, σ⟩ = am)
    {ι : Scc.IR.Reg → Option Nat} {va vb : Nat} (hl : LocOk (rsOf cx) ι σ.slot)
    (hva : irVal ι a = some va) (hvb : irVal ι b = some vb) :
    am.so = ⟨-(cx.frame : Int), []⟩ ∧ am.σ.slot = σ.slot ∧
      IRTerm (.br .eq a b T Fl) ι (.jump (if va = vb then T else Fl) ι) ∧
      am.pc = (if va = vb then lab T else pc + Int64.ofNat (4 * (brDirs la lb T).length)) := by
  subst ham
  obtain ⟨-, wa, wb, hwa, hwb, hpc, hso, hsl⟩ := br_block hf h1 h16 ha hb T lab pc σ
  have ea := opdVal_of_locOk hl hva hwa
  have eb := opdVal_of_locOk hl hvb hwb
  subst ea eb
  refine ⟨hso, hsl, .brEq hva hvb, ?_⟩
  rw [hpc]
  by_cases h : wa = wb
  · simp [h]
  · have : wa.toNat ≠ wb.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
    simp [h, this]

/-- **`ret`'s template**: the block `l ++ epi` (the load of `pa` into `x0`,
the epilogue of a frame of at least 16 bytes) at `ι` (`pa` valued `v`)
performs `ret [pa]`: `x0` holds `v`, the pc is the return address saved at
`-8`, `x29`/`x30` the pair saved at `-16`/`-8`, the frame popped. -/
theorem ret_tmpl {cx : FnCtx} (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (hge : 16 ≤ cx.frame)
    {pa : Scc.IR.Operand} {l : List Item} (ha : cx.getOp .X0 pa = .ok l) (lab : Label → Int64) (pc : Int64)
    (σ : AS) {am : AM}
    (ham : arun lab (directives l ++ epi (Int64.ofInt cx.frame)) ⟨pc, ⟨-(cx.frame : Int), []⟩, σ⟩ = am)
    {ι : Scc.IR.Reg → Option Nat} {v : Nat} (hl : LocOk (rsOf cx) ι σ.slot) (hv : irVal ι pa = some v) :
    IRTerm (.ret [pa]) ι (.ret [v]) ∧ am.σ.regs.X0.toBitVec.toNat = v ∧ am.pc = Int64.ofBitVec (σ.slot (-8)) ∧
      am.so = ⟨0, []⟩ ∧ am.σ.regs.X29.toBitVec = σ.slot (-16) ∧ am.σ.regs.X30.toBitVec = σ.slot (-8) := by
  subst ham
  have hF64 : (Int64.ofInt cx.frame).toInt = cx.frame := toInt_ofInt_small (by omega) (by omega)
  obtain ⟨w, hw, hrun⟩ := arun_getOp hf h1 ha lab pc σ
  have e := opdVal_of_locOk hl hv hw
  subst e
  rw [arun_append, hrun]
  obtain ⟨hpc, hso, -, -, h29, h30, hr0⟩ := arun_epi lab
    (pc + Int64.ofNat (4 * (directives l).length)) (-(cx.frame : Int)) { σ with regs := σ.regs.setXReg .X0 w }
    (Int64.ofInt cx.frame)
  have h8 : (Int64.ofInt cx.frame - 8).toInt = cx.frame - 8 := by
    rw [Int64.toInt_sub, show (8 : Int64).toInt = 8 from rfl, bmod_sub (by omega) (by rw [hF64]; omega), hF64]
  have h16' : (Int64.ofInt cx.frame - 16).toInt = cx.frame - 16 := by
    rw [Int64.toInt_sub, show (16 : Int64).toInt = 16 from rfl, bmod_sub (by omega) (by rw [hF64]; omega), hF64]
  rw [h8, show -(cx.frame : Int) + (cx.frame - 8) = -8 by omega] at hpc h30
  rw [h16', show -(cx.frame : Int) + (cx.frame - 16) = -16 by omega] at h29
  rw [hF64, show -(cx.frame : Int) + cx.frame = 0 by omega] at hso
  refine ⟨.ret (by simp [Spike.Lib.IR.irVals, hv]), ?_, hpc, hso, h29, h30⟩
  have := hr0 .X0 (by decide) (by decide)
  simp only [Reg64s.getXReg_X0] at this
  rw [this]; simp

end Spike.Lib.LowerA64
