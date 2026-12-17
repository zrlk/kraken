/-
**The x86-64 templates of the IR steps** (the machine side of an edge).

Each closed-form block of `Spike/Lib/LowerX64/Construct.lean` and
`Construct1.lean`, run from a slot file where the IR valuation `ι` sits at
`rsOf` (`LocOk`), performs the IR step (`Spike.Lib.IR.IRStep`,
`Spike.Lib.IR.IRTerm`) of its instruction at `ι`: the outcome fixes the pc
after the block, and a next valuation sits at `rsOf` again once the pending
result is stored.

- `add_tmpl`: the checked `+` (`addChk`): falls through with the sum in
  `%rax` (its store pending) or jumps to the overflow label.
- `sub_tmpl`: the saturating `-` (`subSat`), the difference in `%rax`.
- `br_tmpl`: the integer `if`'s compare (`br eq`): jumps to `T` or falls
  through, slots unchanged.
- `ret_tmpl`: `ret a` (`ret [pa]`): the value in `%rax`, the frame popped.
-/
import Spike.Lib.LowerX64.LocOk
import Spike.Lib.LowerX64.Construct1
import Spike.Lib.IR.Step

namespace Spike.Lib.LowerX64

open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Spike.Lib Spike.Lib.X64
open Scc.Emit.X64 (Item)
open Spike.Lib.Form (opdVal irVal LocOk locOk_iff)
open Spike.Lib.LowerNode (setV)
open Spike.Lib.IR (IROut IRStep IRTerm)

/-- An operand `ι` values is at its slot's value (`LocOk`). -/
theorem opdVal_of_locOk {ι : Scc.IR.Reg → Option Nat} {sl : Int → BitVec 64} {fr : Scc.Emit.X64.Frame}
    (hl : LocOk (rsOf fr) ι sl) {a : Scc.IR.Operand} {v : Nat} {w : BitVec 64}
    (hv : irVal ι a = some v) (hw : opdVal (rsOf fr) sl a = some w.toNat) : w.toNat = v := by
  rw [locOk_iff.mp hl a v hv] at hw
  exact (Option.some.inj hw).symm

/-- **The checked `+`'s template**: the block `la ++ lb ++ addq; jc L` at
`ι` (operands valued `va`, `vb`) performs `addChk d a b`: a next valuation
falls through past the block, sitting at `rsOf` once `%rax` is stored at
`d`'s slot; the overflow abort jumps to `L`. Static offsets and slots
unchanged. -/
theorem add_tmpl {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    {a b : Scc.IR.Operand} {la lb : List Item} (ha : getOp fr .rax a = .ok la) (hb : getOp fr .rcx b = .ok lb)
    {d : Scc.IR.Reg} {off : Int} (hd : rsOf fr d = some off)
    (L : String) (lab : String → Int64) (pc : Int64) (σ : AS) {zs : List Nat}
    (hz : zs.length = (dirs (la ++ lb ++ addChecked L)).length) {am : AM}
    (ham : arun lab ((dirs (la ++ lb ++ addChecked L)).zip zs) ⟨pc, oB fr, σ⟩ = am)
    {ι : Scc.IR.Reg → Option Nat} {va vb : Nat} (hl : LocOk (rsOf fr) ι σ.slot)
    (hva : irVal ι a = some va) (hvb : irVal ι b = some vb) :
    am.so = oB fr ∧ am.σ.slot = σ.slot ∧ ∃ out, IRStep (.addChk d a b) ι out ∧
      (∀ ι', out = .next ι' →
        am.pc = pc + Int64.ofNat zs.sum ∧ LocOk (rsOf fr) ι' (upd σ.slot off (am.σ.regs.get64 .rax))) ∧
      (out = .abort .overflow → am.pc = lab L) := by
  subst ham
  obtain ⟨-, wa, wb, hwa, hwb, hpc, hso, h9, hsl⟩ := add_block hf h1 ha hb L lab pc σ hz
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
    exact locOk_bind_rsOf hf hl hd _
  · refine ⟨_, .addOvf hva hvb (by omega), fun _ he => (by cases he), fun _ => ?_⟩
    rw [hpc]; simp [hlt]

/-- **The saturating `-`'s template**: the block `la ++ lb ++ subSat` at
`ι` (operands valued `va`, `vb`) performs `subSat d a b`, falling through
past the block; the next valuation sits at `rsOf` once `%rax` is stored at
`d`'s slot. Static offsets and slots unchanged. -/
theorem sub_tmpl {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    {a b : Scc.IR.Operand} {la lb : List Item} (ha : getOp fr .rax a = .ok la) (hb : getOp fr .rcx b = .ok lb)
    {d : Scc.IR.Reg} {off : Int} (hd : rsOf fr d = some off)
    (lab : String → Int64) (pc : Int64) (σ : AS) {zs : List Nat}
    (hz : zs.length = (dirs (la ++ lb ++ subSatItems)).length) {am : AM}
    (ham : arun lab ((dirs (la ++ lb ++ subSatItems)).zip zs) ⟨pc, oB fr, σ⟩ = am)
    {ι : Scc.IR.Reg → Option Nat} {va vb : Nat} (hl : LocOk (rsOf fr) ι σ.slot)
    (hva : irVal ι a = some va) (hvb : irVal ι b = some vb) :
    am.so = oB fr ∧ am.σ.slot = σ.slot ∧ am.pc = pc + Int64.ofNat zs.sum ∧ ∃ ι', IRStep (.subSat d a b) ι (.next ι') ∧
      LocOk (rsOf fr) ι' (upd σ.slot off (am.σ.regs.get64 .rax)) := by
  subst ham
  obtain ⟨-, wa, wb, hwa, hwb, hpc, hso, h9, hsl⟩ := sub_block hf h1 ha hb lab pc σ hz
  have ea := opdVal_of_locOk hl hva hwa
  have eb := opdVal_of_locOk hl hvb hwb
  subst ea eb
  refine ⟨hso, hsl, hpc, _, .subSat hva hvb, ?_⟩
  rw [← h9]
  exact locOk_bind_rsOf hf hl hd _

/-- **The `if`'s compare template**: the block `la ++ lb ++ cmpq; je T` at
`ι` (operands valued `va`, `vb`) performs `br eq a b T F`: on equal values
it jumps to `T`, else it falls through past the block (the code at `F`).
Static offsets and slots unchanged. -/
theorem br_tmpl {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    {a b : Scc.IR.Operand} {la lb : List Item} (ha : getOp fr .rax a = .ok la) (hb : getOp fr .rcx b = .ok lb)
    (T Fl : Scc.IR.Label) (lab : String → Int64) (pc : Int64) (σ : AS) {zs : List Nat}
    (hz : zs.length = (brDirs la lb T).length) {am : AM}
    (ham : arun lab ((brDirs la lb T).zip zs) ⟨pc, oB fr, σ⟩ = am)
    {ι : Scc.IR.Reg → Option Nat} {va vb : Nat} (hl : LocOk (rsOf fr) ι σ.slot)
    (hva : irVal ι a = some va) (hvb : irVal ι b = some vb) :
    am.so = oB fr ∧ am.σ.slot = σ.slot ∧
      IRTerm (.br .eq a b T Fl) ι (.jump (if va = vb then T else Fl) ι) ∧
      am.pc = (if va = vb then lab T else pc + Int64.ofNat zs.sum) := by
  subst ham
  obtain ⟨-, wa, wb, hwa, hwb, hpc, hso, hsl⟩ := br_block hf h1 ha hb T lab pc σ hz
  have ea := opdVal_of_locOk hl hva hwa
  have eb := opdVal_of_locOk hl hvb hwb
  subst ea eb
  refine ⟨hso, hsl, .brEq hva hvb, ?_⟩
  rw [hpc]
  by_cases h : wa = wb
  · simp [h]
  · have : wa.toNat ≠ wb.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
    simp [h, this]

/-- **`ret`'s template**: the block `l ++ epi` (the load of `pa` into
`%rax`, the epilogue, `ret`) at `ι` (`pa` valued `v`) performs `ret [pa]`:
`%rax` holds `v`, the pc is the return address saved at `8(%rbp)`, `%rbp`
the frame pointer saved at `0(%rbp)`, the frame popped. -/
theorem ret_tmpl {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    {pa : Scc.IR.Operand} {l : List Item} (ha : getOp fr .rax pa = .ok l)
    (lab : String → Int64) (pc : Int64) (σ : AS) {zs : List Nat}
    (hz : zs.length = (dirs (l ++ epiItems)).length) {am : AM}
    (ham : arun lab ((dirs (l ++ epiItems)).zip zs) ⟨pc, oB fr, σ⟩ = am)
    {ι : Scc.IR.Reg → Option Nat} {v : Nat} (hl : LocOk (rsOf fr) ι σ.slot) (hv : irVal ι pa = some v) :
    IRTerm (.ret [pa]) ι (.ret [v]) ∧ (am.σ.regs.get64 .rax).toNat = v ∧ am.pc = Int64.ofBitVec (σ.slot 8) ∧
      am.so = ⟨16, []⟩ ∧ am.σ.regs.get64 .rbp = σ.slot 0 := by
  subst ham
  obtain ⟨dl, hdl⟩ := dirs_getOp ha
  have hds : dirs (l ++ epiItems) = dirs l ++ epi := by rw [dirs_append]; rfl
  rw [hds, hdl] at hz
  match zs, hz with
  | [z0, z1, z2, z3], _ =>
  have hsplit : (dirs (l ++ epiItems)).zip [z0, z1, z2, z3] = (dirs l).zip [z0] ++ epi.zip [z1, z2, z3] := by
    rw [hds, hdl]; rfl
  obtain ⟨w, hw, hrun⟩ := arun_getOp hf h1 (by decide) ha lab pc σ (zs := [z0]) (by simp [hdl])
  have e := opdVal_of_locOk hl hv hw
  subst e
  rw [hsplit, arun_append, hrun]
  obtain ⟨hpc, hso, hsl, -, hbp, -, hr0⟩ := arun_epi lab
    (pc + Int64.ofNat [z0].sum) (-(fr.size : Int)) { σ with regs := σ.regs.set64 .rax w } z1 z2 z3
  refine ⟨.ret (by simp [Spike.Lib.IR.irVals, hv]), ?_, ?_, ?_, ?_⟩
  · show ((arun _ _ ⟨_, oR _, _⟩).σ.regs.get64 .rax).toNat = _
    rw [hr0 .rax (by decide) (by decide), Reg64s.get64_set64_self]
  · exact hpc
  · exact hso
  · exact hbp

end Spike.Lib.LowerX64
