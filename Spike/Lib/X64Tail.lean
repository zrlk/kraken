/-
**A tail call's block** (x86-64): the argument words into `%rdi`, `%rsi`,
… (`argRegsT`, each a frame cell or an immediate), the frame's teardown
(`movq %rbp, %rsp`, `popq %rbp`) and `jmp f`; the twin of `X64Ret`'s return
block with the `ret` replaced by the jump.

- `tepi`, `arun_tepi`, `okBlk_tepi`: the teardown and the jump;
- `tailBlk`, `tailBlk_ok`, `tailBlk_run`: the whole block, its cover and
  its run: the pc `f`'s label, `%rsp` at offset `8` (the caller's return
  address still pushed), the cells and flags unchanged, `%rbp` restored
  and each argument register holding its word.
-/
import Spike.Lib.X64Ret
import Spike.Lib.LowerX64.Construct1

open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64 Spike.Lib

set_option linter.unusedSimpArgs false

namespace Spike.Lib.X64

/-- **The teardown and the jump**: `movq %rbp, %rsp`, `popq %rbp`, `jmp f`. -/
def tepi (f : String) : List Directive := epi.take 2 ++ Spike.Lib.LowerX64.jmpDirs f

theorem arun_tepi (lab : String → Int64) (pc : Int64) (sp : Int) (σ : AS) (f : String) (z0 z1 z2 : Nat) :
    (arun lab ((tepi f).zip [z0, z1, z2]) ⟨pc, oR sp, σ⟩).pc = lab f ∧
    (arun lab ((tepi f).zip [z0, z1, z2]) ⟨pc, oR sp, σ⟩).so = ⟨8, []⟩ ∧
    (arun lab ((tepi f).zip [z0, z1, z2]) ⟨pc, oR sp, σ⟩).σ.slot = σ.slot ∧
    (arun lab ((tepi f).zip [z0, z1, z2]) ⟨pc, oR sp, σ⟩).σ.status = σ.status ∧
    (arun lab ((tepi f).zip [z0, z1, z2]) ⟨pc, oR sp, σ⟩).σ.regs.get64 .rbp = σ.slot 0 ∧
    (arun lab ((tepi f).zip [z0, z1, z2]) ⟨pc, oR sp, σ⟩).σ.regs.get64 .rsp = σ.regs.get64 .rbp + 8#64 ∧
    ∀ r, r ≠ .rbp → r ≠ .rsp →
      (arun lab ((tepi f).zip [z0, z1, z2]) ⟨pc, oR sp, σ⟩).σ.regs.get64 r = σ.regs.get64 r := by
  simp [tepi, epi, Spike.Lib.LowerX64.jmpDirs, Scc.Emit.X64.i64, Scc.Emit.X64.op, Scc.Emit.X64.rel, arun, dstep, AI.toDir,
    classify, RegOnly, AI.so, AI.step, AI.tgt, soReg, regDst, regRes,
    Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, Reg64s.set,
    SO.set, SO.get, SO.kill, lk, rm, Reg.base]
  intro r h1 h2
  simp [h1, h2]

theorem okBlk_tepi {lo : Int} (hlo : lo ≤ 0) {sp : Int} (f : String) (z0 z1 z2 : Nat) :
    okBlk lo 16 (oR sp) ((tepi f).zip [z0, z1, z2]) = true := by
  simp [tepi, epi, Spike.Lib.LowerX64.jmpDirs, Scc.Emit.X64.i64, Scc.Emit.X64.op, Scc.Emit.X64.rel, AI.toDir, okBlk,
    classify, RegOnly, AI.ok, AI.so, AI.isTerm, soReg, regDst, SO.set, SO.get, SO.kill, lk, rm, offOk, Reg.base]
  omega

/-- The argument registers (`Scc.Emit.X64.argRegs`). -/
def argRegsT : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

theorem argRegsT_ok {ws : List RW} : ∀ p ∈ argRegsT.zip ws, p.1 ≠ .rbp ∧ p.1 ≠ .rsp := by
  intro p hp
  have := (List.of_mem_zip hp).1
  simp [argRegsT] at this
  rcases this with h | h | h | h | h | h <;> rw [h] <;> decide

theorem argRegsT_zip_nodup (ws : List RW) : ((argRegsT.zip ws).map Prod.fst).Nodup := by
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩ <;> simp [argRegsT]

/-- **A tail call's block**: the argument words `ws` into `%rdi`, `%rsi`, …,
the teardown and `jmp f`. -/
def tailBlk (ws : List RW) (f : String) : List Directive := wordDirs (argRegsT.zip ws) ++ tepi f

/-- **The tail call's block is covered** in `[lo, 16)` when every word's
cell lies in it. -/
theorem tailBlk_ok {lo : Int} (hlo : lo ≤ 0) {sp : Int} {ws : List RW} (f : String)
    (hw : ∀ w ∈ ws, w.ok lo 16 = true) {zs : List Nat} (hz : zs.length = (tailBlk ws f).length) :
    okBlk lo 16 (oR sp) ((tailBlk ws f).zip zs) = true := by
  have hl : (tailBlk ws f).length = (wordDirs (argRegsT.zip ws)).length + (tepi f).length := by simp [tailBlk]
  rw [tailBlk, zip_split _ _ _ (by omega)]
  have hd : (zs.drop (wordDirs (argRegsT.zip ws)).length).length = 3 := by
    simp [tepi, epi, Spike.Lib.LowerX64.jmpDirs] at hl ⊢; omega
  obtain ⟨z0, z1, z2, he⟩ := drop_three hd
  rw [he]
  exact okBlk_words argRegsT_ok (fun p hp => hw p.2 (List.of_mem_zip hp).2)
    (by rw [List.length_take_of_le (by omega)]; simp [wordDirs])
    (okBlk_tepi hlo f z0 z1 z2)

/-- **The tail call's block's run**, at any cell sizes: the pc `f`'s label,
`%rsp` at offset `8`, the cells and flags unchanged, `%rbp` restored, and
each argument register holding its word. -/
theorem tailBlk_run (lab : String → Int64) (pc : Int64) (sp : Int) (σ : AS) (ws : List RW) (f : String)
    {zs : List Nat} (hz : zs.length = (tailBlk ws f).length) :
    (arun lab ((tailBlk ws f).zip zs) ⟨pc, oR sp, σ⟩).pc = lab f ∧
    (arun lab ((tailBlk ws f).zip zs) ⟨pc, oR sp, σ⟩).so = ⟨8, []⟩ ∧
    (arun lab ((tailBlk ws f).zip zs) ⟨pc, oR sp, σ⟩).σ.slot = σ.slot ∧
    (arun lab ((tailBlk ws f).zip zs) ⟨pc, oR sp, σ⟩).σ.status = σ.status ∧
    (arun lab ((tailBlk ws f).zip zs) ⟨pc, oR sp, σ⟩).σ.regs.get64 .rbp = σ.slot 0 ∧
    (arun lab ((tailBlk ws f).zip zs) ⟨pc, oR sp, σ⟩).σ.regs.get64 .rsp = σ.regs.get64 .rbp + 8#64 ∧
    ∀ r w, (r, w) ∈ argRegsT.zip ws →
      (arun lab ((tailBlk ws f).zip zs) ⟨pc, oR sp, σ⟩).σ.regs.get64 r = w.val σ.slot := by
  have hl : (tailBlk ws f).length = (wordDirs (argRegsT.zip ws)).length + (tepi f).length := by simp [tailBlk]
  rw [tailBlk, zip_split _ _ _ (by omega)]
  have hd : (zs.drop (wordDirs (argRegsT.zip ws)).length).length = 3 := by
    simp [tepi, epi, Spike.Lib.LowerX64.jmpDirs] at hl ⊢; omega
  obtain ⟨z0, z1, z2, he⟩ := drop_three hd
  rw [he]
  simp only [arun, List.foldl_append]
  have hw := arun_words lab sp (argRegsT.zip ws) argRegsT_ok pc σ
    (zs := zs.take (wordDirs (argRegsT.zip ws)).length) (by rw [List.length_take_of_le (by omega)]; simp [wordDirs])
  simp only [arun] at hw
  rw [hw]
  obtain ⟨hpc, hso, hsl, hst, hbp, hsp, hr⟩ := arun_tepi lab _ sp
    { σ with regs := setWords σ.slot (argRegsT.zip ws) σ.regs } f z0 z1 z2
  simp only [arun] at hpc hso hsl hst hbp hsp hr
  refine ⟨hpc, hso, hsl, hst, hbp, ?_, fun r w hm => ?_⟩
  · rw [hsp, setWords_get_of_not_mem]
    simp only [List.mem_map, not_exists, not_and]
    intro p hp he
    exact (argRegsT_ok p hp).1 he
  · have hrr := argRegsT_ok (r, w) hm
    rw [hr r hrr.1 hrr.2, setWords_get _ _ _ (argRegsT_zip_nodup ws) hm]

end Spike.Lib.X64
