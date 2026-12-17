/-
**A tail call's template** (x86-64): the emitter's code of `tail f ws` (at
most six words: the loads into `%rdi`, `%rsi`, …, the teardown, `jmp f`) and
its run from a slot file where the IR valuation `ι` sits at `rsOf`
(`LocOk`): it performs the IR step `tail f ws` (`Spike.Lib.IR.IRTerm`), each
argument register holding its passed value.

- `tailItems`, `emitTerm_tailN`, `emitTerm_tailN_ok`: the code;
- `tailDirs_eq`: the code's directives are `X64Tail`'s `tailBlk`;
- `tail_tmpl`: the template.
-/
import Spike.Lib.LowerX64.Node2Edges
import Spike.Lib.LowerX64.BlocksC2Seg
import Spike.Lib.X64Tail

namespace Spike.Lib.LowerX64

open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Spike.Lib Spike.Lib.X64
open Scc.Emit.X64 (S E Item emitTerm i64 xr or_ rel)
open Spike.Lib.LowerNode
open Spike.Lib.Form (opdVal)

set_option linter.unusedSimpArgs false

variable {fr : Scc.Emit.X64.Frame}

/-- The tail call's directives: the arguments' loads, the teardown, the jump. -/
def tailDirs (l : List Item) (f : String) : List Directive := dirs (l ++ tailItems f)

theorem argRegsT_eq : Spike.Lib.X64.argRegsT = Scc.Emit.X64.argRegs := rfl

/-- **The tail call's directives are the tail block** of the result words
`rws` that `getOps_rw` gives. -/
theorem tailDirs_eq {f : String} {lw : List Item} {rws : List RW}
    (hd : dirs lw = wordDirs (Scc.Emit.X64.argRegs.zip rws)) : tailDirs lw f = tailBlk rws f := by
  rw [tailDirs, dirs_append, hd, ← argRegsT_eq]; rfl

/-- **A tail call's template**: the tail block of result words valued as
the operands `vs` (`getOps_rw`), at a valuation `ι` the slots agree with,
performs `tail g vs`: the pc is `f`'s label, `%rsp` at offset `8` (the
caller's return address still pushed), the cells unchanged, `%rbp` the
saved one, and each argument register holding its passed value. -/
theorem tail_tmpl {vs : List Scc.IR.Operand} {rws : List RW}
    (hvs : ∀ j (hj : j < vs.length) (hj' : j < rws.length) sl,
      opdVal (rsOf fr) sl vs[j] = some (rws[j].val sl).toNat)
    (hlen : rws.length = vs.length)
    (lab : String → Int64) (pc : Int64) (sp : Int) (σ : AS) (f : String) (g : Scc.IR.Sym) {zs : List Nat}
    (hz : zs.length = (tailBlk rws f).length) {am : AM} (ham : arun lab ((tailBlk rws f).zip zs) ⟨pc, oR sp, σ⟩ = am)
    {ι : Scc.IR.Reg → Option Nat} {ns : List Nat} (hl : Spike.Lib.Form.LocOk (rsOf fr) ι σ.slot)
    (hs : Spike.Lib.IR.irVals ι vs = some ns) :
    Spike.Lib.IR.IRTerm (.tail g vs) ι (.tcall g ns) ∧ am.pc = lab f ∧ am.so = ⟨8, []⟩ ∧ am.σ.slot = σ.slot ∧
      am.σ.status = σ.status ∧ am.σ.regs.get64 .rbp = σ.slot 0 ∧ am.σ.regs.get64 .rsp = σ.regs.get64 .rbp + 8#64 ∧
      ∀ j (hj : j < ns.length) (hr : j < Spike.Lib.X64.argRegsT.length),
        (am.σ.regs.get64 (Spike.Lib.X64.argRegsT[j]'hr)).toNat = ns[j] := by
  subst ham
  obtain ⟨hpc, hso, hsl, hst, hbp, hsp, hreg⟩ := tailBlk_run lab pc sp σ rws f hz
  refine ⟨.tail hs, hpc, hso, hsl, hst, hbp, hsp, fun j hj hr => ?_⟩
  have hjv : j < vs.length := by rw [← Spike.Lib.IR.irVals_length hs]; exact hj
  have hjr : j < rws.length := hlen ▸ hjv
  have hm : (Spike.Lib.X64.argRegsT[j]'hr, rws[j]) ∈ Spike.Lib.X64.argRegsT.zip rws := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp⟩
  rw [hreg _ _ hm]
  have h := Spike.Lib.Form.locOk_iff.mp hl _ _ (irVals_getElem hs j hjv hj)
  rw [hvs j hjv hjr σ.slot] at h
  exact Option.some.inj h

end Spike.Lib.LowerX64
