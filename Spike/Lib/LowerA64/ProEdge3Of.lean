/-
**The prologue's edge into a tail block's body** (AArch64; the twin of
`Spike/Lib/LowerX64/ProEdge3Of.lean`): `ProEdge3`
(`Spike/Lib/LowerA64/ProgC3.lean`) from the entry's facts, as `ProEdge2`'s
(`Spike/Lib/LowerA64/ProEdge2Of.lean`), and at a tail call's entry into a
block with an `Int` parameter.

- `proEdge3_of`, `proEdge3_ofSpills`: `proEdge2_of`, `proEdge2_ofSpills`
  for `FnCode3`;
- `proEdge3_ofTailInt`: `ProEdge3` at a tail callee's entry (the ghost the
  entry control, one number argument in `x0`), from the stack limit's
  facts (`LimOk`), as `proEdge2_ofCallee`.
-/
import Spike.Lib.LowerA64.ProgC3
import Spike.Lib.LowerA64.ProEdge2Callee

namespace Spike.Lib.LowerA64

open CoreLang CoreTerm
open Kraken Kraken.AArch64.Parser Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Spike.Lib Spike.Lib.A64.Flow
open Scc.Emit.A64 Scc.Lower.InvA64
open Spike.Lib.LowerNode
open Spike.Lib.A64.Flow.Ret0 (LimOk)
open Scc.Sem (ValRep)

section Edge3

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {exe : _root_.Executable} {prog : List Directive} {endPc : Int64}

/-- **The prologue's edge into a compiled block's body** (`ProEdge3`) from
the entry's facts: at every state of `J`, the stack limit's facts, the
saved pair `fp`, `ra`, the thread pointer `tp`, the ghost's local run, and
at every slot map with the parameter registers `prs` (the spill's,
`ParamSpillN`, distinct) holding the argument registers and the saved pair,
the body's entry node's source facts (`NJB` from no known values or
buffers, `SlotRepAt`). -/
theorem proEdge3_of {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List Directive → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe prog endPc RaOk Cd i T d) {prs : List Scc.IR.Reg} (hsp : ParamSpillN c.cx c.ps prs)
    (hnd : prs.Nodup) {ms0 : MemSide isaLSE2} {F : MachineData → Prop} {fp ra : BitVec 64} {tp : UInt64}
    {c0 : Ctl} {J : AS → Ctl → Prop}
    (hedge : ∀ σ c', J σ c' →
      (ms0.rt (tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit)).toNat ∧
        ms0.mp ⟨tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit), 8⟩ false ∧
        (∀ m, F m → Mem.loadInt m.dmem (tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit)) 8 = none) ∧
        (∀ v : Val, ms0.G ⟨tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit), 8⟩ v →
          (v.setWidth 64).toNat ≤ (σ.regs.SP.toBitVec - (Int64.ofInt c.cx.frame).toBitVec).toNat) ∧
        (tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit)).toNat % 8 = 0) ∧
      σ.regs.X29.toBitVec = fp ∧ σ.regs.X30.toBitVec = ra ∧ σ.regs.TPIDR_EL0 = tp ∧ LocalRun p c0 c' ∧
      ∀ sl : Int → BitVec 64,
        (∀ pr r, (pr, r) ∈ prs.zip argRegs → ∀ k, rsOf c.cx pr = some k → sl k = (σ.regs.getXReg r).toBitVec) →
        FrJ fp ra sl →
        (∃ L sm B, NJB p lbl (rsOf c.cx) c.lits [] [] L sm lsize B d.body (ofEnv2 c.env) sl c') ∧
          SlotRepAt i lbl (rsOf c.cx) sl c') :
    ProEdge3 p lbl lsize ms0 F c fp ra tp c0 J := by
  have h1 := c.h1
  have hF64 : (Int64.ofInt c.cx.frame).toInt = c.cx.frame := toInt_ofInt_small (by omega) (by omega)
  intro σ c' hJ
  obtain ⟨⟨hrt, hmp, hld, hG, hal8⟩, h29, h30, htp, hc0, hN⟩ := hedge σ c' hJ
  refine ⟨hal8, hrt, hmp, hld, fun v hv => ⟨hG v hv, fun σ' hr hsl => ?_⟩⟩
  have hfr : FrJ fp ra σ'.slot := by
    rw [hsl, hF64]
    have h16 := stSlots_off (-(c.cx.frame : Int)) σ'.regs c.ps (frSlot σ) (-16)
      fun q hq => by have := hsp.le24 q hq; omega
    have h8 := stSlots_off (-(c.cx.frame : Int)) σ'.regs c.ps (frSlot σ) (-8)
      fun q hq => by have := hsp.le24 q hq; omega
    rw [← h29, ← h30]
    exact ⟨h16.trans (frJ_frSlot σ).1, h8.trans (frJ_frSlot σ).2⟩
  have hpar : ∀ pr r, (pr, r) ∈ prs.zip argRegs → ∀ k, rsOf c.cx pr = some k →
      σ'.slot k = (σ.regs.getXReg r).toBitVec := by
    intro pr r hm k hk
    rw [hsl, hF64, stSlots_paramN σ'.regs hsp.2 (by rw [List.map_fst_zip hsp.1]; exact hnd) _ (pr, r) hm k hk, hr,
      frRegs_arg _ _ _ r (List.of_mem_zip hm).2]
  obtain ⟨hNJ, hrep⟩ := hN σ'.slot hpar hfr
  refine ⟨⟨hNJ, hfr, hc0, hrep⟩, ?_⟩
  rw [hr, tp_frRegs]; exact htp

/-- **`proEdge3_of` at a compiled block's spill** (`spills` at its
parameter registers `paramsR d na`, `paramSpillN_of_spills`,
`paramsR_nodup`). -/
theorem proEdge3_ofSpills {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List Directive → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe prog endPc RaOk Cd i T d) {na : Nat}
    (hs : Scc.Cert.Code1A64.spills c.cx (Spike.Lib.LowerShape.paramsR d na) = some c.ps)
    {ms0 : MemSide isaLSE2} {F : MachineData → Prop} {fp ra : BitVec 64} {tp : UInt64}
    {c0 : Ctl} {J : AS → Ctl → Prop}
    (hedge : ∀ σ c', J σ c' →
      (ms0.rt (tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit)).toNat ∧
        ms0.mp ⟨tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit), 8⟩ false ∧
        (∀ m, F m → Mem.loadInt m.dmem (tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit)) 8 = none) ∧
        (∀ v : Val, ms0.G ⟨tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit), 8⟩ v →
          (v.setWidth 64).toNat ≤ (σ.regs.SP.toBitVec - (Int64.ofInt c.cx.frame).toBitVec).toNat) ∧
        (tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit)).toNat % 8 = 0) ∧
      σ.regs.X29.toBitVec = fp ∧ σ.regs.X30.toBitVec = ra ∧ σ.regs.TPIDR_EL0 = tp ∧ LocalRun p c0 c' ∧
      ∀ sl : Int → BitVec 64,
        (∀ pr r, (pr, r) ∈ (Spike.Lib.LowerShape.paramsR d na).zip argRegs → ∀ k, rsOf c.cx pr = some k →
          sl k = (σ.regs.getXReg r).toBitVec) →
        FrJ fp ra sl →
        (∃ L sm B, NJB p lbl (rsOf c.cx) c.lits [] [] L sm lsize B d.body (ofEnv2 c.env) sl c') ∧
          SlotRepAt i lbl (rsOf c.cx) sl c') :
    ProEdge3 p lbl lsize ms0 F c fp ra tp c0 J :=
  proEdge3_of c (paramSpillN_of_spills c.hf c.h1 c.h16 hs) (Spike.Lib.LowerShape.paramsR_nodup d na) hedge

/-- **The prologue's edge into a tail callee's body** (`ProEdge3`, any
`J` whose states are the callee's entry: the ghost the entry control `cE`,
the saved pair `fp`, `ra` in `x29`/`x30`, the thread pointer `tp`, `x0`
representing the argument word `w`): for a code block `d` with an `Int`
parameter (`hint`), its body lowered at `env2 d 1` (`henv`) and the
entry's layouts (`hlits`), its spill `spills` at `paramsR d 1` (`hs`), the
entry binding the parameter to one number `w` (`hcE`, `hn`), from the
stack limit's facts at each state of `J` (`hlim`). -/
theorem proEdge3_ofTailInt {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List Directive → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe prog endPc RaOk Cd i T d) (hint : d.argTy = .int)
    (henv : c.env = Spike.Lib.LowerShape.env2 d 1)
    (hlits : c.lits = (Scc.Lower.params2 d).map (·, Scc.Lower.shapeOf d.argTy))
    (hs : Scc.Cert.Code1A64.spills c.cx (Spike.Lib.LowerShape.paramsR d 1) = some c.ps)
    {fp ra : BitVec 64} {tp : UInt64} {w : TermRun.Word} {cE : Ctl}
    (hcE : cE = ⟨d.body, [(d.arg, d.argTy, [w])], none⟩) (hn : IsNum w)
    {ms0 : MemSide isaLSE2} {F : MachineData → Prop} {J : AS → Ctl → Prop}
    (hJ : ∀ σ c', J σ c' → c' = cE ∧ σ.regs.X29.toBitVec = fp ∧ σ.regs.X30.toBitVec = ra ∧
      σ.regs.TPIDR_EL0 = tp ∧ ValRep lbl w.val (σ.regs.getXReg .X0).toBitVec.toNat)
    (hlim : ∀ σ c', J σ c' → LimOk ms0 F exe endPc (tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit))
      (σ.regs.SP.toBitVec - (Int64.ofInt c.cx.frame).toBitVec)) :
    ProEdge3 p lbl lsize ms0 F c fp ra tp cE J := by
  obtain ⟨k, hk⟩ := spillAt_param c.hf c.h1 c.h16 hs
  have henvE : cE.env = [(d.arg, d.argTy, [w])] := by rw [hcE]
  have hterm : cE.term = d.body := by rw [hcE]
  have hhold : cE.hold = none := by rw [hcE]
  have hW := c.hWk _ (mem_lowerEnvs2_head c.lcx c.env 0 d.body)
  have htot : ∀ y ∈ Scc.Sem.exprFv d.body, (Spike.Lib.Form.lookupS (ofEnv2 c.env) y).isSome :=
    fun y hy => isSome_lookupS_ofEnv2 (Spike.Lib.LowerShape.lowerC2_fv c.lcx d.body c.env 0 _ _ c.r c.hr y hy)
  refine proEdge3_ofSpills (na := 1) c hs fun σ c' hJσ => ?_
  obtain ⟨rfl, hfp, hra, htp, hv⟩ := hJ σ c' hJσ
  have hl := hlim σ _ hJσ
  refine ⟨⟨hl.rt, hl.mp, hl.unmapped, hl.room, hl.al⟩, hfp, hra, htp, .refl _, fun sl hsl _ => ?_⟩
  have hslk : sl k = (σ.regs.getXReg .X0).toBitVec :=
    hsl _ .X0 (by simp [Spike.Lib.LowerShape.paramsR, argRegs, xregs]) k hk
  rw [henv] at htot hW ⊢
  rw [hlits]
  exact ⟨⟨fun _ => False, #[], 0, entry2_njB (B := 0) hint hterm hhold henvE hv hn hk hslk⟩,
    entry2_slotRep hint hterm hhold henvE hv hk hslk htot hW.2.2.2.2 hW.1⟩

end Edge3

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.proEdge3_ofTailInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.proEdge3_ofTailInt
