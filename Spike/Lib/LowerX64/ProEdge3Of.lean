/-
**The prologue's edge into a tail block's body** (x86-64): `ProEdge3`
(`Spike/Lib/LowerX64/ProgC3.lean`) from the entry's facts, as `ProEdge2`'s
(`Spike/Lib/LowerX64/ProEdge2Of.lean`), and at a tail call's entry into a
block with an `Int` parameter.

- `proEdge3_of`, `proEdge3_ofSpills`: `proEdge2_of`, `proEdge2_ofSpills`
  for `FnCode3`;
- `proEdge3_ofTailInt`: `ProEdge3` at a tail callee's entry (the ghost the
  entry control, one number argument in `%rdi`), from the stack limit's
  facts (`LimOk`), as `proEdge2_ofCallee`.
-/
import Spike.Lib.LowerX64.ProgC3
import Spike.Lib.LowerX64.ProEdge2Callee

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Spike.Lib Spike.Lib.X64
open Spike.Lib.X64.Flow (xStSlots xS1 xFrRegs hdRegs)
open Scc.Lower.InvX64
open Scc.Emit.X64 (argRegs)
open Spike.Lib.LowerNode
open Spike.Lib.X64.Flow.Ret0 (LimOk)
open Scc.Sem (ValRep)

section Edge3

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {exe : _root_.Executable} {cells : List (Directive × Nat)} {endPc : Int64}

/-- **The prologue's edge into a compiled block's body** (`ProEdge3`) from
the entry's facts: at every state of `J`, the stack limit's facts, the
saved `%rbp` `fp` and return address `ra` (at `0`), the `%fs` base `tp`,
the ghost's local run, and at every slot map with the parameter registers
`prs` (the spill's, `ParamSpillN`, distinct) holding the argument
registers and the frame record, the body's entry node's source facts
(`NJB` from no known values or buffers, `SlotRepAt`). -/
theorem proEdge3_of {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe cells endPc RaOk Cd i T d) {prs : List Scc.IR.Reg} {zs : List Nat}
    (hsp : ParamSpillN c.fr c.ps prs zs) (hnd : prs.Nodup) {ms0 : MemSide isa} {F : MachineData → Prop}
    {fp ra : BitVec 64} {tp : UInt64} {c0 : Ctl} {J : AS → Ctl → Prop}
    (hedge : ∀ σ c', J σ c' →
      (ms0.rt (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec).toNat ∧
        ms0.mp ⟨σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec, 8⟩ false ∧
        (∀ m, F m → Mem.loadInt m.dmem (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec) 8
          = none) ∧
        (∀ v : Val, ms0.G ⟨σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec, 8⟩ v →
          (v.setWidth 64).toNat ≤ (σ.regs.rsp.toBitVec - 8#64 - (Int64.ofInt c.fr.size).toBitVec).toNat) ∧
        (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec).toNat % 8 = 0) ∧
      σ.regs.rbp.toBitVec = fp ∧ σ.slot 0 = ra ∧ σ.regs.fsBase = tp ∧ LocalRun p c0 c' ∧
      ∀ sl : Int → BitVec 64,
        (∀ pr r, (pr, r) ∈ prs.zip argRegs → ∀ k, rsOf c.fr pr = some k → sl k = σ.regs.get64 r) →
        FrJ fp ra sl →
        (∃ L sm B, NJB p lbl (rsOf c.fr) c.lits [] [] L sm lsize B d.body (ofEnv2 c.env) sl c') ∧
          SlotRepAt i lbl (rsOf c.fr) sl c') :
    ProEdge3 p lbl lsize ms0 F c fp ra tp c0 J := by
  intro σ c' hJ
  obtain ⟨⟨hrt, hmp, hld, hG, hal8⟩, hfp, hra, htp, hc0, hN⟩ := hedge σ c' hJ
  refine ⟨hal8, hrt, hmp, hld, fun v hv => ⟨hG v hv, fun σ' hr hsl => ?_⟩⟩
  have hfr : FrJ fp ra (shSl σ'.slot) := by
    have h0 := xStSlots_off σ'.regs c.ps (xS1 σ).slot (-8)
      fun q hq => by have := hsp.le8 q hq; omega
    have h8 := xStSlots_off σ'.regs c.ps (xS1 σ).slot 0
      fun q hq => by have := hsp.le8 q hq; omega
    refine ⟨?_, ?_⟩
    · show σ'.slot (-8 + 0) = fp
      rw [hsl, show (-8 + 0 : Int) = -8 from rfl, h0, ← hfp]; simp [xS1, upd_apply]
    · show σ'.slot (-8 + 8) = ra
      rw [hsl, show (-8 + 8 : Int) = 0 from rfl, h8, ← hra]; simp [xS1, upd_apply]
  have hpar : ∀ pr r, (pr, r) ∈ prs.zip argRegs → ∀ k, rsOf c.fr pr = some k →
      shSl σ'.slot k = σ.regs.get64 r := by
    intro pr r hm k hk
    obtain ⟨z, hm'⟩ := mem_zip_of_le (zs := zs) (by have := hsp.2.1; rw [List.length_zip]; omega) hm
    show σ'.slot (-8 + k) = _
    rw [hsl, xStSlots_paramN c.hf σ'.regs hsp.2.2 (by rw [hsp.map_fst]; exact hnd) _ ((pr, r), z) hm' k hk, hr,
      xFrRegs_arg _ _ _ r (List.of_mem_zip hm).2]
  obtain ⟨hNJ, hrep⟩ := hN (shSl σ'.slot) hpar hfr
  refine ⟨⟨hNJ, hfr, hc0, hrep⟩, ?_⟩
  rw [hr]; simp [xFrRegs, hdRegs, Reg64s.set64, htp]

/-- **`proEdge3_of` at a compiled block's spill** (`spills` at its
parameter registers `paramsR d na` and any cell sizes `zs`,
`paramSpillN_of_spills`, `paramsR_nodup`). -/
theorem proEdge3_ofSpills {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe cells endPc RaOk Cd i T d) {na : Nat} {zs : List Nat}
    (hs : Scc.Cert.Code1X64.spills c.fr (Spike.Lib.LowerShape.paramsR d na) zs = some c.ps)
    {ms0 : MemSide isa} {F : MachineData → Prop} {fp ra : BitVec 64} {tp : UInt64} {c0 : Ctl}
    {J : AS → Ctl → Prop}
    (hedge : ∀ σ c', J σ c' →
      (ms0.rt (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec).toNat ∧
        ms0.mp ⟨σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec, 8⟩ false ∧
        (∀ m, F m → Mem.loadInt m.dmem (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec) 8
          = none) ∧
        (∀ v : Val, ms0.G ⟨σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec, 8⟩ v →
          (v.setWidth 64).toNat ≤ (σ.regs.rsp.toBitVec - 8#64 - (Int64.ofInt c.fr.size).toBitVec).toNat) ∧
        (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec).toNat % 8 = 0) ∧
      σ.regs.rbp.toBitVec = fp ∧ σ.slot 0 = ra ∧ σ.regs.fsBase = tp ∧ LocalRun p c0 c' ∧
      ∀ sl : Int → BitVec 64,
        (∀ pr r, (pr, r) ∈ (Spike.Lib.LowerShape.paramsR d na).zip argRegs → ∀ k, rsOf c.fr pr = some k →
          sl k = σ.regs.get64 r) →
        FrJ fp ra sl →
        (∃ L sm B, NJB p lbl (rsOf c.fr) c.lits [] [] L sm lsize B d.body (ofEnv2 c.env) sl c') ∧
          SlotRepAt i lbl (rsOf c.fr) sl c') :
    ProEdge3 p lbl lsize ms0 F c fp ra tp c0 J :=
  proEdge3_of c (paramSpillN_of_spills c.hf c.h1 hs) (Spike.Lib.LowerShape.paramsR_nodup d na) hedge

/-- **The prologue's edge into a tail callee's body** (`ProEdge3`, any
`J` whose states are the callee's entry: the ghost the entry control `cE`,
the saved `%rbp` `fp`, the return address `ra` at `0`, the `%fs` base `tp`,
`%rdi` representing the argument word `w`): for a code block `d` with an
`Int` parameter (`hint`), its body lowered at `env2 d 1` (`henv`) and the
entry's layouts (`hlits`), its spill `spills` at `paramsR d 1` (`hs`), the
entry binding the parameter to one number `w` (`hcE`, `hn`), from the
stack limit's facts at each state of `J` (`hlim`). -/
theorem proEdge3_ofTailInt {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe cells endPc RaOk Cd i T d) (hint : d.argTy = .int)
    (henv : c.env = Spike.Lib.LowerShape.env2 d 1)
    (hlits : c.lits = (Scc.Lower.params2 d).map (·, Scc.Lower.shapeOf d.argTy)) {zs : List Nat}
    (hs : Scc.Cert.Code1X64.spills c.fr (Spike.Lib.LowerShape.paramsR d 1) zs = some c.ps)
    {fp ra : BitVec 64} {tp : UInt64} {w : TermRun.Word} {cE : Ctl}
    (hcE : cE = ⟨d.body, [(d.arg, d.argTy, [w])], none⟩) (hn : IsNum w)
    {ms0 : MemSide isa} {F : MachineData → Prop} {J : AS → Ctl → Prop}
    (hJ : ∀ σ c', J σ c' → c' = cE ∧ σ.regs.rbp.toBitVec = fp ∧ σ.slot 0 = ra ∧ σ.regs.fsBase = tp ∧
      ValRep lbl w.val (σ.regs.get64 .rdi).toNat)
    (hlim : ∀ σ c', J σ c' →
      LimOk ms0 F (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec)
        (σ.regs.rsp.toBitVec - 8#64 - (Int64.ofInt c.fr.size).toBitVec)) :
    ProEdge3 p lbl lsize ms0 F c fp ra tp cE J := by
  obtain ⟨k, hk⟩ := spillAt_param c.hf c.h1 hs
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
  have hslk : sl k = σ.regs.get64 .rdi :=
    hsl _ .rdi (by simp [Spike.Lib.LowerShape.paramsR, argRegs]) k hk
  rw [henv] at htot hW ⊢
  rw [hlits]
  exact ⟨⟨fun _ => False, #[], 0, entry2_njB (B := 0) hint hterm hhold henvE hv hn hk hslk⟩,
    entry2_slotRep hint hterm hhold henvE hv hk hslk htot hW.2.2.2.2 hW.1⟩

end Edge3

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.proEdge3_ofTailInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.proEdge3_ofTailInt
