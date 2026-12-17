/-
**Each compiled block's code facts on an `Accepted3a` program** (AArch64;
the twin of `Spike/Lib/LowerX64/FnCode3Of.lean`): `fnCode3_ofPlaceOKR`
with `hIR` from `lowerIR_accepted3a` and `hsrc` from the walks' facts.
-/
import Spike.Lib.LowerA64.FnCode3Build
import Spike.Lib.LowerC3IR
import Spike.Lib.LowerProgC2

namespace Spike.Lib.LowerA64

open CoreLang CoreTerm
open Kraken Kraken.AArch64.Parser
open Spike.Lib Spike.Lib.A64.Flow
open Scc.Emit.A64 Scc.Lower.InvA64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Scc.Cert.Link.A64 (codeOf)
open Scc.Cert.Rt.A64 (blockAt labelGap)
open Scc.Cert.Code1A64 (blocksOk spills hasAddChk ctxOf fnOk1_of_fnCode1Ok fnOk1_facts blocksOk_block)
open Scc.Cert.Ph1A64 (blocksPh blocksPh_blockPh blocksPh_ra fnPh1Ok_parts fnPhF_of_fnPhAll1 fnPhF_facts)
open Spike.Lib.A64Consumer (blkPh)
open Spike.Lib.A64.Rt (RuntimeLayout bareMC)
open Spike.Lib.LowerShape (func2 paramsR BlockC2)
open Spike.Lib.LowerNode (Pairwise2 Low2 LowC2 compiled2 funcs2 lowerAll_accepted2_a64 mem_progOf_funcs2)
open Scc.Cert.Code1A64 (ctxOf hasAddChk)
open Scc.Cert.Rt.A64 (labelGap)
open Spike.Lib.LowerShape (func2 paramsR env2)
open Spike.Lib.LowerNode (Pairwise2 Low2 LowC2 compiled2 funcs2 lowerAll_accepted2_a64 TailAt2 tailAt2_of
  lcx2 lits2 walk2_srcA walk2Facts_ofAccepted2 compiled2_facts fresh_env2)
open Spike.Lib.LowerNode (Walk2Facts lowerEnvs2 ImmIn TailOf EnvTy2 GrpL LocBaseRegAt xchgsB CallLk ofEnv2)

theorem lowerAll_accepted3a_a64 (cfg : Scc.Config) {p : Prog} (hp : Scc.Lower.Accepted3a p = true)
    {e : Scc.Lower.A64.Emitted} (h : Scc.Lower.A64.lowerAll? cfg p = .ok e) :
    ∃ (ws : List Low2) (rt : List Scc.IR.Func), Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      Scc.Lower.Inv.rtFuncs cfg.arch cfg.layout (Spike.Lib.LowerNode.entry2 p) (Spike.Lib.LowerNode.setupWords2 p)
        (Spike.Lib.LowerNode.setupMask2 p) = .ok rt ∧
      (Scc.Lower.A64.lowerAll cfg p).low.ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws) := by
  obtain ⟨ws, rt, hws, hrt, -, hir, -⟩ :=
    Spike.Lib.LowerNode.lowerIR_accepted3a cfg hp (Scc.Lower.InvA64.lowerAll?_low_a64 h)
  refine ⟨ws, rt, hws, hrt, ?_⟩
  simp only [Scc.Lower.A64.lowerAll, h]
  exact hir

/-- **Each compiled block's code facts from the placement check on an
`Accepted3a` program** (`fnCode3_ofPlaceOKR` at `lowerIR_accepted3a` and
the walks' facts of `W3`). -/
theorem fnCode3_ofAccepted3a {cfg : Scc.Config} {p : Prog} (hp : Scc.Lower.Accepted3a p = true)
    {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true) :
    let o := Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)
    let Ly := RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)
    let ir := (Scc.Lower.A64.lowerAll cfg p).low.ir
    let raM := Int64.ofBitVec (Ly.lab bareMC.e0 + 4).toBitVec
    ∃ (ws : List Low2) (rt : List Scc.IR.Func),
      Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws) ∧ rt.length = 18 ∧
      ∀ (j : Nat) (d : Decl) (w : Low2), (compiled2 p)[j]? = some d → ws[j]? = some w →
        ∃ c : FnCode3 Ly.exe Ly.prog Ly.endPc
          (fun ra => Spike.Lib.A64.PhRec.ph Ly (Int64.ofBitVec ra).toBitVec.toNat =
            Spike.Lib.A64.PhRec.ph Ly raM.toBitVec.toNat)
          (fun ra => CdCLE o.prog (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) Ly.lab
            (Int64.ofBitVec ra))
          (Scc.Lower.imms2Of p) (TailAt2 p j) d,
          c.lcx = lcx2 p cfg.layout.obj d ∧ c.na = w.na ∧ c.r = w.r ∧
          c.cx = ctxOf ir (rt.length + j) (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r) ∧
          c.Bl = (fun ra => BlC2L o.prog (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) Ly.lab c.cx
            (Int64.ofBitVec ra)) ∧
          (hasAddChk (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r) = true →
            Scc.Cert.Rt.A64.blockAt o.prog (c.cx.local "abort_overflow") 0 ovfBlk = true ∧
            Spike.Lib.A64Consumer.blkPh (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) (fun _ => false)
              Ly.lab (Ly.lab (c.cx.local "abort_overflow") + Int64.ofNat (4 * 0)) 0 A64.Abort.Local.lb = true) ∧
          ProPh (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) Ly.lab
            (c.cx.local "stack_check") (Int64.ofInt c.cx.frame) (proL c.cx) c.ps ∧
          Scc.Cert.Rt.A64.InRun o.prog c.entry 0 ∧ c.entry ∉ Spike.Lib.A64.AllocG.abLabs :=
  fnCode3_ofPlaceOKR (fun _ he => lowerAll_accepted3a_a64 cfg hp he)
    (fun _ hd _ hL => ⟨Spike.Lib.LowerNode.W3.walk2_srcA hp hd hL,
      Spike.Lib.LowerNode.W3.walk2Facts_ofAccepted2 hp hd hL.1, Spike.Lib.LowerNode.W3.callLk_ofAccepted2 hp hd⟩) h

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.lowerAll_accepted3a_a64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.lowerAll_accepted3a_a64

/-- info: 'Spike.Lib.LowerA64.fnCode3_ofAccepted3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.fnCode3_ofAccepted3a
