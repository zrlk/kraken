/-
**Each compiled block's code facts from the placement check, at a family**
(AArch64): `CodeR3 h`, the conclusion of `fnCode3_ofAccepted3a` (the code
facts `FnCode3` at the compiler's immediates of each compiled block, with
their lowering data, frame, prologue phase and entry). It holds for every
`Accepted2` program (`codeR3_ofAcc2`, `fnCode2_ofPlaceOKR`'s facts as
`FnCode3`) and every `Accepted3a` program (`codeR3_ofAcc3a`).

- `CodeR3`, `codeR3_ofAcc2`, `codeR3_ofAcc3a`.
-/
import Spike.Lib.LowerA64.FnCode2Build
import Spike.Lib.LowerA64.FnCode3Of

namespace Spike.Lib.LowerA64

set_option autoImplicit false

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

/-- **Each compiled block's code facts from the placement check** (the
conclusion of `fnCode3_ofAccepted3a`). -/
def CodeR3 {cfg : Scc.Config} {p : Prog} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true) : Prop :=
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
          Scc.Cert.Rt.A64.InRun o.prog c.entry 0 ∧ c.entry ∉ Spike.Lib.A64.AllocG.abLabs

/-- **`CodeR3` of an `Accepted2` program** (`fnCode2_ofPlaceOKR`, each
`FnCode2` as `FnCode3`). -/
theorem codeR3_ofAcc2 {cfg : Scc.Config} {p : Prog} (hp : Scc.Lower.Accepted2 p = true)
    {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true) : CodeR3 h := by
  obtain ⟨ws, rt, hws, hir, hrt, H⟩ := fnCode2_ofPlaceOKR hp h
  refine ⟨ws, rt, hws, hir, hrt, fun j d w hd hw => ?_⟩
  obtain ⟨c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H j d w hd hw
  exact ⟨FnCode3.ofC2 c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **`CodeR3` of an `Accepted3a` program** (`fnCode3_ofAccepted3a`). -/
theorem codeR3_ofAcc3a {cfg : Scc.Config} {p : Prog} (hp : Scc.Lower.Accepted3a p = true)
    {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true) : CodeR3 h :=
  fnCode3_ofAccepted3a hp h

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.codeR3_ofAcc2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.codeR3_ofAcc2

/-- info: 'Spike.Lib.LowerA64.codeR3_ofAcc3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.codeR3_ofAcc3a
