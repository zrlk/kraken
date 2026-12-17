/-
**Each compiled block's code facts from the placement check, at a family**
(x86-64): `CodeR3 h`, the conclusion of `fnCode3_ofAccepted3a` (the code
facts `FnCode3` at the compiler's immediates of each compiled block, with
their lowering data, frame, prologue phase and entry). It holds for every
`Accepted2` program (`codeR3_ofAcc2`, `fnCode2_ofPlaceOKR`'s facts as
`FnCode3`) and every `Accepted3a` program (`codeR3_ofAcc3a`).

- `CodeR3`, `codeR3_ofAcc2`, `codeR3_ofAcc3a`.
-/
import Spike.Lib.LowerX64.FnCode2Build
import Spike.Lib.LowerX64.FnCode3Of

namespace Spike.Lib.LowerX64

set_option autoImplicit false

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64
open Scc.Lower.InvX64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Scc.Emit.X64 (Frame labelOf)
open Scc.Cert.Code1X64 (blocksOk spills hasAddChk chkL starts fnOk1_of_fnCode1Ok fnOk1_facts)
open Scc.Cert.Ph1X64 (blocksPh blocksPh_ra fnPh1Ok_parts fnPhF_of_fnPhAll1 fnPhF_facts)
open Spike.Lib.X64.Flow (prologueIn)
open Spike.Lib.X64.Rt (RuntimeLayout)
open Spike.Lib.X64Consumer (blkPh)
open Scc.Sem.X64 (codeLabel)
open Spike.Lib.LowerShape (func2 paramsR BlockC2)
open Scc.Cert.Rt.X64 (labelGap)
open Scc.Cert.Ph1X64 (blocksPh_blockPh)
open Scc.Cert.Code1X64 (blocksOk_block)
open Spike.Lib.LowerNode (Pairwise2 Low2 LowC2 compiled2 funcs2 lowerAll_accepted2_x64 mem_progOf_funcs2)
open Scc.Emit.X64 (labelOf)
open Scc.Cert.Code1X64 (hasAddChk)
open Spike.Lib.LowerShape (func2 paramsR env2)
open Spike.Lib.LowerNode (Pairwise2 Low2 LowC2 compiled2 funcs2 TailAt2 tailAt2_of
  lcx2 lits2 walk2_srcA walk2Facts_ofAccepted2 fresh_env2)
open Spike.Lib.LowerNode (Walk2Facts lowerEnvs2 ImmIn TailOf EnvTy2 GrpL LocBaseRegAt xchgsB CallLk ofEnv2)

/-- **Each compiled block's code facts from the placement check** (the
conclusion of `fnCode3_ofAccepted3a`). -/
def CodeR3 {cfg : Scc.Config} {p : Prog}
    {sizes : List Nat} {labelOffs : List (String × Nat)} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true) : Prop :=
    let o := Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs
    let Ly := RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)
    let ir := (Scc.Lower.X64.lowerAll cfg p).low.ir
    ∃ (ws : List Low2) (rt : List Scc.IR.Func),
      Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws) ∧
      ∀ (j : Nat) (d : Decl) (w : Low2), (compiled2 p)[j]? = some d → ws[j]? = some w →
        ∃ c : FnCode3 Ly.exe Ly.prog Ly.endPc
          (fun ra => Spike.Lib.X64.PhRec.ph Ly (Int64.ofBitVec ra).toBitVec.toNat =
            Spike.Lib.X64.PhRec.ph Ly (Ly.lab raL).toBitVec.toNat)
          (fun ra => CdCLE o.prog (Spike.Lib.X64.PhRec.okPc Ly) (Spike.Lib.X64.PhRec.ph Ly) Ly.lab
            (Int64.ofBitVec ra))
          (Scc.Lower.imms2Of p) (TailAt2 p j) d,
          c.lcx = lcx2 p cfg.layout.obj d ∧ c.na = w.na ∧ c.r = w.r ∧
          c.fr = frOf ir (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r) ∧
          c.Bl = (fun ra => BlC2L o.prog (Spike.Lib.X64.PhRec.okPc Ly) (Spike.Lib.X64.PhRec.ph Ly) Ly.lab c.fr
            (Int64.ofBitVec ra)) ∧
          (hasAddChk (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r) = true →
            Scc.Cert.Rt.X64.blockAtB o.prog (ovfL c.fr) 0 ovfBlk = true ∧
            Spike.Lib.X64Consumer.blkPh (Spike.Lib.X64.PhRec.okPc Ly) (Spike.Lib.X64.PhRec.ph Ly) (fun _ => false)
              Ly.lab (Ly.lab (ovfL c.fr) + Int64.ofNat 0) 0 Spike.Lib.X64.Abort.Local.lb = true) ∧
          ProPh (Spike.Lib.X64.PhRec.okPc Ly) (Spike.Lib.X64.PhRec.ph Ly) Ly.lab c.fn
            (labelOf c.fr.fn "chk") (Int64.ofInt c.fr.size) (proL c.fr) c.zl c.zf c.z1 c.z2 c.zs c.ps ∧
          c.entry = labelOf (Scc.Lower.Names.user d.name) "entry" ∧
          Scc.Cert.Rt.X64.InRunB o.prog c.entry 0

/-- **`CodeR3` of an `Accepted2` program** (`fnCode2_ofPlaceOKR`, each
`FnCode2` as `FnCode3`). -/
theorem codeR3_ofAcc2 {cfg : Scc.Config} {p : Prog} (hp : Scc.Lower.Accepted2 p = true)
    {sizes : List Nat} {labelOffs : List (String × Nat)} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true) : CodeR3 h := by
  obtain ⟨ws, rt, hws, hir, H⟩ := fnCode2_ofPlaceOKR hp h
  refine ⟨ws, rt, hws, hir, fun j d w hd hw => ?_⟩
  obtain ⟨c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H j d w hd hw
  exact ⟨FnCode3.ofC2 c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **`CodeR3` of an `Accepted3a` program** (`fnCode3_ofAccepted3a`). -/
theorem codeR3_ofAcc3a {cfg : Scc.Config} {p : Prog} (hp : Scc.Lower.Accepted3a p = true)
    {sizes : List Nat} {labelOffs : List (String × Nat)} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true) : CodeR3 h :=
  fnCode3_ofAccepted3a hp h

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.codeR3_ofAcc2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.codeR3_ofAcc2

/-- info: 'Spike.Lib.LowerX64.codeR3_ofAcc3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.codeR3_ofAcc3a
