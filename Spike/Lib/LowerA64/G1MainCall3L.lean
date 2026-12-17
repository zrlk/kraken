/-
**`main`'s call after the setup block for an `Accepted3a` program**
(AArch64): `MainLUStmt` from `MainSeg3LF`, `mainCallWSF_ofMainSegCL` at
`main`'s code facts `FnCode3.toC2 (Fm j d hd) _` of a code facts family `Fm`
(`main_noTail3`), the program facts `SFacts.ofAcc3a`, `codeR3_ofAcc3a` and
the output calls' indices by `heldLit_print3`.

- `mainLU3_ofMainSeg3LF`: `MainLUStmt` from `MainSeg3LF` at every invariant
  (the twin of `mainLU_ofMainSeg2L`).
-/
import Spike.Lib.LowerA64.G1MainCallL
import Spike.Lib.LowerA64.G1MainSeg3L
import Spike.Lib.LowerA64.FnCode3Me
import Spike.Lib.Src.MainPrint3

namespace Spike.Lib.LowerA64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64
open Spike.Lib Spike.Lib.A64.Flow
open Spike.Lib.LowerNode
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib.A64.Rt (RuntimeLayout)

section G1MainCall3L

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates. -/
local notation "LY0" => RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))

/-- **`MainLUStmt` from `main`'s segment at every reachable placement for an
`Accepted3a` program** (`mainCallWSF_ofMainSegCL` at `main`'s code facts
`FnCode3.toC2 (Fm j d hd) (main_noTail3 hp hd hn)`, its prologue `hpro`,
lowering context `hlcx` and lowering `hs2` as `Fm`'s, the output calls'
indices by `heldLit_print3`; the twin of `mainLU_ofMainSeg2L`). -/
theorem mainLU3_ofMainSeg3LF (hp : Scc.Lower.Accepted3a p = true)
    (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY0
            (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra))
        (imms2Me Λ p) (TailAt2 p j) d)
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 (Fm j d hd))
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = lcx2 p cfg.layout.obj d)
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty) (hm : Scc.Lower.mainRetOk p = true)
    (hcfg : CfgNeedOkA pcfg = true) (HM : ∀ J, MainSeg3LF h hp Fm (fun _ => True) J) : MainLUStmt h ty :=
  fun J _ _ hR _ _ _ _ _ _ _ _ _ hB =>
    mainCallWSF_ofMainSegCL h (SFacts.ofAcc3a hp) (codeR3_ofAcc3a hp h)
      (fun j d hd hn => FnCode3.toC2 (Fm j d hd) (main_noTail3 hp hd hn))
      (fun j d hd _ => hpro j d hd) (fun j d hd _ => hlcx j d hd) (fun j d hd _ => hs2 j d hd)
      (fun _ _ hd hn _ _ _ _ _ ht hx => heldLit_print3 hp hd hn ht hx) hty hm hcfg hB J (HM J) hR _

end G1MainCall3L

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.mainLU3_ofMainSeg3LF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.mainLU3_ofMainSeg3LF
