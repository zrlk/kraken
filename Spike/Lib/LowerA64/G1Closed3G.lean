/-
**`In2AW` for every `Accepted3a` program, the branch-target check
discharged** (AArch64; the twin of `Spike/Lib/LowerX64/G1TgOk3.lean`'s
`closed3InW_atT`): `Spike/Lib/LowerA64/G1Closed3.lean`'s `in2AW3_of` at the
branch-target check with gaps `tgOkB2`, which every `Accepted3a` output
passing the placement check passes (`tgOkB2_accepted3a`).

- `in2AW3_of2`: `In2AW` at one instance, with no branch-target premise;
- `closed3InW_atT`: `In2AW` at every `Accepted3a` instance.
-/
import Spike.Lib.LowerA64.G1Closed3
import Spike.Lib.LowerA64.G1Setup3G
import Spike.Lib.LowerA64.G1MainSeg3LG
import Spike.Lib.LowerA64.G1TgUser2

namespace Spike.Lib.LowerA64

set_option autoImplicit false

open CoreLang CoreTerm
open Kraken.Promising Kraken.Promising.AArch64
open Scc.Sem Scc.Sem.A64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64

section Inst2

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

/-- **`In2AW` for an `Accepted3a` program at one instance**, the branch-target
check with gaps discharged (`tgOkB2_accepted3a`): `in2AW3_of`'s proof at
`tgOkB2` (`fnSpecC3AtLF_of2`, `mainSeg3LF_of2`, `in2AW3_of_setup2`). -/
theorem in2AW3_of2 (hp : Scc.Lower.Accepted3a p = true) (hm : Scc.Lower.mainRetOk p = true)
    (hcfg : CfgNeedOkA pcfg = true) (hobj : Scc.Obj.nShift cfg.layout.obj < 22)
    {E : Entry} (hE : E.Ok (lay2 Λ p)) : In2AW h E := by
  have htg := tgOkB2_accepted3a hp h
  have hlcx := fun j d hd => (fnCode3OfPMe_spec hp h Λ j d hd).1
  have hBl := fun j d hd => (fnCode3OfPMe_spec hp h Λ j d hd).2.1
  have hpro := fun j d hd => (fnCode3OfPMe_spec hp h Λ j d hd).2.2
  have hs2 := fun j d hd => fnCode3OfPMe_spec2 hp h Λ j d hd
  have hpf := Spike.Lib.LowerNode.PFacts.ofAcc3a hp
  have hzb := Spike.Lib.LowerNode.progNoS_zbad_of_accepted3a hp
  have hown := roomOwnF h (fnCode3OfPMe hp h Λ) hs2
  have hrc := roomCalleeF h (fnCode3OfPMe hp h Λ) hs2 hlcx
    (fun j d hd _ _ _ _ _ _ ht hx _ hf => Spike.Lib.LowerNode.callOrder3T hp hd ht hx hf)
  have hlc := limCalleeF h (fnCode3OfPMe hp h Λ) hs2 hlcx
    (fun j d hd _ _ _ _ _ _ ht hx _ hf => Spike.Lib.LowerNode.callOrder3T hp hd ht hx hf)
  have hpc := proCallLF h (fnCode3OfPMe hp h Λ) hpf hlcx hpro hs2 hown hrc
  have hwc := wCallLF h (fnCode3OfPMe hp h Λ) hpf hlcx hBl hpro hown
  have hlb := laneBufLF h (fnCode3OfPMe hp h Λ) hown hBl hzb
    (fun _ _ hd _ _ _ _ ht => Spike.Lib.LowerNode.elem2_of_tailOf3 hp hd ht)
  have hpr := printLF h (fnCode3OfPMe hp h Λ) hown hBl hlcx hpro hzb
    (fun _ _ hd _ _ _ _ _ _ ht _ hx => Spike.Lib.LowerNode.extern_call_print3 hp hd ht hx)
    (fun hd _ hx => Spike.Lib.LowerNode.hasPrint_of_externOf3 hp hd hx)
    (fun _ _ hd _ _ _ ht => Spike.Lib.LowerNode.noS_cont3 hp hd ht)
    (Spike.Lib.LowerNode.printDecl_of_accepted3a hp) (Spike.Lib.LowerNode.printL_of_accepted3a hp)
  have hph := printHLF h (fnCode3OfPMe hp h Λ) hown hBl hlcx hpro hzb
    (fun _ _ hd _ _ _ _ _ _ ht _ hx => Spike.Lib.LowerNode.extern_call_print3 hp hd ht hx)
    (fun hd _ hx => Spike.Lib.LowerNode.hasPrint_of_externOf3 hp hd hx)
    (fun _ _ hd _ _ _ ht => Spike.Lib.LowerNode.noS_cont3 hp hd ht)
    (Spike.Lib.LowerNode.printDecl_of_accepted3a hp) (Spike.Lib.LowerNode.printL_of_accepted3a hp)
  have HF := fun (J : Spike.Lib.A64ConsumerS.InvS) =>
    fnSpecC3AtLF_of2 h hp callC2_ofFW (fnCode3OfPMe hp h Λ) hpf hlcx hBl hpro hs2 hown hrc hlc htg
      hpc hwc hlb hpr (Dt := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) J (fun _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  have HM := fun (J : Spike.Lib.A64ConsumerS.InvS) =>
    mainSeg3LF_of2 h hp callC2_ofFW (fnCode3OfPMe hp h Λ) hpf hlcx hBl hpro hs2 hown hrc hlc htg hpc hwc hlb hpr hph (Dt := fun _ => True)
      (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) (HF J)
  cases hs : Scc.Lower.setupOf p with
  | none => exact in2AW3_noSetup h hp (fnCode3OfPMe hp h Λ) hpro hlcx hs2 hs hm hcfg hE HM
  | some ty =>
    exact in2AW3_of_setup2 h hp callC2_ofFW (fnCode3OfPMe hp h Λ) hlcx hBl hpro hs2 hown hrc hlc hpc hwc hlb hpr
      hs hcfg hobj htg hE (mainLU3_ofMainSeg3LF h hp (fnCode3OfPMe hp h Λ) hpro hlcx hs2 hs hm hcfg HM)

end Inst2

/-- **`In2AW` at every `Accepted3a` instance** at a configuration with the
header bound `hobj`, the branch-target check discharged (`in2AW3_of2`; the
twin of x86-64's `closed3InW_atT`). -/
theorem closed3InW_atT (cfg : Scc.Config) (hobj : Scc.Obj.nShift cfg.layout.obj < 22) :
    ∀ (pcfg : Scc.Cert.PlaceOK.Config) (p : Prog) (Λ : Scc.Sem.Layout), Scc.Lower.Accepted3a p = true →
    Scc.Lower.mainRetOk p = true →
    CfgNeedOkA pcfg = true → ∀ (E : Entry), E.Ok (lay2 Λ p) →
    ∀ h' : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true,
    In2AW h' E :=
  fun _ _ _ hp hm hcfg _ hE h' => in2AW3_of2 h' hp hm hcfg hobj hE

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.in2AW3_of2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.in2AW3_of2

/-- info: 'Spike.Lib.LowerA64.closed3InW_atT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.closed3InW_atT
