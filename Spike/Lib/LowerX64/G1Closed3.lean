/-
**`In2XW` for every `Accepted3a` program** (x86-64; the `Accepted3a` twin
of `closed2InW_at`, `Spike/Lib/LowerX64/G1Closed2.lean`): at the code facts
family `fnCode3OfPMe`, every producer premise discharged by its family form
(`roomOwnF`, `roomCalleeF`, `limCalleeF`, `proCallLF`, `wCallLF`,
`laneBufLF`, `printLF`, `printHLF`, `callC2_ofFW`), the blocks' segments by
`fnSpecC3AtLF_of`, `main`'s by `mainSeg3LF_of`; with a setup block
`in2XW3_of_setup`, without one `in2XW3_noSetup`. The branch-target check
`tgOkB` on the output stays a premise (`TgOkB3Stmt`).

- `in2XW3_of`: `In2XW` at one instance;
- `TgOkB3Stmt`: the branch-target check on every `Accepted3a` output;
- `closed3InW_at`: `In2XW` at every `Accepted3a` instance from `TgOkB3Stmt`.
-/
import Spike.Lib.LowerX64.G1Setup3
import Spike.Lib.LowerX64.G1NoSetup3
import Spike.Lib.LowerX64.G1Room2
import Spike.Lib.LowerX64.G1LaneBufL
import Spike.Lib.LowerX64.G1PrintL
import Spike.Lib.LowerX64.G1PrintHL
import Spike.Lib.LowerX64.G1ProCallG2L
import Spike.Lib.LowerX64.G1WCallG2L
import Spike.Lib.LowerX64.G1CallW
import Spike.Lib.LowerX64.FnCode3Me

namespace Spike.Lib.LowerX64

set_option autoImplicit false

open CoreLang CoreTerm
open Kraken.Promising Kraken.Promising.X64
open Scc.Sem Scc.Sem.X64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64

section Inst

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  {sizes : List Nat} {labelOffs : List (String × Nat)}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)

/-- **`In2XW` for an `Accepted3a` program at one instance** (see the module
docstring). -/
theorem in2XW3_of (hp : Scc.Lower.Accepted3a p = true) (hm : Scc.Lower.mainRetOk p = true)
    (hcfg : CfgNeedOk pcfg = true) (hobj : Scc.Obj.nShift cfg.layout.obj < 22)
    (htg : tgOkB (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)) = true)
    {E : Entry} (hE : E.Ok (lay2 Λ p)) : In2XW h E := by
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
  have hpr := printLF h (fnCode3OfPMe hp h Λ) hown hBl hlcx hzb
    (fun _ _ hd _ _ _ _ _ _ ht _ hx => Spike.Lib.LowerNode.extern_call_print3 hp hd ht hx)
    (fun hd _ hx => Spike.Lib.LowerNode.hasPrint_of_externOf3 hp hd hx)
    (fun _ _ hd _ _ _ ht => Spike.Lib.LowerNode.noS_cont3 hp hd ht)
    (Spike.Lib.LowerNode.printDecl_of_accepted3a hp) (Spike.Lib.LowerNode.printL_of_accepted3a hp)
  have hph := printHLF h (fnCode3OfPMe hp h Λ) hown hBl hlcx hzb
    (fun _ _ hd _ _ _ _ _ _ ht _ hx => Spike.Lib.LowerNode.extern_call_print3 hp hd ht hx)
    (fun hd _ hx => Spike.Lib.LowerNode.hasPrint_of_externOf3 hp hd hx)
    (fun _ _ hd _ _ _ ht => Spike.Lib.LowerNode.noS_cont3 hp hd ht)
    (Spike.Lib.LowerNode.printDecl_of_accepted3a hp) (Spike.Lib.LowerNode.printL_of_accepted3a hp)
  have HF := fun (J : Spike.Lib.X64ConsumerS.InvS) =>
    fnSpecC3AtLF_of h hp callC2_ofFW (fnCode3OfPMe hp h Λ) hpf hlcx hBl hpro hs2 hown hrc hlc htg
      hpc hwc hlb hpr (Dt := fun _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial) J (fun _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  have HM := fun (J : Spike.Lib.X64ConsumerS.InvS) =>
    mainSeg3LF_of h hp callC2_ofFW (fnCode3OfPMe hp h Λ) hpf hlcx hBl hs2 hown hrc hlc htg hpc hwc hlb hpr hph (Dt := fun _ => True)
      (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) (HF J)
  cases hs : Scc.Lower.setupOf p with
  | none => exact in2XW3_noSetup h hp (fnCode3OfPMe hp h Λ) hpro hlcx hs2 hs hm hcfg hE HM
  | some ty =>
    exact in2XW3_of_setup h hp callC2_ofFW (fnCode3OfPMe hp h Λ) hlcx hBl hs2 hpro hown hrc hlc hpc hwc hlb hpr
      hs hcfg hobj htg hE (mainLU3_ofMainSeg3LF h hp (fnCode3OfPMe hp h Λ) hpro hlcx hs2 hs hm hcfg HM)

end Inst

/-- **The branch-target check on every `Accepted3a` program's output**
(`TgOkBStmt`'s `Accepted3a` twin). -/
def TgOkB3Stmt : Prop :=
  ∀ (cfg : Scc.Config) (p : CoreTerm.Prog) (sizes : List Nat) (labelOffs : List (String × Nat)),
    Scc.Lower.Accepted3a p = true →
    tgOkB (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)) = true

/-- **`In2XW` at every `Accepted3a` instance** (`closed2InW_at`'s twin, at
a configuration with the header bound `hobj`), from the branch-target
check `TgOkB3Stmt`. -/
theorem closed3InW_at (HTg : TgOkB3Stmt) (cfg : Scc.Config) (hobj : Scc.Obj.nShift cfg.layout.obj < 22) :
    ∀ (pcfg : Scc.Cert.PlaceOK.Config) (p : Prog) (sizes : List Nat) (labelOffs : List (String × Nat))
    (Λ : Scc.Sem.Layout), Scc.Lower.Accepted3a p = true →
    Scc.Lower.mainRetOk p = true →
    CfgNeedOk pcfg = true → ∀ (E : Entry), E.Ok (lay2 Λ p) →
    ∀ h' : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true,
    In2XW h' E :=
  fun _ p sizes labelOffs _ hp hm hcfg _ hE h' =>
    in2XW3_of h' hp hm hcfg hobj (HTg cfg p sizes labelOffs hp) hE

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.in2XW3_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.in2XW3_of

/-- info: 'Spike.Lib.LowerX64.closed3InW_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.closed3InW_at
