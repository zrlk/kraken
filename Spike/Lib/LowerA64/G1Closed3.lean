/-
**`In2AW` for every `Accepted3a` program** (AArch64; the `Accepted3a` twin
of `closed2InAW_at`, `Spike/Lib/LowerA64/G1Closed2.lean`): at the code facts
family `fnCode3OfPMe`, every producer premise discharged by its family form
(`roomOwnF`, `roomCalleeF`, `limCalleeF`, `proCallLF`, `wCallLF`,
`laneBufLF`, `printLF`, `printHLF`, `callC2_ofFW`), the blocks' segments by
`fnSpecC3AtLF_of`, `main`'s by `mainSeg3LF_of`; with a setup block
`in2AW3_of_setup`, without one `in2AW3_noSetup`. The branch-target check
`tgOkB` on the output stays a premise (`TgOkB3Stmt`).

- `in2AW3_of`: `In2AW` at one instance;
- `TgOkB3Stmt`: the branch-target check on every `Accepted3a` output;
- `closed3InW_at`: `In2AW` at every `Accepted3a` instance from `TgOkB3Stmt`.
-/
import Spike.Lib.LowerA64.G1Setup3
import Spike.Lib.LowerA64.G1NoSetup3
import Spike.Lib.LowerA64.G1Room2
import Spike.Lib.LowerA64.G1LaneBufL
import Spike.Lib.LowerA64.G1PrintL
import Spike.Lib.LowerA64.G1PrintHL
import Spike.Lib.LowerA64.G1ProCallG2L
import Spike.Lib.LowerA64.G1WCallG2L
import Spike.Lib.LowerA64.G1CallW
import Spike.Lib.LowerA64.G1MainSeg3L
import Spike.Lib.LowerA64.G1MainCall3L
import Spike.Lib.LowerA64.FnCode3Me

namespace Spike.Lib.LowerA64

set_option autoImplicit false

open CoreLang CoreTerm
open Kraken.Promising Kraken.Promising.AArch64
open Scc.Sem Scc.Sem.A64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64

section Inst

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

/-- **`In2AW` for an `Accepted3a` program at one instance** (see the module
docstring). -/
theorem in2AW3_of (hp : Scc.Lower.Accepted3a p = true) (hm : Scc.Lower.mainRetOk p = true)
    (hcfg : CfgNeedOkA pcfg = true) (hobj : Scc.Obj.nShift cfg.layout.obj < 22)
    (htg : tgOkB (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))) = true)
    {E : Entry} (hE : E.Ok (lay2 Λ p)) : In2AW h E := by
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
    fnSpecC3AtLF_of h hp callC2_ofFW (fnCode3OfPMe hp h Λ) hpf hlcx hBl hpro hs2 hown hrc hlc htg
      hpc hwc hlb hpr (Dt := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) J (fun _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  have HM := fun (J : Spike.Lib.A64ConsumerS.InvS) =>
    mainSeg3LF_of h hp callC2_ofFW (fnCode3OfPMe hp h Λ) hpf hlcx hBl hpro hs2 hown hrc hlc htg hpc hwc hlb hpr hph (Dt := fun _ => True)
      (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) (HF J)
  cases hs : Scc.Lower.setupOf p with
  | none => exact in2AW3_noSetup h hp (fnCode3OfPMe hp h Λ) hpro hlcx hs2 hs hm hcfg hE HM
  | some ty =>
    exact in2AW3_of_setup h hp callC2_ofFW (fnCode3OfPMe hp h Λ) hlcx hBl hpro hs2 hown hrc hlc hpc hwc hlb hpr
      hs hcfg hobj htg hE (mainLU3_ofMainSeg3LF h hp (fnCode3OfPMe hp h Λ) hpro hlcx hs2 hs hm hcfg HM)

end Inst

/-- **The branch-target check on every `Accepted3a` program's output**
(`TgOkBStmt`'s `Accepted3a` twin). -/
def TgOkB3Stmt : Prop :=
  ∀ (cfg : Scc.Config) (p : CoreTerm.Prog),
    Scc.Lower.Accepted3a p = true →
    tgOkB (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))) = true

-- SUPERSEDED: do not use `closed3InW_at`. Its premise `TgOkB3Stmt` is false for every
-- program with a tail call (a tail callee's name label is followed at once by its stack check's
-- label, so its run is empty). Use `closed3InW_atT` (`Spike/Lib/LowerA64/G1Closed3G.lean`), which
-- needs no branch-target premise (`tgOkB2_accepted3a`).
/-- **`In2AW` at every `Accepted3a` instance** (`closed2InAW_at`'s twin, at
a configuration with the header bound `hobj`), from the branch-target
check `TgOkB3Stmt`. -/
theorem closed3InW_at (HTg : TgOkB3Stmt) (cfg : Scc.Config) (hobj : Scc.Obj.nShift cfg.layout.obj < 22) :
    ∀ (pcfg : Scc.Cert.PlaceOK.Config) (p : Prog)
    (Λ : Scc.Sem.Layout), Scc.Lower.Accepted3a p = true →
    Scc.Lower.mainRetOk p = true →
    CfgNeedOkA pcfg = true → ∀ (E : Entry), E.Ok (lay2 Λ p) →
    ∀ h' : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true,
    In2AW h' E :=
  fun _ p _ hp hm hcfg _ hE h' =>
    in2AW3_of h' hp hm hcfg hobj (HTg cfg p hp) hE

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.in2AW3_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.in2AW3_of

/-- info: 'Spike.Lib.LowerA64.closed3InW_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.closed3InW_at
