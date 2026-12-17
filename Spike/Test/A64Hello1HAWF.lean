/-
**`H1OpenA.hAW` at the setup frame's landing contexts at a chooser**
(AArch64): `Spike/Test/A64Hello1HAW.lean`'s `hAW_CxOkH` at a chooser `FCr`
of the setup block's `FnCode2` (`CxOkHF`), the facts `H : SFacts` in place
of `Accepted2`, the chooser's frames at the frame row `hfr`.

- `hAW_CxOkHF`: `hAW_CxOkH` at `FCr`.
-/
import Spike.Test.A64Hello1HAW
import Spike.Test.A64Hello1CxOkH
import Spike.Lib.LowerA64.FramesPlacedSetup
import Spike.Lib.LowerA64.SetupTailOfA

namespace Spike.Lib.LowerA64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64 Scc.Cert.WideA64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib (Region)
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow
open Spike.Lib.A64.Flow.Ret0
open Spike.Lib.LowerNode (FrOk2 compiled2 TailAt2 imms2Me)
open Spike.Lib.AllocReach (Reach IN)

section AssembledF

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The allocator's arena of the output. -/
local notation "Ar" => Spike.Lib.A64.Rt.arOf (lay2 Λ p)

set_option hygiene false in
/-- The record's marks. -/
local notation "Mk" => Spike.Lib.A64.PhRec.μ (Ly)

set_option hygiene false in
/-- **`W2` at the record** at a placement `L`, `ls`, over `IN … J` (as in `H1InLandA`). -/
local notation "W2R" J:max Dt:max L:max ls:max =>
  fun s c fs => W2 (lay2 Λ p) (Mk) p Spike.Lib.LowerNode.IsNum (G2 h p) (Spike.Lib.A64.PhRec.own (Ly))
    (Spike.Lib.A64.Rt.rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly)) (Ar) (IN (Ar) (fun _ => none) (fun _ => 0) J) Dt
    (Spike.Lib.A64.WriteAb.Ab (Ly).lab) L ls s c fs

set_option hygiene false in
/-- **The rows' memory side at the record** at the nodes' abort `ab2` (as in `H1InLandA`). -/
local notation "MSR" J:max L:max ls:max =>
  msOfAX (lay2 Λ p) (Mk) p Spike.Lib.LowerNode.IsNum (G2 h p) (fun s _ => Spike.Lib.A64.PhRec.own (Ly) s) (Ar)
    (IN (Ar) (fun _ => none) (fun _ => 0) J) (ab2 p (Ly).lab) L ls

set_option hygiene false in
/-- The take's step relation at the record. -/
local notation "KT" => TakeK ((Ly).lab Spike.Lib.A64.Flow.Ret0.StackTake.siteL) (Spike.Lib.A64.Rt.rS0 (Ly))

/-- **`hAW_CxOkH` at a chooser `FCr`** (`CxOkHF`; the facts `H : SFacts` in
place of `Accepted2`, the chooser's frames at the frame row `hfr`). -/
theorem hAW_CxOkHF (H : Spike.Lib.LowerNode.SFacts p) {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (FCr : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d → d.name = "rodata" →
      FnCode2 (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)).exe
        (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)).prog
        (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p))
            (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p))
            (Int64.ofBitVec ((Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)).lab
              Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)))
          (Spike.Lib.A64.PhRec.okPc (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)))
          (Spike.Lib.A64.PhRec.ph (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)))
          (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)).lab (Int64.ofBitVec ra))
        (imms2Me Λ p) (TailAt2 p j) d)
    (hfr : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hn : d.name = "rodata") (fS : Nat),
      (∀ f fi, (f, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx → f.checkStack = true →
        f.name = Scc.Lower.Names.user "rodata" →
          (Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi f).frame = fS) →
      (FCr j d hd hn).cx.frame = fS)
    (hTn : ∀ j d, (compiled2 p)[j]? = some d →
      ∀ x cn τ e, TailAt2 p j (.let_ x (.newBuf cn τ) e) → Scc.Lower.elem2 τ = true)
    {Dt : State → Prop} (J : InvS) :
    ∀ L ls, Reach (Ar) (fun _ => none) (fun _ => 0) L ls →
    ∀ j d (hd : (compiled2 p)[j]? = some d) (hn : d.name = "rodata") R F fs fp ra tp G0 Ab,
      CxOkHF h FCr j R F fs fp ra tp G0 Ab →
      R.lo ≤ -Spike.Lib.A64.Flow.NewBuf.allocAbortDepth ((FCr j d hd hn).cx.frame : Int) ∧
      AllocStoreAt p L ls (FCr j d hd hn).lcx (FCr j d hd hn).cx
        (CdCLE (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).prog
          (Spike.Lib.A64.PhRec.okPc (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)))
          (Spike.Lib.A64.PhRec.ph (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)))
          (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)).lab (Int64.ofBitVec ra))
        ((FCr j d hd hn).Bl ra)
        (fun L ls s c => (W2R J Dt L ls) s c fs) KT (Ly).exe (Ly).endPc R F ((MSR J L ls) fs) fp ra tp G0
        (imms2Me Λ p) (TailAt2 p j) (RetLk d.retTy) := by
  intro L ls _ j d hd hn R F fs fp ra tp G0 Ab hc
  obtain ⟨d', hd', L', D1, fS, nS, v, g, fr, J', -, hfS, hnS, hL0, hLm, hL8, hD18, hL1, hrow,
    ⟨hR0, hal, hF', hFF, -, -, hct, -⟩, -, -, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hc
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
  have hframe : (FCr j d hd hn).cx.frame = fS := hfr j d hd hn fS hrow
  have hpN := H.zb
  have hlo : -D1 ≤ -Spike.Lib.A64.Flow.NewBuf.allocAbortDepth ((FCr j d hd hn).cx.frame : Int) := by
    simp only [Spike.Lib.A64.Flow.NewBuf.allocAbortDepth, Spike.Lib.A64.Flow.NewBuf.allocFrame]
    rw [hframe]; omega
  have hlo0 : -D1 ≤ -((FCr j d hd hn).cx.frame : Int) := by rw [hframe]; omega
  have hhi : (0 : Int) ≤ 0 := Int.le_refl _
  have hs' : (Scc.Lower.setupOf p).isSome = true := by rw [hty]; rfl
  have hsw := (setupIn_sw_eq h (tail_setup_of_accepted2AF h H hs') (rtCodeOkS_setupWords2AF h H hs')).1
  have hZ := setupMC_Z _ hsw
  refine ⟨hlo, ?_⟩
  intro c0 pc kk x cn τ e env n lits cs bufs tk kv en em hh hc0 hT hfr _ _ _ hpt
  obtain ⟨-, -, -, -, -, hIt, hIc, hlbe⟩ := PtC2.newBufW hpt
  intro la ls' k _ hls _ _ _ _ _ _ hCd' lbl' lsize' hl' _
  have hI := Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (Scc.Lower.imms2Of p) (rS := Spike.Lib.A64.Rt.rS0 (Ly))
  exact allocStore_w2 hI (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h) (FCr j d hd hn).hf
    (FCr j d hd hn).h1 (FCr j d hd hn).h16 hR0 hal hlo hhi
    (by show (-D1) % 8 = 0; omega) (by show (0 : Int) % 8 = 0; rfl)
    (Spike.Lib.A64.Rt.rS0_sub _) (Spike.Lib.A64.Rt.fitS_of_sub _ (Spike.Lib.A64.Rt.rS0_sub _))
    (by
      intro m hm
      obtain ⟨⟨⟨hv, -⟩, hoff⟩, hcc⟩ := hFF m hm
      subst hv
      have hok : (swR (stacksA (Ly).lab + 0#64 + 16384#64) (-L') 0).OK := by
        rw [Spike.Lib.A64.Rt.stacksA_lab0]; exact Spike.Lib.A64.Rt.rt_hokD _ hL0 hLm
      have h8 : (swR (stacksA (Ly).lab + 0#64 + 16384#64) (-L') 0).base.toNat % 8 = 0 := by
        show (stacksA (Ly).lab + 0#64 + 16384#64).toNat % 8 = 0
        rw [Spike.Lib.A64.Rt.stacksA_lab0]; have := Spike.Lib.A64.Rt.rt_h16 (Ly); omega
      exact Spike.Lib.A64.Flow.Ret0.Inst.stackOff_callee hok h8 (by show (-L') % 8 = 0; omega)
        (by show (0 : Int) % 8 = 0; rfl)
        (by show -L' ≤ _; omega) (by omega) (by show _ < (0 : Int); omega) (by omega) hoff hcc)
    hF' hpN (fun _ _ hr => regionOff_of_rsOf (FCr j d hd hn).hf hlo0 hhi hr)
    (fun s _ => (framesPlaced_setupF h H hty hct s).imp fun _ hB =>
      framesPlacedInI_mono_lbl (fun _ _ hl => by cases hl) hB)
    (hTn j d hd x cn τ e hT) hfr hl' (fun h => nomatch h)
    (FrOk2.runM hpN hc0 (FrOk2.step hpN (hct.step []) (hf0_start2A hty _))) hls hCd' hIt hIc hlbe

end AssembledF

end Spike.Lib.LowerA64

/-- info: 'Spike.Lib.LowerA64.hAW_CxOkHF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.hAW_CxOkHF
