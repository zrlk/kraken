/-
**`cxBlk2_ofCxOkHAF` at the branch-target check with gaps** (AArch64): the
twin of `Spike/Test/A64Hello1ResL.lean`'s `cxBlk2_ofCxOkHAF` at `tgOkB2`
(`hTg_of_tgOkB2` at the placement check's layout).

- `cxBlk2_ofCxOkHAF2`: `cxBlk2_ofCxOkHAF` at `tgOkB2`.
-/
import Spike.Test.A64Hello1ResL
import Spike.Lib.LowerA64.UserTgt2
namespace Spike.Lib.LowerA64

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64 Scc.Cert.WideA64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib (Region)
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow
open Spike.Lib.A64.Flow.Ret0
open Spike.Lib.A64.Rt (setupMC rS0)
open Spike.Lib.LowerNode (FrOk2 setupWords2 compiled2 TailAt2 imms2Me addFreeT)

section Assembled

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates (`fnCode2OfP`'s code facts'). -/
local notation "LY0" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))

set_option hygiene false in
/-- The allocator's arena of the output. -/
local notation "Ar" => Spike.Lib.A64.Rt.arOf (lay2 Λ p)

set_option hygiene false in
/-- The first stack's top. -/
local notation "TOP" => stacksA (Ly).lab + 0#64 + 16384#64

set_option hygiene false in
/-- **`W2` at the record** at a placement `L`, `ls`, over `IN … J` (`A64Hello1BotRes`'s). -/
local notation "W2R" J:max Dt:max L:max ls:max =>
  fun s c fs => W2 (lay2 Λ p) (Spike.Lib.A64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum (G2 h p)
    (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly)) (Ar)
    (Spike.Lib.AllocReach.IN (Ar) (fun _ => none) (fun _ => 0) J) Dt (Spike.Lib.A64.WriteAb.Ab (Ly).lab) L ls s c fs

set_option hygiene false in
/-- The take's step relation at the record. -/
local notation "KT" => TakeK ((Ly).lab StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- The `j`th block's code facts (`ElH`'s). -/
local notation "FC" => fnCode2OfPMe hp h Λ j d hd

/-- **`cxBlk2_ofCxOkHA` at a chooser `FCr`** (`CxOkHF`; the facts
`H : SFacts` in place of `Accepted2`, the chooser's frames at the frame row
`hfr`): the context's blocks inside `W2` at `FCr j d hd hn`. -/
theorem cxBlk2_ofCxOkHAF2 (H : Spike.Lib.LowerNode.SFacts p) {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (FCr : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d → d.name = "rodata" →
      FnCode2 (LY0).exe (LY0).prog (LY0).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY0
            (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d)
    (hfr : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hn : d.name = "rodata") (fS : Nat),
      (∀ f fi, (f, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx → f.checkStack = true →
        f.name = Scc.Lower.Names.user "rodata" →
          (Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi f).frame = fS) →
      (FCr j d hd hn).cx.frame = fS)
    (hTg : tgOkB2 OP = true) {Dt : State → Prop} (J : InvS) (L' : Lbl) (ls' : Lsize) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) (hn : d.name = "rodata") {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isaLSE2}
    (hc : CxOkHF h FCr j R F fs fp ra tp G0 Ab) :
    CxBlk2 (W2R J Dt L' ls') (KT) p L' ls' (FCr j d hd hn) R F fs fp ra G0 := by
  obtain ⟨d', hd', L, D1, fS, nS, v, g, fr, J0, hn', hfS, hnS, hL0, hLm, hL8, hD18, hL1, hrow,
    ⟨hR0, hal, hF', hFF, hra, -, hct, -⟩, -, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
  cases (Option.some.inj (hd.symm.trans hd'))
  have hframe : (FCr j d hd hn).cx.frame = fS := hfr j d hd hn fS hrow
  have hpN := H.zb
  have hs' : (Scc.Lower.setupOf p).isSome = true := by rw [hty]; rfl
  have hsw := (setupIn_sw_eq h (tail_setup_of_accepted2AF h H hs') (rtCodeOkS_setupWords2AF h H hs')).1
  have hZ := setupMC_Z _ hsw
  have hlo0 : ((swR v (-L) 0).callee (-(setupMC (setupWords2 p)).Z.toInt) (-D1) 0).lo ≤
      -((FCr j d hd hn).cx.frame : Int) := by
    show -D1 ≤ _; rw [hframe]; omega
  have hFO0 : ∀ m, F m → StackOff (rS0 (Ly)) ((swR v (-L) 0).callee (-(setupMC (setupWords2 p)).Z.toInt) (-D1) 0)
      m := by
    intro m hm
    obtain ⟨⟨⟨hv, -⟩, hoff⟩, hcc⟩ := hFF m hm
    subst hv
    have hok : (swR (TOP) (-L) 0).OK := by
      rw [Spike.Lib.A64.Rt.stacksA_lab0]; exact Spike.Lib.A64.Rt.rt_hokD _ hL0 hLm
    have h8 : (swR (TOP) (-L) 0).base.toNat % 8 = 0 := by
      show (TOP).toNat % 8 = 0
      rw [Spike.Lib.A64.Rt.stacksA_lab0]; have := Spike.Lib.A64.Rt.rt_h16 (Ly); omega
    exact Spike.Lib.A64.Flow.Ret0.Inst.stackOff_callee hok h8 (by show (-L) % 8 = 0; omega)
      (by show (0 : Int) % 8 = 0; rfl)
      (by show -L ≤ _; omega) (by omega) (by show _ < (0 : Int); omega) (by omega) hoff hcc
  -- the setup call's return point (`scc_rt_main`'s marshalling block at `sp0`, one instruction past
  -- `e0`) is off the write abort
  have hraP : PosOff OP (Ly).lab ((Ly).lab (setupMC (setupWords2 p)).e0 + 4) := by
    have hin := Spike.Lib.A64.Rt.mainSIn_of_okS (rtCodeOkS_setupWords2AF h H hs')
    simp only [Spike.Lib.A64.Rt.mainSIn, Bool.and_eq_true] at hin
    have h0 := posOff_of_blockAt (lab := (Ly).lab) hin.1.1.2 (by simp only [setupMC]; decide) (i := 0)
      (by simp [Spike.Lib.A64.Rt.marshal]; omega)
    have hg : (Ly).lab (setupMC (setupWords2 p)).sp0 = (Ly).lab (setupMC (setupWords2 p)).e0 + 4 :=
      Scc.Cert.Rt.A64.label_labelGap (Ly).lays hin.1.1.1.2
    rw [Nat.add_zero, ofNat4_zero, hg] at h0
    exact h0
  exact cxBlk2_ofFn (Λ := (Ly).Λ) (Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (Scc.Lower.imms2Of p) (rS := rS0 (Ly)))
    (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h) hpN (FCr j d hd hn) hF' hR0 hal hlo0
    (show (0 : Int) ≤ 0 from Int.le_refl _) (by show (-D1) % 8 = 0; omega) (by show (0 : Int) % 8 = 0; rfl)
    (Spike.Lib.A64.Rt.rS0_sub _) (Spike.Lib.A64.Rt.fitS_of_sub _ (Spike.Lib.A64.Rt.rS0_sub _)) hFO0
    (fun s _ => (framesPlaced_setupF h H hty hct s).imp fun _ hB =>
      FramesPlacedInI.mono_lbl (fun _ _ h0 => by cases h0) hB)
    (fun _ hc0 => FrOk2.runM hpN hc0 (FrOk2.step hpN (hct.step []) (hf0_start2A hty _)))
    (fun _ _ h => h) (by rw [hra, Int64.ofBitVec_toBitVec]; exact hraP)
    (hTg_of_tgOkB2 (Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (Scc.Lower.imms2Of p) (rS := rS0 (Ly))) hTg
      (FCr j d hd hn).hf (FCr j d hd hn).h1 (FCr j d hd hn).h16 (fun _ _ h => h))

end Assembled

section Tr

open Spike.Lib.LowerNode (TailOf)

end Tr

section Hello1

/-- The program. -/
local notation "P1A" => Spike.Test.Hello1MainSrc.hello1o

end Hello1

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.cxBlk2_ofCxOkHAF2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.cxBlk2_ofCxOkHAF2
