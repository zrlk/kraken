/-
**The lane stores and buffers at a generic base context at a reachable
placement** (AArch64): `LaneBuf2StmtL` (`Spike/Lib/LowerA64/G1FnSpecL.lean`),
`laneBuf2`'s (`Spike/Lib/LowerA64/G1LaneBuf.lean`) at a context `CxG2ML`
whose placement `L`, `ls` is reachable by allocations from the start's.

As `laneBuf2`, with the placement's facts the lane stores ask for from its
reachability (`CxCore2L.hre`) where `laneBuf2` had them vacuous at no label
placed: every placed label has room after it (`Reach.lblRoom`), lies in the
heap (`lblRange_reach`) and its words are heap words (`heapW_ofReach`, the
counter's item a zeroed word by `ctrZ_ofPlaceOK`); the allocations'
`AllocW2At` at `L`, `ls` from `CxCore2L.hAW`, their heap abort at `L` one of
`AbG2L`'s.

- `laneBuf2L`: `LaneBuf2StmtL`.
-/
import Spike.Lib.LowerA64.G1FamL
import Spike.Lib.LowerA64.G1LaneBuf
import Spike.Lib.LowerA64.G1FnSpecL
import Spike.Lib.LowerA64.HeapW
import Spike.Lib.AllocReachRoom
import Spike.Lib.LblRangeReach
import Spike.Lib.Rt.A64CtrZOfEmitted

namespace Spike.Lib.LowerA64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem (Marks Range)
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib (Region)
open Spike.Lib.A64.Flow
open Spike.Lib.A64.Rt (rS0)
open Spike.Lib.LowerNode (compiled2 TailAt2 TailOf IsNum imms2Me)

section Place

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

/-- **`LaneBuf2StmtL`**: at every context `CxG2ML` of the `j`th compiled
block at a reachable placement `L`, `ls` (return address in the code
facts' `RaOk`), the lane stores (`laneC_w2E`, the placed labels' room,
range and heap words from the placement's reachability) and the buffers
(`newBufC_of`). -/
theorem laneBuf2L (hp : Scc.Lower.Accepted2 p = true) : LaneBuf2StmtL h hp := by
  intro Dt J L ls j d hd R F fs fp ra tp G0 Ab hcx hra
  obtain ⟨H, hAb⟩ := hcx
  have hlo := room2Own h hp j d hd 256 R.lo (H.room d hd)
  have hI := Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (imms2Me Λ p) (rS := rS0 (Ly))
  have hI0 := Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (Scc.Lower.imms2Of p) (rS := rS0 (Ly))
  have hsp := fnCode2OfPMe_spec hp h Λ j d hd
  have hs := Spike.Lib.A64.Rt.arOf_sub h
  refine ⟨?_, ?_⟩
  · rw [okPc_imms h] at hI
    exact laneC_w2E hI (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h) (fnCode2OfPMe hp h Λ j d hd).hf
      (fnCode2OfPMe hp h Λ j d hd).hdv (fnCode2OfPMe hp h Λ j d hd).h1 (fnCode2OfPMe hp h Λ j d hd).h16 H.hR H.hal (by omega) H.hhi H.hl H.hh
      (Spike.Lib.A64.Rt.rS0_sub (Ly)) (Spike.Lib.A64.Rt.fitS_of_sub _ (Spike.Lib.A64.Rt.rS0_sub (Ly))) H.hFO H.hFS
      (Spike.Lib.LowerNode.progNoS_zbad_of_accepted2 hp) (H.hrs d hd) H.hfp _ tp (fun _ _ h' => h') H.hrd
      (H.hre.lblRoom Spike.Lib.AllocReach.lblRoom_none hs (below32_of_placeOKAt h))
      (Spike.Lib.lblRange_reach hs (fun _ => rfl) H.hre) H.hwn
      (heapW_ofReach h (Spike.Lib.A64.Rt.ctrZ_ofPlaceOK h) H.hwn (fun _ => rfl) H.hre) H.hG0F
      (hlbl8 := Spike.Lib.lblAl_reach (fun _ => rfl) H.hre)
  · refine newBufC_of (fnCode2OfPMe hp h Λ j d hd).hf (fnCode2OfPMe hp h Λ j d hd).h1
      (fnCode2OfPMe hp h Λ j d hd).h16 (fnCode2OfPMe hp h Λ j d hd).hp (fnCode2OfPMe hp h Λ j d hd).hend
      (allocIn_of_placeOKAt h) H.hFS H.hR H.hal ?_ H.hhi ((fnCode2OfPMe hp h Λ j d hd).hCd ra hra) ?_
      (W₀ := fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p IsNum
        (Spike.Lib.A64.PhRec.GOf Ly (Spike.Lib.A64.PhRec.m0Of (Ly).Λ
          (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)))
          (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).secs))
        (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly)) (Spike.Lib.A64.Rt.arOf (Ly).Λ)
        (Spike.Lib.AllocReach.IN (Spike.Lib.A64.Rt.arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) Dt
        (Spike.Lib.A64.WriteAb.Ab (Ly).lab) lbl lsize s c fs)
      (fun _ _ h' => h') H.hK H.hG0 (fun x cn τ e ht => elem2_of_tailOf hp hd (ht d hd)) _ ?_ ?_
    · simp only [Spike.Lib.A64.Flow.NewBuf.allocAbortDepth, Spike.Lib.A64.Flow.NewBuf.allocFrame]; omega
    · intro pc g k hb
      rw [hsp.2.1] at hb
      exact cdOf_of_blC hI0 hb.1.1
    · intro c0 pc kk x cn τ e env n lits cs bufs tk kv en em hh hc0 hT
      exact H.hAW d hd ⟨x, cn, τ, e, hT⟩ c0 pc kk x cn τ e env n lits cs bufs tk kv en em hh hc0 hT
    · intro Jc pcR s c hJc hJT hX
      exact hAb s c fs ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, H, .inr (.inl ⟨rfl, Jc, pcR, hJc, hJT, hX⟩)⟩


open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates. -/
local notation "LY0" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))

set_option hygiene false in
/-- `W2AtL` at `Closed2AtA`'s instance and the placement `L`, `ls`. -/
local notation "W2L" J:max L:max ls:max => W2AtL h (imms2Me Λ p) p IsNum (rS0 (Ly)) J Dt (fun _ => 0) L ls

set_option hygiene false in
/-- `MSAtL` at `Closed2AtA`'s instance (the nodes' abort `ab2`) and the
placement `L`, `ls`. -/
local notation "MSL" J:max L:max ls:max => MSAtL h (imms2Me Λ p) p IsNum J (ab2 p (Ly).lab) (fun _ => 0) L ls

set_option hygiene false in
/-- The take's outside moves. -/
local notation "KT" => Spike.Lib.A64.Flow.Ret0.TakeK ((Ly).lab Spike.Lib.A64.Flow.Ret0.StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)

set_option hygiene false in
/-- The return address's phase at `main`'s return point. -/
local notation "RAOK" ra:max => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
  Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat

/-- **`LaneBuf2StmtL` at a code facts family** `Fm` (over `CxGMLF`). -/
def LaneBufLF (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d) :
    Prop :=
  ∀ (Dt : State → Prop) (J : InvS) (L : WeakMem.AllocLabel → Option Nat) (ls : WeakMem.AllocLabel → Nat)
    (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop)
    (Ab : FragS isaLSE2),
    CxGMLF h Fm Dt J L ls j R F fs fp ra tp G0 Ab → RAOK ra →
    LaneC p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra) ((Fm j d hd).Bl ra) (LY0).exe
      (LY0).endPc R F (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab ∧
    NewBufC p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra) ((Fm j d hd).Bl ra) (LY0).exe
      (LY0).endPc R F (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab
      (RetLk d.retTy)

/-- **`laneBuf2L` at a code facts family** (its proof at a family `Fm`, over `CxGMLF`). -/
theorem laneBufLF (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hown : OwnRoomF h Fm)
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).cx (Int64.ofBitVec ra))
    (hzb : ProgNoS Spike.Lib.LowerNode.ZBad p)
    (helem : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d → ∀ {x : String} {cn : At} {τ : Ty} {e : Expr},
      TailOf (.let_ x (.newBuf cn τ) e) d.body → Scc.Lower.elem2 τ = true) :
    LaneBufLF h Fm := by
  intro Dt J L ls j d hd R F fs fp ra tp G0 Ab hcx hra
  obtain ⟨H, hAb⟩ := hcx
  have hlo := hown j d hd 256 R.lo (H.room d hd)
  have hI := Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (imms2Me Λ p) (rS := rS0 (Ly))
  have hI0 := Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (Scc.Lower.imms2Of p) (rS := rS0 (Ly))
  have hs := Spike.Lib.A64.Rt.arOf_sub h
  refine ⟨?_, ?_⟩
  · rw [okPc_imms h] at hI
    exact laneC_w2E hI (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h) (Fm j d hd).hf
      (Fm j d hd).hdv (Fm j d hd).h1 (Fm j d hd).h16 H.hR H.hal (by omega) H.hhi H.hl H.hh
      (Spike.Lib.A64.Rt.rS0_sub (Ly)) (Spike.Lib.A64.Rt.fitS_of_sub _ (Spike.Lib.A64.Rt.rS0_sub (Ly))) H.hFO H.hFS
      hzb (H.hrs d hd) H.hfp _ tp (fun _ _ h' => h') H.hrd
      (H.hre.lblRoom Spike.Lib.AllocReach.lblRoom_none hs (below32_of_placeOKAt h))
      (Spike.Lib.lblRange_reach hs (fun _ => rfl) H.hre) H.hwn
      (heapW_ofReach h (Spike.Lib.A64.Rt.ctrZ_ofPlaceOK h) H.hwn (fun _ => rfl) H.hre) H.hG0F
      (hlbl8 := Spike.Lib.lblAl_reach (fun _ => rfl) H.hre)
  · refine newBufC_of (Fm j d hd).hf (Fm j d hd).h1
      (Fm j d hd).h16 (Fm j d hd).hp (Fm j d hd).hend
      (allocIn_of_placeOKAt h) H.hFS H.hR H.hal ?_ H.hhi ((Fm j d hd).hCd ra hra) ?_
      (W₀ := fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p IsNum
        (Spike.Lib.A64.PhRec.GOf Ly (Spike.Lib.A64.PhRec.m0Of (Ly).Λ
          (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)))
          (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).secs))
        (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly)) (Spike.Lib.A64.Rt.arOf (Ly).Λ)
        (Spike.Lib.AllocReach.IN (Spike.Lib.A64.Rt.arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) Dt
        (Spike.Lib.A64.WriteAb.Ab (Ly).lab) lbl lsize s c fs)
      (fun _ _ h' => h') H.hK H.hG0 (fun x cn τ e ht => helem j d hd (ht d hd)) _ ?_ ?_
    · simp only [Spike.Lib.A64.Flow.NewBuf.allocAbortDepth, Spike.Lib.A64.Flow.NewBuf.allocFrame]; omega
    · intro pc g k hb
      rw [hBl j d hd] at hb
      exact cdOf_of_blC hI0 hb.1.1
    · intro c0 pc kk x cn τ e env n lits cs bufs tk kv en em hh hc0 hT
      exact H.hAW d hd ⟨x, cn, τ, e, hT⟩ c0 pc kk x cn τ e env n lits cs bufs tk kv en em hh hc0 hT
    · intro Jc pcR s c hJc hJT hX
      exact hAb s c fs ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, H, .inr (.inl ⟨rfl, Jc, pcR, hJc, hJT, hX⟩)⟩

end Place

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.laneBuf2L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.laneBuf2L

/-- info: 'Spike.Lib.LowerA64.laneBufLF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.laneBufLF
