/-
**The start of an `Accepted3a` program without a setup block** (AArch64):
the `Accepted3a` twin of `h0NoneW` (`Spike/Lib/LowerA64/G1NoSetup.lean`) at a
code facts family `Fm`. `main`'s call at the bare start from `main`'s
segment at a chooser of `main`'s code facts (`MainSegLC` at the start's
placement), as `mainCallWSF_bareSeg` at `SFacts`.

- `mainSig_bareF`: without a setup block `main` takes the unit and returns `Int`;
- `mainCallWSF_bareSegC`: `main`'s call at the bare start from `MainSegLC`;
- `in2AW3_noSetup`: `In2AW` for an `Accepted3a` program without a setup block.
-/
import Spike.Lib.LowerA64.G1NoSetupCallStmt
import Spike.Lib.LowerA64.G1NoSetupH0
import Spike.Lib.LowerA64.G1MainCall3L
import Spike.Lib.LowerA64.Closed2AtWA
import Spike.Lib.LowerA64.CodeR3

namespace Spike.Lib.LowerA64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64
open Spike.Lib Spike.Lib.A64.Flow
open Spike.Lib.LowerNode
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow.Ret0
open Scc.Sem (Range ValRep)
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib.A64ConsumerS (InvS)
open Spike.Lib.AllocReach (Reach)
open Spike.Lib.A64.Rt (RuntimeLayout bareMC MainCallWSF rS0 arOf swFSL rtF)

/-- **Without a setup block `main` takes the unit and returns `Int`**
(`mainSig_bare2` at `SFacts`). -/
theorem mainSig_bareF {p : Prog} (H : Spike.Lib.LowerNode.SFacts p) (hs : Scc.Lower.setupOf p = none) {d : Decl}
    (hfd : p.find? (·.name == "main") = some d) : d.argTy = .unit ∧ d.retTy = .int := by
  have hn : d.name = "main" := by simpa using List.find?_some hfd
  obtain ⟨_, _, _, hE⟩ := H.mainD d (List.mem_of_find?_eq_some hfd) hn
  unfold Scc.Lower.main2 at hE
  rw [hs] at hE
  simp only [Bool.and_eq_true, beq_iff_eq] at hE
  exact ⟨hE.1.2, hE.1.1.2⟩

section Generic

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
local notation "OP" => Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))

set_option hygiene false in
/-- `W2At` at `Closed2AtA`'s instance. -/
local notation "W2S" J:max => W2At h (imms2Me Λ p) p Spike.Lib.LowerNode.IsNum (rS0 (Ly)) J Dt (fun _ => 0)

set_option hygiene false in
/-- `MSAt` at `Closed2AtA`'s instance (the nodes' abort `ab2`). -/
local notation "MSS" J:max => MSAt h (imms2Me Λ p) p Spike.Lib.LowerNode.IsNum J (ab2 p (Ly).lab) (fun _ => 0)

set_option hygiene false in
/-- The stack take at the first stack's range. -/
local notation "KT" => TakeK ((Ly).lab StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- The first stack's top. -/
local notation "TOP" => stacksA (Ly).lab + 0#64 + 16384#64

set_option hygiene false in
/-- The first TCB's address. -/
local notation "X0" => pinA (Ly).lab + 0#64 + 8#64

set_option hygiene false in
/-- The first TCB. -/
local notation "TP0" => UInt64.ofBitVec (X0)

set_option hygiene false in
/-- The switch region's frame condition below the top `v`. -/
local notation "FS" v:max => swFSL L (rS0 (Ly)) (TOP) (limA (TP0)) v

set_option hygiene false in
/-- The switch region's frame condition with `WordsNone`. -/
local notation "FWS" v:max => fun m => Spike.Lib.DmemPriv.WordsNone (Ly).Λ (MachineData.dmem m) ∧ (FS v) m

set_option hygiene false in
/-- `main`'s code facts at a chooser `FCm`. -/
local notation "FCM" => FCm j d hd hdn

set_option hygiene false in
/-- The ghosts at `main`'s frame. -/
local notation "GM" cP:max => fun c => Spike.Lib.FrameRunM p (cP, []) (c, [])

set_option linter.unusedVariables false in
/-- **`main`'s call at the bare start from `main`'s segment at a chooser of
`main`'s code facts** `FCm` (`mainCallWSF_bareSeg` at `SFacts` and
`MainSegLC` at the start's placement, `MainCx2.toL`). -/
theorem mainCallWSF_bareSegC {Dt : State → Prop} (H : Spike.Lib.LowerNode.SFacts p)
    (FCm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d → d.name = "main" →
      FnCode2 (LY0).exe (LY0).prog (LY0).endPc
      (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
        Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab bareMC.e0 + 4).toBitVec).toBitVec.toNat)
      (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab (Int64.ofBitVec ra))
      (imms2Me Λ p) (TailAt2 p j) d)
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hdn : d.name = "main"), ProOK LY0 (FCM))
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hdn : d.name = "main"),
      (FCM).lcx = lcx2 p cfg.layout.obj d)
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hdn : d.name = "main"),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (FCM).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (FCM).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hLP : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d → d.name = "main" → ∀ x is a ts e',
      TailOf (.let_ x (.call "print" is a ts) e') d.body →
      (Scc.Frontend.externs p).find? (·.1 == "print") = none → is = [])
    (hs : Scc.Lower.setupOf p = none) (hm : Scc.Lower.mainRetOk p = true) (hcfg : CfgNeedOkA pcfg = true)
    {L D : Int} {lM : String} {fM nM : Nat}
    (hB : Bounds0A cfg p (Ly) L D lM fM nM) (J : InvS) (HM : MainSegLC h FCm Dt J)
    (v : BitVec 64) :
    MainCallWSF (W2S J) (KT) p (fun _ => none) (MSS J) (Ly).exe (Ly).endPc (swR v (-L) 0) (FWS v)
      bareMC.fn bareMC.Z D (Int64.ofInt (fM : Int)) (fun c _ => c = Spike.Lib.A64Consumer.c0)
      (fun c fs v => UPostRF p (fun _ => none) c fs v ∧ MainCtlV (lay2 Λ p) (fun _ => none) c fs v)
      ((Ly).lab bareMC.e0 + 4).toBitVec TP0 := by
  obtain ⟨hrM, -, -, hnM, hrowM, hL0, hLm, hL8, hD0, hD8, hLZ, -, -, -⟩ := hB
  -- off the first stack's top, no state is in the switch region's frame condition (`swF`)
  refine (Classical.em (v = TOP)).elim (fun hv => ?pos) (fun hv => ?neg)
  case neg =>
    intro F' _ _ _ hFF _ _ _
    refine ⟨fun _ _ _ => False, fun s c fs hP => ?_, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
    obtain ⟨⟨-, -, -, -, σ, -, hF, -⟩, -⟩ := hP
    exact hv (hFF _ hF).1.2.1.1
  subst hv
  obtain ⟨d, hfd⟩ : ∃ d, p.find? (·.name == "main") = some d :=
    Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr (List.any_eq_true.mp H.main) : (p.find? (·.name == "main")).isSome)
  obtain ⟨hu, hint⟩ := mainSig_bareF H hs hfd
  obtain ⟨j, hd, hdn⟩ := Spike.Lib.LowerNode.main_compiled2 hfd
  have hok : Scc.Lower.heldRetOk d.body = true := by simpa [Scc.Lower.mainRetOk, hfd] using hm
  have hsub := Spike.Lib.A64.Rt.rS0_sub (Ly)
  obtain ⟨w, fi, hLw, hna, hmem, hcx⟩ := hs2 j d hd hdn
  have hna0 : (FCM).na = 0 := by
    rw [hna]
    have := hLw.1
    rw [hu] at this
    exact (Option.some.inj this).symm
  have hZU : Int64.ofInt (fM : Int) = Int64.ofInt (FCM).cx.frame := by
    rw [hcx, hrowM _ _ hmem rfl (by show Scc.Lower.Names.user d.name = _; rw [hdn])]
  refine mainCallWSF_ofPlaceOKHVC0F (hL8 := by rw [Spike.Lib.A64.Rt.pinA_lab0, Spike.Lib.A64.Rt.limA_tcb0]; exact (Ly).words_al _ ((Ly).fld_mem (by decide))) (CxOk := fun _ _ _ _ _ _ _ _ => True) h hd (hLP j d hd hdn) (FCM)
    (hpro j d hd hdn) (hlcx j d hd hdn) hint hok (hlitP_of_mainRetOk hm hfd) (fun _ _ _ => mainCtlV_held)
    (mainUIn_bare2F h H hs) (by rw [(FCM).hfn, hdn]; rfl)
    (posOff_proLF h (hs2 j d hd hdn) (hpro j d hd hdn).1 _) hu hfd hna0 hZU ?_
    (fun m hm => hm.2.1.2) hsub (Spike.Lib.A64.Rt.fitS_of_sub _ hsub) H.zb ?_
  · rw [Spike.Lib.A64.Rt.pinA_lab0, Spike.Lib.A64.Rt.limA_tcb0]
    exact ((Ly).words_mapped _ ((Ly).fld_mem (by decide))).2.1
  · intro F' hok' h16 hst hF g hra htp cP hcP
    have hC := mainCx2_bareF h H hs hcfg hrM hnM hL0 hLm hL8 hD0 hD8 hLZ hok' h16 hst hF hra htp
    obtain ⟨Ab, hab, hC2, hL, hN, hP, hCH, hPH, hA⟩ := HM _ _ .base j d hd hdn _ F' g cP (hC.toL h) hcP
    rw [htp] at hab hC2 hL hN hP hCH hPH
    exact ⟨GM cP, Ab, hab, hC2, hL, hN, hP, hCH, hPH, hA⟩

/-- **`In2AW` for an `Accepted3a` program without a setup block** (the twin
of `h0NoneW` at a code facts family `Fm`): the landings' states empty,
`H0InAW` by `h0InW_bareF` at the bounds of `stackBounds0F` and `main`'s call
from `mainCallWSF_bareSegC` at `main`'s code facts
`FnCode3.toC2 (Fm j d hd) (main_noTail3 hp hd hn)` and `MainSeg3LF`. -/
theorem in2AW3_noSetup (hp : Scc.Lower.Accepted3a p = true)
    (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab bareMC.e0 + 4).toBitVec).toBitVec.toNat)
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
    (hs : Scc.Lower.setupOf p = none) (hm : Scc.Lower.mainRetOk p = true) (hcfg : CfgNeedOkA pcfg = true)
    {E : Entry} (hE : E.Ok (lay2 Λ p)) (HM : ∀ J, MainSeg3LF h hp Fm (fun _ => True) J) : In2AW h E := by
  obtain ⟨L, D, lM, fM, nM, hB⟩ := stackBounds0F h (Spike.Lib.LowerNode.SFacts.ofAcc3a hp) hs hcfg (Ly)
  exact ⟨fun _ _ _ _ _ _ _ _ => False, fun _ => True,
    h0InW_bareF h (Spike.Lib.LowerNode.SFacts.ofAcc3a hp) (codeR3_ofAcc3a hp h) hs hE hB
      (fun L D lM fM nM hB J _ v => by
        rw [c0_start_none hs]
        exact userCallWSF_of_mainCallWSF (mainCallWSF_bareSegC h (Spike.Lib.LowerNode.SFacts.ofAcc3a hp)
          (fun j d hd hn => FnCode3.toC2 (Fm j d hd) (main_noTail3 hp hd hn))
          (fun j d hd _ => hpro j d hd) (fun j d hd _ => hlcx j d hd) (fun j d hd _ => hs2 j d hd)
          (fun _ _ hd hn _ _ _ _ _ ht hx => heldLit_print3 hp hd hn ht hx) hs hm hcfg hB J (HM J) v)),
    ⟨fun _ _ _ _ _ _ _ _ _ _ => SegWS.empty fun _ _ _ h => h⟩⟩

end Generic

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.mainSig_bareF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.mainSig_bareF

/-- info: 'Spike.Lib.LowerA64.mainCallWSF_bareSegC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.mainCallWSF_bareSegC

/-- info: 'Spike.Lib.LowerA64.in2AW3_noSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.in2AW3_noSetup
