/-
**The start of an `Accepted3a` program without a setup block** (x86-64):
the `Accepted3a` twin of `h0NoneW` (`Spike/Lib/LowerX64/G1NoSetup.lean`) at a
code facts family `Fm`. `main`'s call at the bare start from `main`'s
segment at a chooser of `main`'s code facts (`MainSegLC` at the start's
placement), as `mainCallWSF_bareSeg` at `SFacts`.

- `mainSig_bareF`: without a setup block `main` takes the unit and returns `Int`;
- `mainCallWSF_bareSegC`: `main`'s call at the bare start from `MainSegLC`;
- `in2XW3_noSetup`: `In2XW` for an `Accepted3a` program without a setup block.
-/
import Spike.Lib.LowerX64.G1NoSetupCallStmt
import Spike.Lib.LowerX64.G1NoSetupH0
import Spike.Lib.LowerX64.G1MainCall3L
import Spike.Lib.LowerX64.CodeR3

namespace Spike.Lib.LowerX64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Sem Scc.Sem.X64
open Spike.Lib Spike.Lib.X64
open Scc.Lower.InvX64
open Spike.Lib.LowerNode
open Spike.Lib.Consumer1 Spike.Lib.X64Consumer Spike.Lib.X64ConsumerS Spike.Lib.X64ConsumerA
open Spike.Lib.X64.Flow.Ret0
open Scc.Sem (Range ValRep)
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Spike.Lib.X64ConsumerS (InvS)
open Spike.Lib.AllocReach (Reach)
open Spike.Lib.X64.Rt (RuntimeLayout bareMC rS0 MainCallWSF UserCallWSF swFSL)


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
  {sizes : List Nat} {labelOffs : List (String × Nat)}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- `W2At` at `Closed2At`'s instance. -/
local notation "W2S" J:max => W2At h (imms2Me Λ p) p Spike.Lib.LowerNode.IsNum (rS0 (Ly)) J Dt (fun _ => 0)

set_option hygiene false in
/-- `MSAt` at `Closed2At`'s instance (the nodes' abort `ab2`). -/
local notation "MSS" J:max => MSAt h (imms2Me Λ p) p Spike.Lib.LowerNode.IsNum J (ab2 p (Ly).lab) (fun _ => 0)

set_option hygiene false in
/-- The stack take at the first stack's range. -/
local notation "KT" => TakeK ((Ly).lab StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- `scc_rt_main`'s callee region of the switch region at depth `L`, below
the top `v`. -/
local notation "RS" v:max => ((swR v (-L) 0).callee (-8 - 0) (8 - L) 8)

set_option hygiene false in
/-- The switch region's frame condition with `WordsNone`, below the top
`v`, the caller's cells outside `RS v`. -/
local notation "FS" v:max => (fun m => (Spike.Lib.DmemPriv.WordsNone (Ly).Λ m.dmem ∧
  swFSL L (rS0 (Ly)) (stacksA (Ly).lab + 0#64 + 16384#64) (limA (tpOf (pinA (Ly).lab + 0#64 + 8#64))) v m) ∧
  CallerCells (swR v (-L) 0) (-8 - 0) (8 - L) 8 m)

set_option hygiene false in
/-- The first TCB. -/
local notation "TP0" => tpOf (pinA (Ly).lab + 0#64 + 8#64)

set_option hygiene false in
/-- The first stack's top. -/
local notation "TOP" => stacksA (Ly).lab + 0#64 + 16384#64

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates. -/
local notation "LY0" => RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)

set_option hygiene false in
/-- `main`'s code facts at a chooser `FCm`. -/
local notation "FCM" => FCm j d hd hdn

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)


set_option linter.unusedVariables false in
/-- **`main`'s call at the bare start from `main`'s segment at a chooser of
`main`'s code facts** `FCm` (`mainCallWSF_bareSeg` at `SFacts` and
`MainSegLC` at the start's placement, `MainCx2.toLAt`). -/
theorem mainCallWSF_bareSegC {Dt : State → Prop} (H : Spike.Lib.LowerNode.SFacts p)
    (FCm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d → d.name = "main" →
      FnCode2 (LY0).exe (LY0).prog (LY0).endPc
      (fun ra => Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
        Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat)
      (fun ra => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab (Int64.ofBitVec ra))
      (imms2Me Λ p) (TailAt2 p j) d)
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hdn : d.name = "main"), ProOK LY0 d (FCM))
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hdn : d.name = "main"),
      (FCM).lcx = lcx2 p cfg.layout.obj d)
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hdn : d.name = "main"),
      ∃ w : Spike.Lib.LowerNode.Low2, Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧ (FCM).na = w.na ∧
        Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs ∧
        (FCM).fr = frOf (Scc.Lower.X64.lowerAll cfg p).low.ir
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hLP : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d → d.name = "main" → ∀ x is a ts e',
      TailOf (.let_ x (.call "print" is a ts) e') d.body →
      (Scc.Frontend.externs p).find? (·.1 == "print") = none → is = [])
    (hs : Scc.Lower.setupOf p = none) (hm : Scc.Lower.mainRetOk p = true) (hcfg : CfgNeedOk pcfg = true)
    {L D : Int} {lM : String} {fM nM : Nat}
    (hB : Bounds0X cfg p sizes labelOffs (Ly) L D lM fM nM) (J : InvS) (HM : MainSegLC h FCm Dt J)
    (v : BitVec 64) :
    MainCallWSF (W2S J) (KT) p (fun _ => none) (MSS J) (Ly).exe (Ly).endPc (RS v) (FS v)
      bareMC.fn bareMC.Z D (Int64.ofInt (fM : Int)) (fun c _ => c = Spike.Lib.X64Consumer.c0)
      (fun c fs v => UPostRF p (fun _ => none) c fs v ∧ MainCtlV (lay2 Λ p) (fun _ => none) c fs v)
      ((Ly).lab bareMC.sp0).toBitVec TP0 := by
  refine (Classical.em (v = TOP)).elim (fun hv => ?pos) (fun hv => ?neg)
  case neg =>
    intro F' _ _ hFF _ _ _
    refine ⟨fun _ _ _ => False, fun s c fs hP => ?_, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
    obtain ⟨⟨-, -, -, -, σ, -, hF, -⟩, -⟩ := hP
    exact hv (hFF _ hF).1.1.2.1.1
  obtain ⟨-, -, -, -, -, hrowM, -⟩ := id hB
  obtain ⟨d, hfd⟩ : ∃ d, p.find? (·.name == "main") = some d :=
    Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr (List.any_eq_true.mp H.main) : (p.find? (·.name == "main")).isSome)
  obtain ⟨hu, hint⟩ := mainSig_bareF H hs hfd
  obtain ⟨j, hd, hdn⟩ := Spike.Lib.LowerNode.main_compiled2 hfd
  have hok : Scc.Lower.heldRetOk d.body = true := by simpa [Scc.Lower.mainRetOk, hfd] using hm
  have hsub := Spike.Lib.X64.Rt.rS0_sub (Ly)
  obtain ⟨w, hLw, hna, hmem, hfr⟩ := hs2 j d hd hdn
  have hna0 : (FCM).na = 0 := by
    have hw := hLw.1
    rw [hu, show Scc.Obj.valWords .unit = some 0 from rfl] at hw
    rw [hna]; exact (Option.some.inj hw).symm
  have hframe : (FCM).fr.size = fM := by
    rw [hfr]; exact hrowM _ hmem rfl (by show Scc.Lower.Names.user d.name = _; rw [hdn])
  refine mainCallWSF_ofPlaceOKHMVCR0F (hL8 := by rw [(Ly).lab_pin, Spike.Lib.X64.Rt.limA_tcb0]; exact (Ly).words_al _ ((Ly).fld_mem (by decide))) (Λv := lay2 Λ p) (CxOk := fun _ _ _ _ _ _ _ _ => True) h hd
    (hLP j d hd hdn) (FCM) (hpro j d hd hdn) (hlcx j d hd hdn) hint
    hok (hlitP_of_mainRetOk hm hfd) (mainUIn_bare2F h H hs)
    (by rw [(FCM).hfn, hdn]; rfl) (posOff_proL_mainC h ⟨w, hLw, trivial, hmem, hfr⟩) hu hfd hna0
    (by rw [hframe]) ?_
    (fun m hm => hm.1.2.1.2) hsub (Spike.Lib.X64.Rt.fitS_of_sub _ hsub) H.zb ?_
  · rw [(Ly).lab_pin, Spike.Lib.X64.Rt.limA_tcb0]
    exact ((Ly).words_mapped _ ((Ly).fld_mem (by decide))).2.1
  · intro F' hok' hst hFF g hra htp _
    have hC := (mainCx2_bareF h H hs hcfg hB hv hok' hst hFF hra htp).toLAt h (fun _ => none) (fun _ => 0)
    obtain ⟨Ab, hab, hC2, hL, hN, hP, hCH, hPH, hA⟩ := HM _ _ .base j d hd hdn _ F' g _ hC frOk2_c0
    rw [htp] at hab hC2 hL hN hP hCH hPH
    exact ⟨fun c => Spike.Lib.FrameRunM p (Spike.Lib.X64Consumer.c0, []) (c, []), Ab, hab, hC2, hL, hN, hP, hCH, hPH, hA⟩

/-- **`In2XW` for an `Accepted3a` program without a setup block** (the twin
of `h0NoneW_of_mainCall0` at a code facts family `Fm`): the landings'
states empty, `H0InW` by `h0InW_bareF` at the bounds of `stackBounds0F` and
`main`'s call from `mainCallWSF_bareSegC` at `main`'s code facts
`FnCode3.toC2 (Fm j d hd) (main_noTail3 hp hd hn)` and `MainSeg3LF`. -/
theorem in2XW3_noSetup (hp : Scc.Lower.Accepted3a p = true)
    (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra))
        (imms2Me Λ p) (TailAt2 p j) d)
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 d (Fm j d hd))
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = lcx2 p cfg.layout.obj d)
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ w : Spike.Lib.LowerNode.Low2, Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧ (Fm j d hd).na = w.na ∧
        Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs ∧
        (Fm j d hd).fr = frOf (Scc.Lower.X64.lowerAll cfg p).low.ir
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hs : Scc.Lower.setupOf p = none) (hm : Scc.Lower.mainRetOk p = true) (hcfg : CfgNeedOk pcfg = true)
    {E : Entry} (hE : E.Ok (lay2 Λ p)) (HM : ∀ J, MainSeg3LF h hp Fm (fun _ => True) J) : In2XW h E := by
  obtain ⟨L, D, lM, fM, nM, hB⟩ := stackBounds0F h (Spike.Lib.LowerNode.SFacts.ofAcc3a hp) hs hcfg (Ly)
  exact ⟨fun _ _ _ _ _ => fun _ _ _ => False, fun _ => True,
    h0InW_bareF h (Spike.Lib.LowerNode.SFacts.ofAcc3a hp) (codeR3_ofAcc3a hp h) hs hE hB
      (fun L D lM fM nM hB J _ v => by
        rw [c0_start_none hs]
        exact userCallWSF_of_mainCallWSF (mainCallWSF_bareSegC h (Spike.Lib.LowerNode.SFacts.ofAcc3a hp)
          (fun j d hd hn => FnCode3.toC2 (Fm j d hd) (main_noTail3 hp hd hn))
          (fun j d hd _ => hpro j d hd) (fun j d hd _ => hlcx j d hd) (fun j d hd _ => hs2 j d hd)
          (fun _ _ hd hn _ _ _ _ _ ht hx => heldLit_print3 hp hd hn ht hx) hs hm hcfg hB J (HM J) v)),
    ⟨fun _ _ _ _ _ _ _ _ _ _ => SegWS.empty fun _ _ _ h => h⟩⟩

end Generic

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.mainSig_bareF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.mainSig_bareF

/-- info: 'Spike.Lib.LowerX64.mainCallWSF_bareSegC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.mainCallWSF_bareSegC

/-- info: 'Spike.Lib.LowerX64.in2XW3_noSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.in2XW3_noSetup
