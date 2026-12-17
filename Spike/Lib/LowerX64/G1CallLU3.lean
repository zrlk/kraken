/-
**The allocating block's constructs at a landing's extended placement for an
`Accepted3a` program, at a code facts family** (x86-64):
`Spike/Lib/LowerX64/G1CallLU.lean` at a family `Fm` of `FnCode3` code facts,
the landing contexts `CxOkHF` (the setup block's `FnCode2` by
`rodata_noTail3`), the base contexts `CxCoreLF`, the aborts `AbGLF`, the
plain calls as in `mainSeg3LF_of`.

- `cxCoreLF_ofCxOkHF`: `cxCore2L_ofCxOkH` at `Fm`;
- `callLU3_ofCxOkHF`: `callLU_ofCxOkH` at `Fm`.
-/
import Spike.Lib.LowerX64.G1CallLU
import Spike.Lib.LowerX64.G1MainSeg3L
import Spike.Lib.LowerX64.G1AllocL3

namespace Spike.Lib.LowerX64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Sem Scc.Sem.X64 Scc.Cert.WideX64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Spike.Lib (Region)
open Spike.Lib.Consumer1 Spike.Lib.X64Consumer Spike.Lib.X64ConsumerS Spike.Lib.X64ConsumerA
open Spike.Lib.X64 (swR)
open Spike.Lib.X64.Flow.Ret0
open Spike.Lib.X64.Rt (setupMC rS0 arOf)
open Spike.Lib.LowerNode (FrOk2 setupWords2 compiled2 imms2Me TailAt2 IsNum)
open Spike.Lib.AllocReach (Reach IN)

open Spike.Lib.LowerNode (rodata_noTail3)
open Spike.Lib.X64 (FStable AS)
open Spike.Lib.X64.Flow
open Spike.Lib (FrameRunM)

section CallLU3

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  {sizes : List Nat} {labelOffs : List (String × Nat)}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.X64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates. -/
local notation "LY0" => Spike.Lib.X64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)

set_option hygiene false in
/-- The record's static memory. -/
local notation "M0" => Spike.Lib.X64.PhRec.m0Of (Ly).Λ OP
  (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs).secs

set_option hygiene false in
/-- The first stack's top. -/
local notation "TOP" => stacksA (Ly).lab + 0#64 + 16384#64

set_option hygiene false in
/-- `W2AtL` at `Closed2At`'s instance, the write tail `fun _ => True` and the placement `L`, `ls`. -/
local notation "W2L" J:max L:max ls:max => W2AtL h (imms2Me Λ p) p IsNum (rS0 (Ly)) J (fun _ => True) (fun _ => 0) L ls

set_option hygiene false in
/-- `MSAtL` at `Closed2At`'s instance and the placement `L`, `ls`. -/
local notation "MSL" J:max L:max ls:max => MSAtL h (imms2Me Λ p) p IsNum J (ab2 p (Ly).lab) (fun _ => 0) L ls

set_option hygiene false in
/-- The take's outside moves. -/
local notation "KT" => TakeK ((Ly).lab StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- The `j`th compiled block's code facts (`Fm`'s). -/
local notation "FC" j:max d:max hd:max => Fm j d hd

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)

set_option hygiene false in
/-- The code facts' return address condition. -/
local notation "RAOK" ra:max => Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
  Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat

set_option hygiene false in
/-- The setup block's `FnCode2` (`rodata_noTail3`). -/
local notation "FCRr" => fun j d hd hn => FnCode3.toC2 (Fm j d hd) (rodata_noTail3 hp hd hn hty)

set_option hygiene false in
/-- The program facts. -/
local notation "HS" => Spike.Lib.LowerNode.SFacts.ofAcc3a hp

/-- **`cxCore2L_ofCxOkH` for `Accepted3a` at a code facts family `Fm`**
(`CxCoreLF` from `CxOkHF` at the setup block's `toC2 ∘ Fm`):
(`CxCore2L` in the rebased region `rbR R` at the write tail `fun _ => True`):
`CxOkH` with its bottom key `BotH`, at a placement `L`, `ls` reachable from
none, given a memory in the frame condition (`hm`, for the switch region's
top) and the allocations' `W2` instance there (`hAW`); the region's facts
as `cxCore2_setup`'s, the room from the bottom key's need row. -/
theorem cxCoreLF_ofCxOkHF (hp : Scc.Lower.Accepted3a p = true) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (_hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (_hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).fr (Int64.ofBitVec ra))
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ w : Spike.Lib.LowerNode.Low2, Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧ (Fm j d hd).na = w.na ∧
        Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs ∧
        (Fm j d hd).fr = frOf (Scc.Lower.X64.lowerAll cfg p).low.ir
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hcfg : CfgNeedOk pcfg = true) (J : InvS) {L : Lbl} {ls : Lsize}
    (hre : Reach (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) L ls) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hC : CxOkHF h (FCRr) j R F fs fp ra tp G0 Ab) (hB : BotH h ⟨j, R, F, fp, ra, tp, G0⟩ fs) (hm : ∃ m, F m)
    (hAW : AllocW2At p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra)
      (fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.X64.PhRec.μ (Ly)) p IsNum (Spike.Lib.X64.PhRec.GOf Ly M0)
        (Spike.Lib.X64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.X64.PhRec.Tk (Ly)) (arOf (Ly).Λ)
        (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (fun _ => True) (Spike.Lib.X64.WriteAb.Ab (Ly).lab)
        lbl lsize s c fs)
      (KT) (Ly).exe (Ly).endPc (rbR R) F ((MSL J L ls) fs) fp ra tp G0 (imms2Me Λ p) (TailAt2 p j)
      (RetLk d.retTy)) :
    CxCoreLF h Fm (fun _ => True) J L ls j (rbR R) F fs fp ra tp G0 := by
  obtain ⟨⟨J'', L'', D1'', fS'', v'', D2, lS, lM, nS'', fM, nM, hB2, hSB2⟩, -⟩ := hB
  obtain ⟨d', hd', LD, D1, fS, nS, v, g, fr, J', hn, hfS, hnS, hL0, hLm, hL8, hD18, hL1, hrow,
    ⟨hR0, hb8, hF', hFF, -, -, hct, -⟩, hwn, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hC
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
  obtain ⟨hrS, -, -, hnS2, -⟩ := hB2
  obtain ⟨-, -, hkR, -⟩ := hSB2
  have hD1 : -D1 = -D1'' := congrArg Region.lo hkR
  obtain ⟨m0, hm0⟩ := hm
  have hv : v = TOP := (hFF m0 hm0).1.1.2.1.1
  have hs' : (Scc.Lower.setupOf p).isSome = true := by rw [hty]; rfl
  have hsw := (setupIn_sw_eq h (tail_setup_of_accepted2F h HS hs') (rtCodeOkS_setupWords2F h HS hs')).1
  have hZ := setupMC_Z _ hsw
  have hpN := (HS).zb
  obtain ⟨w, -, -, hmem, hcx⟩ := hs2 j d hd
  have hframe : (FC j d hd).fr.size = fS := by
    rw [hcx]; exact hrow _ hmem rfl (by show Scc.Lower.Names.user d.name = _; rw [hn])
  -- the regions: the switch region, its callee, the setup call's `RC`, its rebased `rbR RC`
  have hok : (swR v (-LD) 0).OK := by
    rw [hv, Spike.Lib.X64.Rt.stacksA_lab0]; exact Spike.Lib.X64.Rt.rt_hokD _ (by omega) hLm
  have htop8 : v.toNat % 8 = 0 := by
    rw [hv, Spike.Lib.X64.Rt.stacksA_lab0]; have := Spike.Lib.X64.Rt.rt_h16 (Ly); omega
  have hR1 : ((swR v (-LD) 0).callee (-8 - 0) (8 - LD) 8).OK :=
    Region.callee_ok hok (by show -LD ≤ _; omega) (by omega) (by show _ < (0 : Int); omega)
      (by show _ ≤ (0 : Int); omega)
  have hb1 : (((swR v (-LD) 0).callee (-8 - 0) (8 - LD) 8).base.toNat : Int) = v.toNat - 8 :=
    Region.callee_base hok (by show -LD ≤ _; omega) (by omega) (by show _ < (0 : Int); omega)
  have hb8' : ((swR v (-LD) 0).callee (-8 - 0) (8 - LD) 8).base.toNat % 8 = 0 := by omega
  have hbc := Region.callee_base (hi' := 8) (kc := -8 - (setupMC (setupWords2 p)).Z.toInt - 8 - 0)
    (lo' := -D1) hR1 (by show 8 - LD ≤ _; omega) (by omega) (by show _ < (8 : Int); omega)
  have hlo1 : (((swR v (-LD) 0).callee (-8 - 0) (8 - LD) 8).callee
      (-8 - (setupMC (setupWords2 p)).Z.toInt - 8 - 0) (-D1) 8).lo ≤ -8 := by
    show -D1 ≤ -8; omega
  have hhi1 : (0 : Int) ≤ (((swR v (-LD) 0).callee (-8 - 0) (8 - LD) 8).callee
      (-8 - (setupMC (setupWords2 p)).Z.toInt - 8 - 0) (-D1) 8).hi := by
    show (0 : Int) ≤ 8; decide
  have hb := rbR_base hR0 hlo1 hhi1
  have hlo0 : (rbR (((swR v (-LD) 0).callee (-8 - 0) (8 - LD) 8).callee
      (-8 - (setupMC (setupWords2 p)).Z.toInt - 8 - 0) (-D1) 8)).lo ≤ -((FC j d hd).fr.size : Int) := by
    show -D1 + 8 ≤ _; rw [hframe]; omega
  have hhi : (0 : Int) ≤ (rbR (((swR v (-LD) 0).callee (-8 - 0) (8 - LD) 8).callee
      (-8 - (setupMC (setupWords2 p)).Z.toInt - 8 - 0) (-D1) 8)).hi := by
    show (0 : Int) ≤ 8 + 8; decide
  have hfr : fr.env = (⟨(th02 p (meW2 (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs))).term,
      (th02 p (meW2 (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs))).env, none⟩ : Ctl).env := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hct
    rfl
  refine
    { hre := hre
      hR := rbR_ok hR0 hlo1 hhi1
      hR8 := by omega
      hal := by
        have h16v : v.toNat % 16 = 0 := by
          rw [hv, Spike.Lib.X64.Rt.stacksA_lab0]; exact Spike.Lib.X64.Rt.rt_h16 (Ly)
        omega
      hl := by show (-D1 + 8) % 8 = 0; omega
      hh := by show ((8 : Int) + 8) % 8 = 0; decide
      hhi := by show (16 : Int) ≤ 8 + 8; decide
      hFS := rbR_fstable hR0 hlo1 hhi1 hF'
      hFO := fun m hm => stackOff_rbR hR0 hlo1 hhi1
        (Spike.Lib.X64.Rt.stackOff_callee hR1 hb8' (by show (8 - LD) % 8 = 0; omega)
          (by show (8 : Int) % 8 = 0; decide) (by show 8 - LD ≤ _; omega) (by omega)
          (by show _ < (8 : Int); omega) (by omega)
          (Spike.Lib.X64.Rt.stackOff_callee hok htop8 (by show (-LD) % 8 = 0; omega)
            (by show (0 : Int) % 8 = 0; rfl) (by show -LD ≤ _; omega) (by omega)
            (by show _ < (0 : Int); omega) (by decide) (hFF m hm).1.1.2.2 (hFF m hm).1.2)
          (hFF m hm).2)
      hrs := fun d' hd' r k hr => ?_
      hfp := fun s _ => (framesPlaced_setupF h HS hty hct s).imp fun _ hB =>
        framesPlacedInI_mono_lbl (by intro _ _ h'; cases h') hB
      hes := fun _ _ f hf => ?_
      hfs := fun _ => List.cons_ne_nil _ _
      hrd := ?_
      hwn := hwn
      hG0F := fun _ hc => FrOk2.runM hpN hc (FrOk2.step hpN (hct.step []) (hf0_start2 hty _))
      hG0 := fun _ _ h1 h2 => h1.trans h2
      hK := msOfAX_K_abi
      hAW := fun d' hd' _ => ?_
      room := fun d' hd' => ?_
      lim := fun m hm d' hd' => ?_
      htp := rfl
      hun := fun m hm => (hFF m hm).1.1.2.1.2 }
  · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
    exact regionOff_of_rsOf (FC j d hd).hf hlo0 hhi hr
  · rw [List.mem_singleton] at hf
    subst hf
    rw [hfr]
    exact envSmall_C0F hty
  · intro w'
    dsimp only [MSAtL]
    generalize ab2 p _ = ab
    cases ab <;> exact fun hw => hw
  · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
    exact hAW
  · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
    rw [hn]
    exact ⟨lS, fS'' + 8, nS'', hrS, by show -D1 + 8 - 8 ≤ _; omega⟩
  · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
    have hl := limS_setupF h HS hs' hcfg hL0 hLm (by omega) hL1 J hv hd hn
    revert hl
    dsimp only [MSAt, MSAtL]; generalize ab2 p _ = ab; cases ab <;> exact id

/-- **`callLU_ofCxOkH` for `Accepted3a` at a code facts family `Fm`**: at a
landing context `CxOkHF` with its bottom key, its constructs at a reachable
placement at the aborts `AbGLF`: with a memory in its frame condition a base
context (`cxCoreLF_ofCxOkHF`), its plain calls by `callC2R_FL` with the
callees' premises `calleePre3_callLF` and segments from `HF`
(`hcal3_ofSO`, as in `mainSeg3LF_of`), lane stores and buffers by `hlb`,
output calls by `hpr`; without one, each construct's node is empty;
`AbGLF` ends nowhere (`abGLF_seg`). -/
theorem callLU3_ofCxOkHF (hp : Scc.Lower.Accepted3a p = true) (hFW : CallC2FW) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).fr (Int64.ofBitVec ra))
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ w : Spike.Lib.LowerNode.Low2, Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧ (Fm j d hd).na = w.na ∧
        Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs ∧
        (Fm j d hd).fr = frOf (Scc.Lower.X64.lowerAll cfg p).low.ir
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hown : OwnRoomF h Fm) (hrc : CalleeRoomF h Fm) (hlc : CalleeLimF h Fm)
    (hpc : ProCallLF h Fm) (hwc : WCallLF h Fm) (hlb : LaneBufLF h Fm) (hpr : PrintLF h Fm)
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hcfg : CfgNeedOk pcfg = true) (htg : tgOkB OP = true) (J : InvS)
    (HF : FnSpecC3AtLF h Fm (fun _ => True) J (fun _ _ => True)) {L : Lbl} {ls : Lsize}
    (hre : Reach (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) L ls) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hC : CxOkHF h (FCRr) j R F fs fp ra tp G0 Ab) (hB : BotH h ⟨j, R, F, fp, ra, tp, G0⟩ fs)
    (hAW : AllocW2At p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra)
      (fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.X64.PhRec.μ (Ly)) p IsNum (Spike.Lib.X64.PhRec.GOf Ly M0)
        (Spike.Lib.X64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.X64.PhRec.Tk (Ly)) (arOf (Ly).Λ)
        (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (fun _ => True) (Spike.Lib.X64.WriteAb.Ab (Ly).lab)
        lbl lsize s c fs)
      (KT) (Ly).exe (Ly).endPc (rbR R) F ((MSL J L ls) fs) fp ra tp G0 (imms2Me Λ p) (TailAt2 p j)
      (RetLk d.retTy))
    (hra : RAOK ra) :
    CallC2 p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra) (LY0).exe (LY0).endPc (rbR R) F
        (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j)
        (AbGLF h Fm (fun _ => True) J L ls) (RetLk d.retTy) ∧
      LaneC p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra) (LY0).exe (LY0).endPc (rbR R) F
        (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j)
        (AbGLF h Fm (fun _ => True) J L ls) ∧
      NewBufC p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra) (LY0).exe (LY0).endPc (rbR R) F
        (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j)
        (AbGLF h Fm (fun _ => True) J L ls) (RetLk d.retTy) ∧
      PrintCallC p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra) (LY0).exe (LY0).endPc
        (rbR R) F (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j)
        (AbGLF h Fm (fun _ => True) J L ls) ∧
      SegWS (W2L J L ls) (KT) p L (MSL J L ls) (AbGLF h Fm (fun _ => True) J L ls) fun _ _ _ => False := by
  have hpf := Spike.Lib.LowerNode.PFacts.ofAcc3a hp
  have hAbQ := abGLF_seg h Fm hpf.zb hs2 hown J L ls hre (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
  by_cases hm : ∃ m, F m
  case neg =>
    refine ⟨?_, ?_, ?_, ?_, hAbQ⟩ <;>
      (intro _; intros; exact SegWS.empty fun _ _ _ h' => hm ⟨_, at_F h'.1⟩)
  haveI := (LY0).valid
  have hcore := cxCoreLF_ofCxOkHF h hp Fm hlcx hBl hs2 hty hcfg J hre hd hC hB hm hAW
  have hfs : fs ≠ [] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfs', _⟩ := hC
    rw [hfs']
    exact List.cons_ne_nil _ _
  have hcx : CxGMLF h Fm (fun _ => True) J L ls j R F fs fp ra tp G0 (AbGLF h Fm (fun _ => True) J L ls) :=
    ⟨hcore, fun _ _ _ h' => h'⟩
  -- the plain calls' callee segments (as `callC2_ofT3`'s, the callee's context at the bottom)
  have hcal : ∀ (gn : String) (q : CallG) (frm : TermRun.Frame) (F'' : MachineData → Prop),
      FStable (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)) F'' →
      CalleeF2 p L ls (Fm j d hd).fr (rbR R) F (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)
        fp ra (imms2Me Λ p) (TailAt2 p j) q frm F'' →
      (∃ c x a e, G0 c ∧ TailAt2 p j (.let_ x (.call gn [] a []) e) ∧
        c.term = .let_ x (.call gn [] a []) e ∧ CallTo p c q.cE frm) → ArgV L q →
      (∃ pcB zc k, (Fm j d hd).Bl ra pcB zc (Scc.Lower.Names.user gn) k ∧
        q.ra = (pcB + Int64.ofNat zc).toBitVec) →
      CallSite2F p L ls (Fm j d hd).lcx (Fm j d hd).fr (CD ra) ((Fm j d hd).Bl ra)
        G0
        (TailAt2 p j) (_root_.Executable.labels (LY0).exe).label (imms2Me Λ p) (RetLk d.retTy) gn q (rbR R)
        (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8) fp ra frm F'' →
      SegWS (W2L J L ls) (KT) p L (MSL J L ls)
        ((Spike.Lib.X64.At (LY0).exe (LY0).endPc
          (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)) F''
          (calleeN (_root_.Executable.labels (LY0).exe).label gn tp q)).at (frm :: fs))
        (ExitC2B p L (LY0).exe (LY0).endPc
          (rbR (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8))) F''
          q.fp q.ra tp q.cE (frm :: fs) frm.ty (AbGLF h Fm (fun _ => True) J L ls)) := by
    intro gn q frm F'' hF'' hCF hex hav hbl hsite
    obtain ⟨c, x, a, e, hc0, hT, hterm, hct⟩ := id hex
    obtain ⟨x', f', a', e', dg, t', ws', hct', hfd, hev, hcE, hfr⟩ := id hct
    rw [hterm] at hct'
    cases hct'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcl, -⟩ := id hsite
    have hx : (Scc.Frontend.externs p).find? (·.1 == gn) = none := by
      have e1 := hlcx j d hd
      have := hcl.1
      rw [e1] at this
      exact this
    obtain ⟨j', -, hd'⟩ := hpf.ord hd (hT d hd) hx hfd
    have hgn : dg.name = gn := by simpa using List.find?_some hfd
    have hint : dg.retTy = .int := hpf.cint hd (hT d hd) hx hfd
    have hDe : (rbR R).lo = -((Fm j d hd).fr.size : Int) - 8 -
        (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8) := by omega
    have hraP : PosOff OP (_root_.Executable.labels (LY0).exe).label (Int64.ofBitVec q.ra) := by
      obtain ⟨pcB, zcB, kB, hB, hqB⟩ := hbl
      rw [hBl j d hd] at hB
      exact posOff_ra_of_blC2L (Fm j d hd).hp hB hqB
    have hcx' : CxOkS3 (p := p) (lbl := L) (lsize := ls) Fm (CxT3 h Fm (fun _ => True) J L ls) (fun _ _ => True) j'
        (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)) F'' (frm :: fs)
        q.fp q.ra tp (fun c => FrameRunM p (q.cE, frm :: fs) (c, frm :: fs)) (AbGLF h Fm (fun _ => True) J L ls) :=
      CxOkS3.bot ⟨CxGMLF.callF h Fm hpf hlcx hown hrc hlc hd hcx hDe hF'' hCF hex hsite hd' hfd, hraP⟩ trivial
    have hpre := calleePre3_callLF h Fm hpf hlcx hBl hs2 hown htg hd hcx hra hDe hF'' hex hav hbl hsite hd' hfd
      (hpc (fun _ => True) J L ls j d hd R F fs fp ra tp _ _ hcx hra _ hDe gn q frm F'' hF'' hCF hex hav hbl hsite j' dg
        hd' hfd) hcx'
    subst hfr
    exact hcal3_ofSO hgn hint rfl hpre (HF L ls hre j' dg hd')
  obtain ⟨hlane, hbuf⟩ := hlb (fun _ => True) J L ls j d hd R F fs fp ra tp _ _ hcx hra
  exact ⟨CallC2R.ofCons hfs (callC2R_FL h hFW Fm hpf hlcx hBl hown hwc hd hcx hra hcal), hlane, hbuf,
    hpr (fun _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial) J L ls j d hd R F fs fp ra tp _ _ hcx hra, hAbQ⟩

end CallLU3

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.cxCoreLF_ofCxOkHF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.cxCoreLF_ofCxOkHF

/-- info: 'Spike.Lib.LowerX64.callLU3_ofCxOkHF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.callLU3_ofCxOkHF
