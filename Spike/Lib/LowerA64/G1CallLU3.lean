/-
**The allocating block's constructs at a landing's extended placement for an
`Accepted3a` program, at a code facts family** (AArch64):
`Spike/Lib/LowerA64/G1CallLU.lean` at a family `Fm` of `FnCode3` code facts,
the landing contexts `CxOkHF` (the setup block's `FnCode2` by
`rodata_noTail3`), the base contexts `CxCoreLF`, the aborts `AbGLF`, the
plain calls as in `mainSeg3LF_of`.

- `cxCoreLF_ofCxOkHF`: `cxCore2L_ofCxOkH` at `Fm`;
- `callLU3_ofCxOkHF`: `callLU_ofCxOkH` at `Fm`.
-/
import Spike.Lib.LowerA64.G1CallLU
import Spike.Lib.LowerA64.G1MainSeg3L
import Spike.Lib.LowerA64.G1AllocL3

namespace Spike.Lib.LowerA64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64 Scc.Cert.WideA64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib (Region FrameRunM)
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow
open Spike.Lib.A64.Flow.Ret0
open Spike.Lib.A64.Rt (setupMC rS0 arOf swFSL rtF)
open Spike.Lib.LowerNode (FrOk2 setupWords2 compiled2 imms2Me TailAt2 IsNum rodata_noTail3)
open Spike.Lib.AllocReach (Reach IN)

section CallLU3

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates. -/
local notation "LY0" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))

set_option hygiene false in
/-- The record's static memory. -/
local notation "M0" => Spike.Lib.A64.PhRec.m0Of (Ly).Λ OP (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).secs

set_option hygiene false in
/-- The first stack's top. -/
local notation "TOP" => stacksA (Ly).lab + 0#64 + 16384#64

set_option hygiene false in
/-- `W2AtL` at `Closed2AtA`'s instance, the write tail `fun _ => True` and the placement `L`, `ls`. -/
local notation "W2L" J:max L:max ls:max => W2AtL h (imms2Me Λ p) p IsNum (rS0 (Ly)) J (fun _ => True) (fun _ => 0) L ls

set_option hygiene false in
/-- `MSAtL` at `Closed2AtA`'s instance and the placement `L`, `ls`. -/
local notation "MSL" J:max L:max ls:max => MSAtL h (imms2Me Λ p) p IsNum J (ab2 p (Ly).lab) (fun _ => 0) L ls

set_option hygiene false in
/-- The take's outside moves. -/
local notation "KT" => TakeK ((Ly).lab StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)

set_option hygiene false in
/-- The code facts' return address condition. -/
local notation "RAOK" ra:max => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
  Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat

set_option hygiene false in
/-- The setup block's `FnCode2` (`rodata_noTail3`). -/
local notation "FCRr" => fun j d hd hn => FnCode3.toC2 (Fm j d hd) (rodata_noTail3 hp hd hn hty)

set_option hygiene false in
/-- The program facts. -/
local notation "HS" => Spike.Lib.LowerNode.SFacts.ofAcc3a hp

/-- **`cxCore2L_ofCxOkH` for `Accepted3a` at a code facts family `Fm`**
(`CxCoreLF` from `CxOkHF` at the setup block's `toC2 ∘ Fm`, at the write
tail `fun _ => True`): `CxOkHF` with its bottom key `BotH`, at a placement
`L`, `ls` reachable from none, given the allocations' `W2` instance there
(`hAW`); the region's facts as `cxCore2_setup`'s, the room from the bottom
key's need row. -/
theorem cxCoreLF_ofCxOkHF (hp : Scc.Lower.Accepted3a p = true) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (_hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (_hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).cx (Int64.ofBitVec ra))
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hcfg : CfgNeedOkA pcfg = true) (J : InvS) {L : Lbl} {ls : Lsize}
    (hre : Reach (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) L ls) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isaLSE2}
    (hC : CxOkHF h (FCRr) j R F fs fp ra tp G0 Ab) (hB : BotH h ⟨j, R, F, fp, ra, tp, G0⟩ fs)
    (hAW : AllocW2At p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra) ((Fm j d hd).Bl ra)
      (fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p IsNum (Spike.Lib.A64.PhRec.GOf Ly M0)
        (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly)) (arOf (Ly).Λ)
        (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (fun _ => True) (Spike.Lib.A64.WriteAb.Ab (Ly).lab)
        lbl lsize s c fs)
      (KT) (Ly).exe (Ly).endPc R F ((MSL J L ls) fs) fp ra tp G0 (imms2Me Λ p) (TailAt2 p j) (RetLk d.retTy)) :
    CxCoreLF h Fm (fun _ => True) J L ls j R F fs fp ra tp G0 := by
  obtain ⟨⟨J'', L'', D1'', fS'', v'', D2, lS, lM, nS'', fM, nM, hB2, hSB2⟩, -⟩ := hB
  obtain ⟨d', hd', LD, D1, fS, nS, v, g, fr, J', hn, hfS, hnS, hL0, hLm, hL8, hD18, hL1, hrow,
    ⟨hR0, hal, hF', hFF, -, -, hct, -⟩, hwn, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hC
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
  obtain ⟨hrS, -, -, hnS2, -⟩ := hB2
  obtain ⟨-, -, hkR, -⟩ := hSB2
  have hD1 : -D1 = -D1'' := congrArg Region.lo hkR
  have hs' : (Scc.Lower.setupOf p).isSome = true := by rw [hty]; rfl
  have hsw := (setupIn_sw_eq h (tail_setup_of_accepted2AF h HS hs') (rtCodeOkS_setupWords2AF h HS hs')).1
  have hZ := setupMC_Z _ hsw
  have hpN := (HS).zb
  obtain ⟨w, fi, -, -, hmem, hcx⟩ := hs2 j d hd
  have hframe : (Fm j d hd).cx.frame = fS := by
    rw [hcx]; exact hrow _ _ hmem rfl (by show Scc.Lower.Names.user d.name = _; rw [hn])
  have hlo0 : -D1 ≤ -((Fm j d hd).cx.frame : Int) := by rw [hframe]; omega
  have hhi : (0 : Int) ≤ 0 := Int.le_refl _
  have hFO0 : ∀ m, F m → StackOff (rS0 (Ly))
      ((swR v (-LD) 0).callee (-(setupMC (setupWords2 p)).Z.toInt) (-D1) 0) m := by
    intro m hm
    obtain ⟨⟨⟨hv, -⟩, hoff⟩, hcc⟩ := hFF m hm
    subst hv
    have hok : (swR (TOP) (-LD) 0).OK := by
      rw [Spike.Lib.A64.Rt.stacksA_lab0]; exact Spike.Lib.A64.Rt.rt_hokD _ hL0 hLm
    have h8 : (swR (TOP) (-LD) 0).base.toNat % 8 = 0 := by
      show (TOP).toNat % 8 = 0
      rw [Spike.Lib.A64.Rt.stacksA_lab0]; have := Spike.Lib.A64.Rt.rt_h16 (Ly); omega
    exact Spike.Lib.A64.Flow.Ret0.Inst.stackOff_callee hok h8 (by show (-LD) % 8 = 0; omega)
      (by show (0 : Int) % 8 = 0; rfl)
      (by show -LD ≤ _; omega) (by omega) (by show _ < (0 : Int); omega) (by omega) hoff hcc
  have hfr : fr.env = (⟨(th02 p (meW2 (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)))).term,
      (th02 p (meW2 (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)))).env, none⟩ : Ctl).env := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hct
    rfl
  refine
    { hre := hre
      hR := hR0
      hal := hal
      hl := by show (-D1) % 8 = 0; omega
      hh := by show (0 : Int) % 8 = 0; rfl
      hhi := hhi
      hFS := hF'
      hFO := hFO0
      hrs := fun d' hd' r k hr => ?_
      hfp := fun s _ => (framesPlaced_setupF h HS hty hct s).imp fun _ hB =>
        framesPlacedInI_mono_lbl (by intro _ _ h'; cases h') hB
      hes := fun _ _ f hf => ?_
      hfs := fun _ => List.cons_ne_nil _ _
      hrd := ?_
      hwn := hwn
      hG0F := fun _ hc => FrOk2.runM hpN hc (FrOk2.step hpN (hct.step []) (hf0_start2A hty _))
      hG0 := fun _ _ h1 h2 => h1.trans h2
      hK := msOfAX_K_abi
      hAW := fun d' hd' _ => ?_
      room := fun d' hd' => ?_
      lim := fun m hm d' hd' => ?_
      htp := rfl
      hun := fun m hm => (hFF m hm).1.1.2 }
  · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
    exact regionOff_of_rsOf (Fm j d hd).hf hlo0 hhi hr
  · rw [List.mem_singleton] at hf
    subst hf
    rw [hfr]
    exact envSmall_C0F hty
  · dsimp only [MSAtL]; generalize ab2 p _ = ab; cases ab <;> exact fun _ h' => h'
  · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
    exact hAW
  · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
    rw [hn]
    exact ⟨lS, fS'', nS'', hrS, by show -D1 ≤ _; omega⟩
  · obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
    have hl := limS_setupF h HS hs' hcfg hL0 hLm (by omega) hL1 J (hFF m hm).1.1.1 hd hn
    revert hl
    dsimp only [MSAt, MSAtL]; generalize ab2 p _ = ab; cases ab <;> exact id

/-- **`callLU_ofCxOkH` for `Accepted3a` at a code facts family `Fm`**: at a
landing context `CxOkHF` with its bottom key, its constructs at a reachable
placement at the aborts `AbGLF`: a base context (`cxCoreLF_ofCxOkHF`), its
plain calls by `callC2R_FL` with the callees' premises `calleePre3_callLF`
and segments from `HF` (`hcal3_ofSO`, as in `mainSeg3LF_of`), lane stores
and buffers by `hlb`, output calls by `hpr`; `AbGLF` ends nowhere
(`abGLF_seg`, the frame indices by `hpro`). -/
theorem callLU3_ofCxOkHF (hp : Scc.Lower.Accepted3a p = true) (hFW : CallC2FW) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).cx (Int64.ofBitVec ra))
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 (Fm j d hd))
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hown : OwnRoomF h Fm) (hrc : CalleeRoomF h Fm) (hlc : CalleeLimF h Fm)
    (hpc : ProCallLF h Fm) (hwc : WCallLF h Fm) (hlb : LaneBufLF h Fm) (hpr : PrintLF h Fm)
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hcfg : CfgNeedOkA pcfg = true) (htg : tgOkB OP = true) (J : InvS)
    (HF : FnSpecC3AtLF h Fm (fun _ => True) J (fun _ _ => True)) {L : Lbl} {ls : Lsize}
    (hre : Reach (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) L ls) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isaLSE2}
    (hC : CxOkHF h (FCRr) j R F fs fp ra tp G0 Ab) (hB : BotH h ⟨j, R, F, fp, ra, tp, G0⟩ fs)
    (hAW : AllocW2At p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra) ((Fm j d hd).Bl ra)
      (fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p IsNum (Spike.Lib.A64.PhRec.GOf Ly M0)
        (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly)) (arOf (Ly).Λ)
        (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (fun _ => True) (Spike.Lib.A64.WriteAb.Ab (Ly).lab)
        lbl lsize s c fs)
      (KT) (Ly).exe (Ly).endPc R F ((MSL J L ls) fs) fp ra tp G0 (imms2Me Λ p) (TailAt2 p j) (RetLk d.retTy))
    (hra : RAOK ra) :
    CallC2 p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra) ((Fm j d hd).Bl ra) (LY0).exe (LY0).endPc R F
        (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j)
        (AbGLF h Fm (fun _ => True) J L ls) (RetLk d.retTy) ∧
      LaneC p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra) ((Fm j d hd).Bl ra) (LY0).exe (LY0).endPc R F
        (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j)
        (AbGLF h Fm (fun _ => True) J L ls) ∧
      NewBufC p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra) ((Fm j d hd).Bl ra) (LY0).exe (LY0).endPc R F
        (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j)
        (AbGLF h Fm (fun _ => True) J L ls) (RetLk d.retTy) ∧
      PrintCallC p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra) ((Fm j d hd).Bl ra) (LY0).exe (LY0).endPc R F
        (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j)
        (AbGLF h Fm (fun _ => True) J L ls) ∧
      SegWS (W2L J L ls) (KT) p L (MSL J L ls) (AbGLF h Fm (fun _ => True) J L ls) fun _ _ _ => False := by
  have hpf := Spike.Lib.LowerNode.PFacts.ofAcc3a hp
  have hAbQ := abGLF_seg h Fm hpf.zb hs2 (fun j d hd => (hpro j d hd).1) hown J L ls hre
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
  haveI := (LY0).valid
  have hcore := cxCoreLF_ofCxOkHF h hp Fm hlcx hBl hs2 hty hcfg J hre hd hC hB hAW
  have hfs : fs ≠ [] := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ := hC
    exact List.cons_ne_nil _ _
  have hcx : CxGMLF h Fm (fun _ => True) J L ls j R F fs fp ra tp G0 (AbGLF h Fm (fun _ => True) J L ls) :=
    ⟨hcore, fun _ _ _ h' => h'⟩
  -- the plain calls' callee segments (as `callC2_ofT3`'s, the callee's context at the bottom)
  have hcal : ∀ (gn : String) (q : CallG) (frm : TermRun.Frame) (F'' : MachineData → Prop),
      FStable (R.callee (-((Fm j d hd).cx.frame : Int)) (-(-R.lo - ((Fm j d hd).cx.frame : Int))) 0) F'' →
      CalleeF2 p L ls (Fm j d hd).cx R F (-R.lo - ((Fm j d hd).cx.frame : Int)) fp ra (imms2Me Λ p) (TailAt2 p j) q frm F'' →
      (∃ c x a e, G0 c ∧ TailAt2 p j (.let_ x (.call gn [] a []) e) ∧
        c.term = .let_ x (.call gn [] a []) e ∧ CallTo p c q.cE frm) → ArgV L q →
      (∃ pcB k, (Fm j d hd).Bl ra pcB (Scc.Lower.Names.user gn) k ∧ q.ra = (pcB + 4).toBitVec) →
      CallSite2F p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra) ((Fm j d hd).Bl ra)
        G0
        (TailAt2 p j) (_root_.Executable.labels (LY0).exe).label (imms2Me Λ p) (RetLk d.retTy) gn q R
        (-R.lo - ((Fm j d hd).cx.frame : Int)) fp ra frm F'' →
      SegWS (W2L J L ls) (KT) p L (MSL J L ls)
        ((Spike.Lib.A64.Flow.At (LY0).exe (LY0).endPc (R.callee (-((Fm j d hd).cx.frame : Int)) (-(-R.lo - ((Fm j d hd).cx.frame : Int))) 0) F''
          (calleeN (_root_.Executable.labels (LY0).exe).label gn tp q)).at (frm :: fs))
        (ExitC2B p L (LY0).exe (LY0).endPc (R.callee (-((Fm j d hd).cx.frame : Int)) (-(-R.lo - ((Fm j d hd).cx.frame : Int))) 0) F''
          q.fp q.ra tp q.cE (frm :: fs) frm.ty (AbGLF h Fm (fun _ => True) J L ls)) := by
    intro gn q frm F'' hF'' hCF hex hav hbl hsite
    obtain ⟨c, x, a, e, hc0, hT, hterm, hct⟩ := id hex
    obtain ⟨x', f', a', e', dg, t', ws', hct', hfd, hev, hcE, hfr⟩ := id hct
    rw [hterm] at hct'
    cases hct'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcl, -⟩ := id hsite
    have hx : (Scc.Frontend.externs p).find? (·.1 == gn) = none := by
      have e1 := hlcx j d hd
      have := hcl.1
      rw [e1] at this
      exact this
    obtain ⟨j', -, hd'⟩ := hpf.ord hd (hT d hd) hx hfd
    have hgn : dg.name = gn := by simpa using List.find?_some hfd
    have hint : dg.retTy = .int := hpf.cint hd (hT d hd) hx hfd
    have hDe : R.lo = -((Fm j d hd).cx.frame : Int) - (-R.lo - ((Fm j d hd).cx.frame : Int)) := by omega
    have hraP : PosOff OP (_root_.Executable.labels (LY0).exe).label (Int64.ofBitVec q.ra) := by
      obtain ⟨pcB, kB, hB, hqB⟩ := hbl
      rw [hBl j d hd] at hB
      exact posOff_ra_of_blC2L (Fm j d hd).hp hB (hpro j d hd).1 hqB
    have hcx' : CxOkS3 (p := p) (lbl := L) (lsize := ls) Fm (CxT3 h Fm (fun _ => True) J L ls) (fun _ _ => True) j'
        (R.callee (-((Fm j d hd).cx.frame : Int)) (-(-R.lo - ((Fm j d hd).cx.frame : Int))) 0) F'' (frm :: fs) q.fp q.ra tp (fun c => FrameRunM p (q.cE, frm :: fs) (c, frm :: fs)) (AbGLF h Fm (fun _ => True) J L ls) :=
      CxOkS3.bot ⟨CxGMLF.callF h Fm hpf hlcx hown hrc hlc hd hcx hDe hF'' hCF hex hsite hd' hfd, hraP⟩ trivial
    have hpre := calleePre3_callLF h Fm hpf hlcx hBl hpro hs2 hown htg hd hcx hra hDe hF'' hex hav hbl hsite hd'
      hfd (hpc (fun _ => True) J L ls j d hd R F fs fp ra tp _ _ hcx hra _ hDe gn q frm F'' hF'' hCF hex hav hbl hsite j'
        dg hd' hfd) hcx'
    subst hfr
    exact hcal3_ofSO hgn hint rfl hpre (HF L ls hre j' dg hd')
  obtain ⟨hlane, hbuf⟩ := hlb (fun _ => True) J L ls j d hd R F fs fp ra tp _ _ hcx hra
  exact ⟨CallC2R.ofCons hfs (callC2R_FL h hFW Fm hpf hlcx hBl hown hwc hd hcx hra hcal), hlane, hbuf,
    hpr (fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) J L ls j d hd R F fs fp ra tp _ _ hcx hra, hAbQ⟩

end CallLU3

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.cxCoreLF_ofCxOkHF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.cxCoreLF_ofCxOkHF

/-- info: 'Spike.Lib.LowerA64.callLU3_ofCxOkHF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.callLU3_ofCxOkHF
