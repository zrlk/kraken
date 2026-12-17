/-
**The setup block's start for an `Accepted3a` program** (AArch64): the
`Accepted3a` twin of `in2AW_of_setupG1` (`Spike/Lib/LowerA64/G1Closed2.lean`)
at a code facts family `Fm`. The setup frame's contexts are the tail
blocks' `CxT3` at the start's placement (`CxGLF` there and the return
address off the write abort), so the setup block's `FnSpecC2` comes from
`FnSpecC3AtLF` (its walk has no tail call, `rodata_noTail3`; the blocks'
write premises by `cxBlkT_ofW2`).

- `hUBVFA_ofMainLU`: `HUBVFA` at the write tail `fun _ => True` from `MainLUStmt`;
- `fnSpecC2_ofT3None`: a block without tail calls' `FnSpecC2` from its
  `FnSpecC3` at `CxT3` at the start's placement;
- `openSGF3_of`: `OpenSGF` at `CxT3` from the blocks' `FnSpecC3`;
- `in2AW3_of_setup`: `In2AW` for an `Accepted3a` program with a setup block.
-/
import Spike.Lib.LowerA64.G1SetupOpen
import Spike.Lib.LowerA64.G1H1L3
import Spike.Lib.LowerA64.G1AllocOpen3
import Spike.Lib.LowerA64.G1H1Stmt
import Spike.Lib.LowerA64.H0InAssembledBVBAF
import Spike.Lib.LowerA64.CodeR3
import Spike.Lib.LowerA64.MainRetPos
import Spike.Lib.LowerA64.SetupTailOfA
import Spike.Lib.LowerA64.ProW2
import Spike.Test.A64Hello1ClosedBVBF
import Spike.Test.A64Hello1HUF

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
open Spike.Lib.A64.Rt (swFSL rS0 rtF setupMC arOf)
open Spike.Lib.LowerNode (setupWords2 compiled2 TailAt2 imms2Me)
open Spike.Lib.AllocReach (Reach IN)

section Assembled

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates. -/
local notation "LY0" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The allocator's arena of the output. -/
local notation "Ar" => Spike.Lib.A64.Rt.arOf (lay2 Λ p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))

set_option hygiene false in
/-- The canonical load's memory of the output. -/
local notation "M0" => Spike.Lib.A64.PhRec.m0Of (Ly).Λ OP (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).secs

set_option hygiene false in
/-- The program's start control (`S0A`'s). -/
local notation "C0" => (⟨(th02 p (meW2 (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)))).term,
  (th02 p (meW2 (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)))).env, none⟩ : Ctl)

set_option hygiene false in
/-- `W2At` at `Closed2AtA`'s instance. -/
local notation "W2S" J:max => W2At h (imms2Me Λ p) p Spike.Lib.LowerNode.IsNum (rS0 (Ly)) J Dt (fun _ => 0)

set_option hygiene false in
/-- `MSAt` at `Closed2AtA`'s instance (the nodes' abort `ab2`). -/
local notation "MSS" J:max =>
  MSAt h (imms2Me Λ p) p Spike.Lib.LowerNode.IsNum J (ab2 p (Ly).lab) (fun _ => 0)

set_option hygiene false in
/-- The take's outside moves. -/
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
/-- The switch region's frame condition with `WordsNone`, below the top `v`
(`A64Hello1ClosedBVBF`'s). -/
local notation "FS" v:max => fun m => Spike.Lib.DmemPriv.WordsNone (Ly).Λ (MachineData.dmem m) ∧
  swFSL L (rS0 (Ly)) (TOP) (limA (TP0)) v m

set_option hygiene false in
/-- The stack records' bottom keys at the setup frame (`SetupBot` at `FS`
with `WordsNone`). -/
local notation "SB" J:max v:max D1:max fS:max => fun k fs =>
  SetupBot p (Ly).lab ((MSS J) []) (Ly).exe (Ly).endPc (swR v (-L) 0) (FS v)
    (setupMC (setupWords2 p)) D1 (Int64.ofInt fS) ⟨TOP, TP0, C0⟩ (X0) k fs

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)

set_option hygiene false in
/-- The tail blocks' contexts with their records at the start's placement. -/
local notation "CXN" J:max Bot:max j:max => CxOkS3 (p := p) (lbl := fun _ => none) (lsize := fun _ => 0) Fm
  (CxT3 h Fm Dt J (fun _ => none) (fun _ => 0)) Bot j

set_option hygiene false in
/-- The setup block's `FnCode2` (`rodata_noTail3`). -/
local notation "FCRr" => fun j d hd hn => FnCode3.toC2 (Fm j d hd) (Spike.Lib.LowerNode.rodata_noTail3 hp hd hn hty)

set_option hygiene false in
/-- The `Accepted3a` program's source facts. -/
local notation "HS" => Spike.Lib.LowerNode.SFacts.ofAcc3a hp

/-- **`HUBVFA` from `main`'s call at every reachable placement**
(`MainLUStmt` at the empty placement `Reach.base`): off the first stack's
top no state is in the frame condition. -/
theorem hUBVFA_ofMainLU {ty : Ty} (E : Entry)
    (El : Lbl → Lsize → WeakMem.AllocLabel → Nat → Nat → FragS isaLSE2) (HM : MainLUStmt h ty) :
    HUBVFA h ty E El (fun _ => True) := by
  intro L D1 D2 lS lM fS nS fM nM hB J _ v
  refine (Classical.em (v = TOP)).elim (fun hv => ?pos) (fun hv => ?neg)
  case neg =>
    intro F' _ _ _ hFF _ _ _
    refine ⟨fun _ _ _ => False, fun s c fs hP => ?_, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
    obtain ⟨⟨-, -, -, -, σ, -, hF, -⟩, -⟩ := hP
    exact hv (hFF _ hF).1.2.1.1
  subst hv
  exact HM J (fun _ => none) (fun _ => 0) .base L D1 D2 lS lM fS nS fM nM hB

/-- **A block without tail calls' `FnSpecC2` from its `FnSpecC3`** at the
contexts `CxT3` at the start's placement: `FnPre3` at the write premise
`W2` at the frames (`cxBlkT_ofW2` at the context's `CxCoreLF`, the return
address off the write abort, some frame suspended), the prologue's by
`ProW.imp`. -/
theorem fnSpecC2_ofT3None (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d)
    (H : Spike.Lib.LowerNode.SFacts p) (htg : tgOkB OP = true) {Dt : State → Prop} {J : InvS}
    {Bot : StkKey → List TermRun.Frame → Prop} {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d)
    (hnt : ∀ f is a ts, ¬ TailAt2 p j (.tail f is a ts))
    (HF : FnSpecC3 (W2S J) (KT) p (fun _ => none) (fun _ => 0) (MSS J) (CXN J Bot j) (Fm j d hd)) :
    FnSpecC2 (W2S J) (KT) p (fun _ => none) (fun _ => 0) (MSS J) (CXN J Bot j)
      (FnCode3.toC2 (Fm j d hd) hnt) := by
  intro R F fs fp ra tp G0 Ab W₀ JE c0 hcx hra hF hR hal hlo hhi hW₀ hG0 _ _ hab hg0 hpro hedge
  have hc := hcx.1.1.1.1
  have hne := hcx.1.1.2
  have hI := Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (imms2Me Λ p) (rS := rS0 (Ly))
  have hWs := cxBlkT_ofW2 (rd := Spike.Lib.LowerNode.IsNum) (G := Spike.Lib.A64.PhRec.GOf (Ly) M0)
    (ar := arOf (Ly).Λ) (J := Spike.Lib.AllocReach.IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (Dt := Dt)
    (lbl := fun _ => none) (lsize := fun _ => 0) (fs := fs) (fp := fp) (ra := ra)
    hI (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h) H.zb (Fm j d hd).hf (Fm j d hd).h1 (Fm j d hd).h16
    hc.hFS hc.hR hc.hal hlo hc.hhi hc.hl hc.hh (Spike.Lib.A64.Rt.rS0_sub (Ly))
    (Spike.Lib.A64.Rt.fitS_of_sub (Ly) (Spike.Lib.A64.Rt.rS0_sub (Ly))) hc.hFO hc.hfp hc.hG0F
    (Cd := CD ra) (fun _ _ h => h) hcx.1.2
    (hTg_of_tgOkBT htg (Fm j d hd).hf (Fm j d hd).h1 (Fm j d hd).h16 (fun _ _ h => h) _)
  exact HF R F fs fp ra tp G0 Ab _ JE c0
    { hcx := hcx
      hra := hra
      hF := hF
      hR := hR
      hal := hal
      hlo := hlo
      hhi := hhi
      hW₀ := fun _ _ h => h
      hG0 := hG0
      hW := fun c0 hg pc t s lits cs bufs blk hsub hk =>
        hWs.1 c0 hg pc t s lits cs bufs blk hsub (.inl hk) fun e => absurd e hne
      hWp := fun c0 hg pc t s lits cs bufs k blk hsub hk h1 =>
        hWs.2 c0 hg pc t s lits cs bufs k blk hsub (.inl hk) h1 fun e => absurd e hne
      hWt := fun c0 hg pc f is a s lits cs bufs lw hsub ⟨vs, hn, hl⟩ =>
        hWs.1 c0 hg pc _ s lits cs bufs _ hsub (kindT_tail _ hn hl) fun e => absurd e hne
      hab := hab
      hg0 := hg0
      hpro := Spike.Lib.LowerA64.ProW.imp hpro ProW.triv fun s c h _ => hW₀ s c h
      hedge := hedge }

/-- **`OpenSGF` at a code facts family `Fm` at the contexts `CxT3`** (the
twin of `openSGF_of`): the setup function's segment by
`fnSpecC2_ofT3None` from the blocks' `FnSpecC3` at the start's placement
(`HF`, at bottom keys blind to the block); the setup frame's context
`CxCoreLF` at the start's placement from `cxCore3_setupF`, its return
address `scc_rt_main`'s marshalling block (`e0 + 4` is `sp0`), its aborts
`AbGLF` ending nowhere (`abGLF_seg`). -/
theorem openSGF3_of (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d)
    (H : Spike.Lib.LowerNode.SFacts p)
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 (Fm j d hd))
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty) (hcfg : CfgNeedOkA pcfg = true)
    (hTgB : tgOkB OP = true) (hRo : OwnRoomF h Fm) {E : Entry}
    {El : Lbl → Lsize → WeakMem.AllocLabel → Nat → Nat → FragS isaLSE2} {Dt : State → Prop}
    (HF : ∀ (J : InvS) (Bot : StkKey → List TermRun.Frame → Prop),
      (∀ (j j' : Nat) (R : Region) (F : MachineData → Prop) (fp ra : BitVec 64) (tp : UInt64)
        (G0 : Ctl → Prop) (fs : List TermRun.Frame),
        Bot ⟨j, R, F, fp, ra, tp, G0⟩ fs → Bot ⟨j', R, F, fp, ra, tp, G0⟩ fs) →
      ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
        FnSpecC3 (W2S J) (KT) p (fun _ => none) (fun _ => 0) (MSS J) (CXN J Bot j) (Fm j d hd))
    (HA : OpenAWFF h Fm E El Dt)
    (hDtO : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (A64.Abort.N (Ly).lab A64.Abort.overflow c .svc) s c' → Dt s)
    (hDtW : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (A64.Abort.N (Ly).lab A64.Abort.write c .svc) s c' → Dt s)
    (hDtH : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (A64.Abort.N (Ly).lab A64.Abort.heap c .svc) s c' → Dt s) :
    OpenSGF h E El Dt := by
  intro L D1 D2 lS lM fS nS fM nM hB J hJ v j d hd hn
  refine ⟨FnCode3.toC2 (Fm j d hd) (H.rodataNoTail hty hd hn), CXN J (SB J v D1 fS) j,
    { hpro := hpro j d hd, hs2 := hs2 j d hd
      hs := fnSpecC2_ofT3None h Fm H hTgB hd _ (HF J _ (fun _ _ _ _ _ _ _ _ _ h' => h') j d hd)
      hcx := ?_, hTg := ?_ }⟩
  · intro F' g fr hP hSB
    have hC := cxCore3_setupF h Fm H hs2 hty hcfg hB J v hd hn hP
      (HA L D1 D2 lS lM fS nS fM nM hB J hJ v j d hd hn F' g fr hP hSB)
    have hCL := ({ hC with hre := .base } :
      CxCoreLF h Fm Dt J (fun _ => none) (fun _ => 0) j _ F' [fr] g.fp g.ra _ _)
    have hraP : PosOff OP (_root_.Executable.labels (LY0).exe).label (Int64.ofBitVec g.ra) := by
      obtain ⟨-, -, -, -, hra, -⟩ := hP
      have hs' : (Scc.Lower.setupOf p).isSome = true := by rw [hty]; rfl
      have hin := Spike.Lib.A64.Rt.mainSIn_of_okS (rtCodeOkS_setupWords2AF h H hs')
      simp only [Spike.Lib.A64.Rt.mainSIn, Bool.and_eq_true] at hin
      have hg := Scc.Cert.Rt.A64.label_labelGap (LY0).lays hin.1.1.1.2
      have h0 := posOff_of_blockAt (lab := (_root_.Executable.labels (LY0).exe).label) hin.1.1.2
        (by simp only [setupMC]; decide) (i := 0) (by simp [Spike.Lib.A64.Rt.marshal]; omega)
      rw [Nat.add_zero, ofNat4_zero] at h0
      have h4 : Int64.ofNat (4 * 1) = 4 := rfl
      rw [h4] at hg
      rw [hra, Int64.ofBitVec_toBitVec]
      rw [hg] at h0
      exact h0
    exact ⟨AbGLF h Fm Dt J (fun _ => none) (fun _ => 0),
      CxOkS3.bot ⟨⟨⟨hCL, fun _ _ _ h' => h'⟩, List.cons_ne_nil _ _⟩, hraP⟩ hSB,
      fun _ _ _ hA => ⟨j, d, hd, _, F', [fr], g.fp, g.ra, _, _, hCL, .inl hA⟩,
      abGLF_seg h Fm H.zb hs2 (fun j d hd => (hpro j d hd).1) hRo J _ _ .base hDtO hDtW hDtH⟩
  · exact hTg_of_tgOkB hTgB (Fm j d hd).hf (Fm j d hd).h1 (Fm j d hd).h16 (fun _ _ h' => h') (Ly).lab

/-- **`In2AW` for an `Accepted3a` program with a setup block** (the twin of
`in2AW_of_setupG1` at a code facts family `Fm`): `h0InA_setup_assembledBVBFF`
with the setup call from `openSGF3_of` (the blocks' `FnSpecC3` by
`fnSpecC3AtLF_of` at the start's placement, the allocations' `W2` by
`openAWFF_of`) and `main`'s call from `hUBVFA_ofMainLU`; the landings by
`h1InW3_ofSetupL`. -/
theorem in2AW3_of_setup (hp : Scc.Lower.Accepted3a p = true) (hFW : CallC2FW) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d)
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
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty) (hcfg : CfgNeedOkA pcfg = true)
    (hobj : Scc.Obj.nShift cfg.layout.obj < 22) (htg : tgOkB OP = true) {E : Entry} (hE : E.Ok (lay2 Λ p))
    (HM : MainLUStmt h ty) : In2AW h E := by
  have HF := fun (J : InvS) (Bot : StkKey → List TermRun.Frame → Prop) hBot =>
    fnSpecC3AtLF_of h hp hFW Fm (Spike.Lib.LowerNode.PFacts.ofAcc3a hp) hlcx hBl hpro hs2 hown hrc hlc htg
      hpc hwc hlb hpr (Dt := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) J Bot hBot
  exact ⟨ElGF h Fm (FCRr), fun _ => True,
    h0InA_setup_assembledBVBFF h (codeR3_ofAcc3a hp h) (HS) hty hcfg hE
      (hSBVFA_ofOpenSGF h (HS) hty (openSGF3_of h Fm (HS) hs2 hpro hty hcfg htg hown
        (fun J Bot hBot => HF J Bot hBot (fun _ => none) (fun _ => 0) .base)
        (openAWFF_of h hp Fm hlcx hBl hs2 hty hobj E)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)))
      (hUBVFA_ofMainLU h E _ HM),
    h1InW3_ofSetupL h hp hFW Fm hlcx hBl hpro hs2 hown hrc hlc hpc hwc hlb hpr hty hcfg hobj htg
      (fun J => HF J (fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)) HM E⟩

end Assembled

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.hUBVFA_ofMainLU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.hUBVFA_ofMainLU

/-- info: 'Spike.Lib.LowerA64.fnSpecC2_ofT3None' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.fnSpecC2_ofT3None

/-- info: 'Spike.Lib.LowerA64.openSGF3_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.openSGF3_of

/-- info: 'Spike.Lib.LowerA64.in2AW3_of_setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.in2AW3_of_setup
