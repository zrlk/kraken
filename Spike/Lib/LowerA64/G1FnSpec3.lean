/-
**Every tail block's segment at one instance: the statements** (AArch64):
the twin of `Spike/Lib/LowerA64/G1FnSpec.lean` for `Accepted3a`. The only
difference: the code facts are the tail blocks' (`FnCode3`,
`fnCode3OfPMe`, no `hnt`), the base context's facts `CxCore3`
(`Spike/Lib/LowerA64/G1CxTail3.lean`), the records `CxOkS3`
(`Spike/Lib/LowerA64/Stk3.lean`) and the segment `FnSpecC3`.

- `AbG3`, `CxG3M`, `CxG3`, `FnSpecC3At`: `G1Fam`'s `AbGF`, `CxGMF`, `CxGF`,
  `FnSpecC3AtF` at `fnCode3OfPMe`;
- `FnSpecC3Stmt`: `FnSpecC2Stmt`;
- `Room3OwnStmt`, `Room3CalleeStmt`, `Lim3CalleeStmt`, `LimOk3Stmt`,
  `LaneBuf3Stmt`, `Print3Stmt`: the steps' statements.
-/
import Spike.Lib.LowerA64.G1Fam
import Spike.Lib.LowerA64.FnCode3Me
import Spike.Lib.LowerA64.ProgC3

namespace Spike.Lib.LowerA64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem (Marks Range)
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib (Region FrameRunM)
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow
open Spike.Lib.A64.Flow.Ret0 (StackOff limA pinA)
open Spike.Lib.A64.Flow.NewBuf (nbX)
open Spike.Lib.A64.Rt (rS0 arOf)
open Spike.Lib.LowerNode (FrOk2 ZBad compiled2 TailAt2 imms2Me IsNum)
open Spike.Lib.AllocReach (IN)

section G1S3

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates. -/
local notation "LY0" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The output. -/
local notation "OUT" => Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))

set_option hygiene false in
/-- The canonical load's memory of the output. -/
local notation "M0" => Spike.Lib.A64.PhRec.m0Of (Ly).Λ OP (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).secs

set_option hygiene false in
/-- `W2At` at `Closed2AtA`'s instance. -/
local notation "W2S" J:max => W2At h (imms2Me Λ p) p IsNum (rS0 (Ly)) J Dt (fun _ => 0)

set_option hygiene false in
/-- `MSAt` at `Closed2AtA`'s instance (the nodes' abort `ab2`). -/
local notation "MSS" J:max => MSAt h (imms2Me Λ p) p IsNum J (ab2 p (Ly).lab) (fun _ => 0)

set_option hygiene false in
/-- The take's outside moves. -/
local notation "KT" => Spike.Lib.A64.Flow.Ret0.TakeK ((Ly).lab Spike.Lib.A64.Flow.Ret0.StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- The first TCB. -/
local notation "TP0" => UInt64.ofBitVec (pinA (Ly).lab + 0#64 + 8#64)

set_option hygiene false in
/-- The `j`th compiled block's code facts at the theorem's immediates. -/
local notation "FC" j:max d:max hd:max => fnCode3OfPMe hp h Λ j d hd

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)

/-- **The aborts of every base context** (`AbGF` at the tail blocks' code
facts `fnCode3OfPMe`). -/
abbrev AbG3 (hp : Scc.Lower.Accepted3a p = true) (Dt : State → Prop) (J : InvS) : FragS isaLSE2 :=
  AbGF h (fnCode3OfPMe hp h Λ) Dt J

/-- **A base context at any frames** (`CxGMF` at `fnCode3OfPMe`). -/
abbrev CxG3M (hp : Scc.Lower.Accepted3a p = true) (Dt : State → Prop) (J : InvS) (j : Nat) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop)
    (Ab : FragS isaLSE2) : Prop :=
  CxGMF h (fnCode3OfPMe hp h Λ) Dt J j R F fs fp ra tp G0 Ab

/-- **The generic base context** (`CxGF` at `fnCode3OfPMe`). -/
abbrev CxG3 (hp : Scc.Lower.Accepted3a p = true) (Dt : State → Prop) (J : InvS) (j : Nat) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop)
    (Ab : FragS isaLSE2) : Prop :=
  CxGF h (fnCode3OfPMe hp h Λ) Dt J j R F fs fp ra tp G0 Ab

/-- **Every compiled block's segment at one instance** (`FnSpecC3AtF` at
`fnCode3OfPMe`). -/
abbrev FnSpecC3At (hp : Scc.Lower.Accepted3a p = true) (Dt : State → Prop) (J : InvS)
    (Bot : StkKey → List TermRun.Frame → Prop) : Prop :=
  FnSpecC3AtF h (fnCode3OfPMe hp h Λ) Dt J Bot

/-! ## The steps' statements -/

/-- **A compiled block's room covers its frame and the slack** (the
`Accepted2` twin of `ownRoom_of_placeOK`). -/
def Room3OwnStmt (hp : Scc.Lower.Accepted3a p = true) : Prop :=
  ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (s : Nat) (lo : Int),
    NeedRoomA (OUT).place.need (Scc.Lower.Names.user d.name) s lo →
      lo ≤ -(((FC j d hd).cx.frame : Int) + s)

/-- **A plain call's callee room** (the `Accepted2` twin of
`calleeRoom_of_placeOK`, at the deepest callee entry): at a plain call of
`g` (a callee of the block's lowering context) at a point of the `j`th
compiled block's walk, the callee is an earlier compiled block `dg` named
`g`, and the caller's room at `lo` leaves the callee's room at `lo` raised
by the caller's frame (the callee region `R.callee (-frame) (-D) 0` at the
one depth `D = -lo - frame` all of the caller's call sites share,
`callC2_ofF`). -/
def Room3CalleeStmt (hp : Scc.Lower.Accepted3a p = true) : Prop :=
  ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (x g : String) (a : At) (e : Expr) (s : Nat)
    (lo : Int),
    TailAt2 p j (.let_ x (.call g [] a []) e) → Spike.Lib.LowerCall.Callee (FC j d hd).lcx g →
    NeedRoomA (OUT).place.need (Scc.Lower.Names.user d.name) s lo →
    ∃ (j' : Nat) (dg : Decl) (_ : (compiled2 p)[j']? = some dg), j' < j ∧ dg.name = g ∧
      NeedRoomA (OUT).place.need (Scc.Lower.Names.user g) s (lo + ((FC j d hd).cx.frame : Int))

/-- **A plain call's callee limit room** (the `Accepted2` twin of
`calleeLim_of_placeOK`): at the same call, the caller's limit room at `sp`
gives the callee's at its entry `sp'` right below the caller's frame. -/
def Lim3CalleeStmt (hp : Scc.Lower.Accepted3a p = true) : Prop :=
  ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (x g : String) (a : At) (e : Expr)
    (G : Val → Prop) (sp sp' : Nat),
    TailAt2 p j (.let_ x (.call g [] a []) e) → Spike.Lib.LowerCall.Callee (FC j d hd).lcx g →
    sp' + (FC j d hd).cx.frame = sp →
    LimRoomA (OUT).place.need (Scc.Lower.Names.user d.name) G sp →
    LimRoomA (OUT).place.need (Scc.Lower.Names.user g) G sp'

/-- **The prologue's limit facts inside `MSAt`** (the `W2` twin of
`limOk_callee_ofPlaceOK`): at any frames `fs`, a state whose `TPIDR_EL0`
is the first TCB's, a frame condition leaving the TCB's limit word
unmapped, and every limit value at most the new frame's `sp`. -/
def LimOk3Stmt (_hp : Scc.Lower.Accepted3a p = true) : Prop :=
  ∀ (J : InvS) (F : MachineData → Prop) (fs : List TermRun.Frame) (σ : AS) (fsz : Int),
    σ.regs.TPIDR_EL0 = UInt64.ofBitVec (pinA (Ly).lab + 0#64 + 8#64) →
    (∀ m, F m → Mem.loadInt m.dmem (limA (UInt64.ofBitVec (pinA (Ly).lab + 0#64 + 8#64))) 8 = none) →
    (∀ v, ((MSS J) []).G ⟨limA (UInt64.ofBitVec (pinA (Ly).lab + 0#64 + 8#64)), 8⟩ v →
      (v.setWidth 64).toNat ≤ (σ.regs.SP.toBitVec - (Int64.ofInt fsz).toBitVec).toNat) →
    Spike.Lib.A64.Flow.Ret0.LimOk ((MSS J) fs) F (LY0).exe (LY0).endPc
      (tcbA σ.regs (Int64.ofNat Scc.IR.Tcb.stackLimit)) (σ.regs.SP.toBitVec - (Int64.ofInt fsz).toBitVec)

/-- **The lane stores and buffers at a base context** (`bodySpecC2_of`'s
`hcon`, its `LaneC` and `NewBufC` conjuncts, at `CxG3M`). -/
def LaneBuf3Stmt (hp : Scc.Lower.Accepted3a p = true) : Prop :=
  ∀ (Dt : State → Prop) (J : InvS) (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop)
    (Ab : FragS isaLSE2),
    CxG3M h hp Dt J j R F fs fp ra tp G0 Ab →
    Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
      Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat →
    LaneC p (fun _ => none) (fun _ => 0) (FC j d hd).lcx (FC j d hd).cx (CD ra) ((FC j d hd).Bl ra) (LY0).exe
      (LY0).endPc R F (W2S J) (KT) (MSS J) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab ∧
    NewBufC p (fun _ => none) (fun _ => 0) (FC j d hd).lcx (FC j d hd).cx (CD ra) ((FC j d hd).Bl ra) (LY0).exe
      (LY0).endPc R F (W2S J) (KT) (MSS J) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab (RetLk d.retTy)

/-- **The output calls at a base context** (`bodySpecC2_of`'s `hcon`, its
`PrintCallC` conjunct, at `CxG3M`), the write tail `Dt` holding at the
output call's system call. -/
def Print3Stmt (hp : Scc.Lower.Accepted3a p = true) : Prop :=
  ∀ (Dt : State → Prop),
    (∀ (R' : Region) (F' : MachineData → Prop) (Pc Qc : AS → Nat → Ctl → Prop) (σC : AS) s c',
      Spike.Lib.A64.Flow.At (Ly).exe (Ly).endPc R' F'
        (Spike.Lib.A64.Flow.PrintCall.pN (_root_.Executable.labels (Ly).exe).label Pc Qc σC .svc) s c' → Dt s) →
    ∀ (J : InvS) (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop)
    (Ab : FragS isaLSE2),
    CxG3M h hp Dt J j R F fs fp ra tp G0 Ab →
    Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
      Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat →
    PrintCallC p (fun _ => none) (fun _ => 0) (FC j d hd).lcx (FC j d hd).cx (CD ra) ((FC j d hd).Bl ra) (LY0).exe
      (LY0).endPc R F (W2S J) (KT) (MSS J) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab

end G1S3

/-- **The program-wide function segment of an `Accepted3a` program**
(the statement G1.1 proves): at every instance of `Closed2InA` whose
output's user code passes the branch-target check `tgOkB` and whose write
tail `Dt` holds at the output call's system call, every invariant `J` and
bottom keys `Bot`, `FnSpecC3At`. -/
def FnSpecC3Stmt : Prop :=
  ∀ (cfg : Scc.Config) (pcfg : Scc.Cert.PlaceOK.Config) (p : Prog) (Λ : Scc.Sem.Layout)
    (hp : Scc.Lower.Accepted3a p = true),
    CfgNeedOkA pcfg = true →
    ∀ (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true),
    tgOkB (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))) = true →
    ∀ (Dt : State → Prop),
    (∀ (R' : Region) (F' : MachineData → Prop) (Pc Qc : AS → Nat → Ctl → Prop) (σC : AS) s c',
      Spike.Lib.A64.Flow.At (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)).exe
        (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)).endPc R' F'
        (Spike.Lib.A64.Flow.PrintCall.pN (_root_.Executable.labels (Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)).exe).label
          Pc Qc σC .svc) s c' → Dt s) →
    ∀ (J : InvS) (Bot : StkKey → List TermRun.Frame → Prop), FnSpecC3At h hp Dt J Bot

end Spike.Lib.LowerA64
