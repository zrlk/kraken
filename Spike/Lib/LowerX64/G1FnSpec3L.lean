/-
**Every tail block's segment at every reachable placement** (x86-64): the
`Accepted3a` twin of `G1FnSpecOfL`, over a code facts family.

- `FnSpecC3AtLF`: the statement;
- `fnSpecC3AtLF_of`: its proof by rank (`fnSpecC3_allR`).
-/
import Spike.Lib.LowerX64.G1Call3L
import Spike.Lib.LowerX64.G1LaneBufL
import Spike.Lib.LowerX64.G1PrintL

namespace Spike.Lib.LowerX64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Sem (Marks Range)
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Spike.Lib (Region FrameRunM)
open Spike.Lib.Consumer1 Spike.Lib.X64Consumer Spike.Lib.X64ConsumerS Spike.Lib.X64ConsumerA
open Spike.Lib.X64 (FStable AS)
open Spike.Lib.X64.Flow.Ret0 (StackOff limA pinA tpOf)
open Spike.Lib.X64.Flow.NewBuf (nbX)
open Spike.Lib.X64.Rt (rS0 arOf)
open Spike.Lib.LowerNode (FrOk2 ZBad compiled2 TailAt2 imms2Me IsNum)
open Spike.Lib.AllocReach (IN Reach)
open Spike.Lib.X64.Flow (CallTo XProW)

section G1FnSpec3L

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
/-- The output. -/
local notation "OUT" => Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)

set_option hygiene false in
/-- The canonical load's memory of the output. -/
local notation "M0" => Spike.Lib.X64.PhRec.m0Of (Ly).Λ OP
  (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs).secs

set_option hygiene false in
/-- `W2AtL` at `Closed2At`'s instance and the placement `L`, `ls`. -/
local notation "W2L" J:max L:max ls:max => W2AtL h (imms2Me Λ p) p IsNum (rS0 (Ly)) J Dt (fun _ => 0) L ls

set_option hygiene false in
/-- `MSAtL` at `Closed2At`'s instance (the nodes' abort `ab2`) and the
placement `L`, `ls`. -/
local notation "MSL" J:max L:max ls:max => MSAtL h (imms2Me Λ p) p IsNum J (ab2 p (Ly).lab) (fun _ => 0) L ls

set_option hygiene false in
/-- The take's outside moves. -/
local notation "KT" => Spike.Lib.X64.Flow.Ret0.TakeK ((Ly).lab Spike.Lib.X64.Flow.Ret0.StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- The first TCB. -/
local notation "TP0" => tpOf (pinA (Ly).lab + 0#64 + 8#64)

set_option hygiene false in
/-- The code facts' return address condition. -/
local notation "RAOK" ra:max => Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
  Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)

set_option hygiene false in
/-- The tail blocks' contexts with their records. -/
local notation "CXT3" => CxOkS3 (p := p) (lbl := L) (lsize := ls) Fm (CxT3 h Fm Dt J L ls) Bot

/-- **Every tail block's segment at every reachable placement** (the
`Accepted3a` twin of `FnSpecC2AtL`, over a code facts family `Fm`: the
world `W2AtL`, the memory side `MSAtL`, the contexts `CxOkS3 … (CxT3 …)
Bot` at `L`, `ls`). -/
def FnSpecC3AtLF (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (Dt : State → Prop) (J : InvS) (Bot : StkKey → List TermRun.Frame → Prop) : Prop :=
  ∀ (L : WeakMem.AllocLabel → Option Nat) (ls : WeakMem.AllocLabel → Nat),
    Reach (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) L ls →
    ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      FnSpecC3 (W2L J L ls) (KT) p L ls (MSL J L ls) (CXT3 j) (Fm j d hd)

/-- **Every tail block's segment at every reachable placement**
(`fnSpecC3_allR` by rank, `rk3`): each body by `bodySpecC3_of` (its plain
calls `callC2_ofT3` from the blocks of lower rank, lane stores, buffers and
output calls `LaneBufLF`, `PrintLF`; the walk's tail facts from
`tailCallee3`, `tailLk_ofAccepted3a`, `tailLen_ofAccepted3a`), each tail
exit by `htail3_of` at `tailProvLF`. -/
theorem fnSpecC3AtLF_of (hp : Scc.Lower.Accepted3a p = true) (hFW : CallC2FW) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hpf : Spike.Lib.LowerNode.PFacts p)
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).fr (Int64.ofBitVec ra))
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 d (Fm j d hd))
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ w : Spike.Lib.LowerNode.Low2, Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧ (Fm j d hd).na = w.na ∧
        Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs ∧
        (Fm j d hd).fr = frOf (Scc.Lower.X64.lowerAll cfg p).low.ir
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hown : OwnRoomF h Fm) (hrc : CalleeRoomF h Fm) (hlc : CalleeLimF h Fm) (htg : tgOkB OP = true)
    (hpc : ProCallLF h Fm) (hwc : WCallLF h Fm) (hlb : LaneBufLF h Fm) (hpr : PrintLF h Fm)
    {Dt : State → Prop}
    (hDt : ∀ (R' : Region) (F' : MachineData → Prop) (Pc Qc : AS → Nat → Ctl → Prop) (ko : Int) (σC : AS) s c',
      Spike.Lib.X64.At (Ly).exe (Ly).endPc R' F'
        (Spike.Lib.X64.PrintCall.pN (_root_.Executable.labels (Ly).exe).label Pc Qc ko σC .sys) s c' → Dt s)
    (J : InvS) (Bot : StkKey → List TermRun.Frame → Prop)
    (hBot : ∀ (j j' : Nat) (R : Region) (F : MachineData → Prop) (fp ra : BitVec 64) (tp : UInt64)
      (G0 : Ctl → Prop) (fs : List TermRun.Frame),
      Bot ⟨j, R, F, fp, ra, tp, G0⟩ fs → Bot ⟨j', R, F, fp, ra, tp, G0⟩ fs) :
    FnSpecC3AtLF h Fm Dt J Bot := by
  intro L ls _
  obtain ⟨-, hn, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  refine fnSpecC3_allR (P := compiled2 p) (T := fun j => TailAt2 p j) Fm (rk3 p) ?_
    (htail3_of Fm (rk3 p) (tailProvLF h hp Fm hpf hpro hs2 hown htg hBot))
  intro j d hd hIH
  have hdm := List.mem_of_getElem? hd
  obtain ⟨hdp, hdc⟩ := List.mem_filter.1 hdm
  have hdc' : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false := by simpa using hdc
  obtain ⟨hne, hnl⟩ := Spike.Lib.LowerShape.ne_nl3 hp hdp hdc'
  refine bodySpecC3_of (Fm j d hd) ?_ ?_ ?_ fun R F fs fp ra tp G0 Ab hcx hra => ?_
  · intro f is a ts ht
    obtain ⟨j', dg, -, -, hfd, hat, -⟩ := tailCallee3 hp hd ht
    refine ⟨?_, dg, hfd, hat⟩
    obtain ⟨c, hb, -⟩ := Spike.Lib.LowerNode.body3_of_compiled3 hp hdm
    obtain ⟨_, _, _, hb'⟩ := Spike.Lib.LowerNode.body3_tail (ht d hd) hb
    simp only [Scc.Lower.body3, Bool.and_eq_true, List.isEmpty_iff] at hb'
    exact hb'.1.2
  · intro q hq
    rw [hlcx j d hd, (Fm j d hd).hlits] at hq
    exact Spike.Lib.LowerNode.W3.tailLk_ofAccepted3a hp hdm q hq
  · obtain ⟨w, hlow, hna, -, -⟩ := hs2 j d hd
    intro q hq
    rw [(Fm j d hd).henv, hlcx j d hd] at hq
    have hpl : Scc.Obj.valWords d.argTy =
        some ((Spike.Lib.LowerShape.paramsR d (Fm j d hd).na).map Scc.IR.Operand.reg).length := by
      rw [List.length_map, Spike.Lib.LowerShape.paramsR_length, hna]
      exact hlow.1
    exact Spike.Lib.LowerShape.tailLen_ofAccepted3a hp rfl (Spike.Lib.LowerNode.externs_unit hn) hdp hne hnl
      (fun o ho => by simp only [List.mem_map] at ho; obtain ⟨r, -, rfl⟩ := ho; exact ⟨r, rfl⟩) hpl 0 q hq
  · obtain ⟨hlane, hbuf⟩ := hlb Dt J L ls j d hd R F fs fp ra tp G0 Ab hcx.1.1.1 hra
    exact ⟨callC2_ofT3 h hp hFW Fm hpf hlcx hBl hs2 hown hrc hlc htg hpc hwc hd hcx hra hIH, hlane, hbuf,
      hpr Dt hDt J L ls j d hd R F fs fp ra tp G0 Ab hcx.1.1.1 hra⟩

end G1FnSpec3L

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.fnSpecC3AtLF_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.fnSpecC3AtLF_of
