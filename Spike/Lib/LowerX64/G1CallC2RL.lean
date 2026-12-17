/-
**The plain calls at a base context at a reachable placement** (x86-64; the
twin of `Spike/Lib/LowerA64/G1CallC2RL.lean`):
`Spike/Lib/LowerX64/G1CallG2.lean`'s `CallC2R`/`CallC2` at the placement
`L`, `ls`, the callee at the caller's placement.

- `callC2R_ofCxG2MSL`: `CallC2R` at a base context at any frames
  (`CxG2ML`), the callee's records from its base context;
  `callC2R_ofCxG2ML`: the callee's records at the bottom (`main`'s calls);
- `callC2_ofCxG2L`: `CallC2` at a base context with its records.
-/
import Spike.Lib.LowerX64.G1CalleePreL
import Spike.Lib.LowerX64.G1ProCallG2L

namespace Spike.Lib.LowerX64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Spike.Lib (Region FrameRunM)
open Spike.Lib.Consumer1 Spike.Lib.X64Consumer Spike.Lib.X64ConsumerS Spike.Lib.X64ConsumerA
open Spike.Lib.X64 Spike.Lib.X64.Flow
open Scc.Emit.X64 (i64 rel)
open Spike.Lib.X64.Flow.Ret0 (StackOff limA pinA tpOf)
open Spike.Lib.X64.Rt (rS0)
open Spike.Lib.AllocReach (Reach)
open Spike.Lib.LowerNode (FrOk2 ZBad compiled2 TailAt2 imms2Me IsNum SlotRepAt)

section G1CallC2RL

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
/-- The `j`th compiled block's code facts at the theorem's immediates. -/
local notation "FC" j:max d:max hd:max => fnCode2OfPMe hp h Λ j d hd

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)

set_option hygiene false in
/-- The contexts with their records over the base context. -/
local notation "CXS" => CxOkS (p := p) (lbl := L) (lsize := ls) (fnCode2OfPMe hp h Λ)
  (CxG2L h hp Dt J L ls) Bot

set_option hygiene false in
/-- The code facts' return address condition. -/
local notation "RAOK" ra:max => Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
  Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat

/-- **The plain calls at a base context of a code facts family at a
reachable placement** (`callC2R_ofCxG2MSL`'s `CallC2FW` step at a family
`Fm`, over `CxGMLF`; each callee's segment a hypothesis, `hcal`). -/
theorem callC2R_FL (hFW : CallC2FW) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hpf : Spike.Lib.LowerNode.PFacts p)
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).fr (Int64.ofBitVec ra))
    (hown : OwnRoomF h Fm) (hwc : WCallLF h Fm)
    {Dt : State → Prop} {J : InvS} {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop}
    {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hcx : CxGMLF h Fm Dt J L ls j R F fs fp ra tp G0 Ab) (hra : RAOK ra)
    (hcal : ∀ (g : String) (q : CallG) (frm : TermRun.Frame) (F' : MachineData → Prop),
      FStable (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)) F' →
      CalleeF2 p L ls (Fm j d hd).fr (rbR R) F (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)
        fp ra (imms2Me Λ p) (TailAt2 p j) q frm F' →
      (∃ c x a e, G0 c ∧ TailAt2 p j (.let_ x (.call g [] a []) e) ∧ c.term = .let_ x (.call g [] a []) e ∧
        CallTo p c q.cE frm) → ArgV L q →
      (∃ pcB zc k, (Fm j d hd).Bl ra pcB zc (Scc.Lower.Names.user g) k ∧ q.ra = (pcB + Int64.ofNat zc).toBitVec) →
      CallSite2F p L ls (Fm j d hd).lcx (Fm j d hd).fr (CD ra) ((Fm j d hd).Bl ra) G0
        (TailAt2 p j) (_root_.Executable.labels (LY0).exe).label (imms2Me Λ p) (RetLk d.retTy) g q (rbR R)
        (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8) fp ra frm F' →
      SegWS (W2L J L ls) (KT) p L (MSL J L ls)
        ((Spike.Lib.X64.At (LY0).exe (LY0).endPc
          (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)) F'
          (calleeN (_root_.Executable.labels (LY0).exe).label g tp q)).at (frm :: fs))
        (ExitC2B p L (LY0).exe (LY0).endPc
          (rbR (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8))) F' q.fp q.ra
          tp q.cE (frm :: fs) frm.ty Ab)) :
    CallC2R p L ls (Fm j d hd).lcx (Fm j d hd).fr (CD ra) ((Fm j d hd).Bl ra) (LY0).exe
      (LY0).endPc (rbR R) F (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab (RetLk d.retTy)  := by
  have hc := hcx.1
  have hR := hc.hR
  have hl := hc.hl
  have h16 := (Fm j d hd).h16
  have hrow := hown j d hd 256 ((rbR R).lo - 8) (hc.room d hd)
  have he1 := hlcx j d hd
  obtain ⟨hWB, hWR, hWBl, hWC⟩ := hwc Dt J L ls j d hd R F fs fp ra tp G0 Ab hcx hra
  have hI := Spike.Lib.X64.PhRec.instOk_ofPlaceOK h (Scc.Lower.imms2Of p) (rS := rS0 (Ly))
  have hx : ∀ g, Spike.Lib.LowerCall.Callee (Fm j d hd).lcx g →
      (Scc.Frontend.externs p).find? (·.1 == g) = none := by
    intro g hcl
    have := hcl.1
    rw [he1] at this
    exact this
  refine hFW (Fm j d hd).hf (Fm j d hd).h1 (Fm j d hd).h16 (by rw [he1]) hc.hFS hR hc.hal
    (D := -(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8) (by omega) (by omega) (by omega) hc.hhi
    ((Fm j d hd).hCd ra hra) ?_ hc.hG0 hWB hWR hWBl hWC
    (fun x g is a ts e hT hcl => hpf.cnil hd (hT d hd) (hx g hcl)) hcal
  intro pc zc g k hb
  rw [hBl j d hd] at hb
  exact cdOf_blC hI.lays hI.endOk pc zc g k (by rw [hI.labOk]; exact hb.1.1)

/-- **The plain calls at a base context at any frames, the callee's
records given** (`CallC2R` in the rebased region `rbR R`): from `CallC2FW`
at the caller's depth `D = -(rbR R).lo - frame - 8` (at least the room's
slack, `Room2OwnStmt`), under a base context at any frames (`CxG2M`), the
call's blocks inside `W2` (`WCallG2`), each callee's segment from its
`FnSpecC2` at its earlier index (`hIH`) and its context premises
(`calleePre2_callG2M`, its prologue from `ProCallG2`, its base context from
`CxG2M.callG2`, its records from that base context by `hS`) at the entry
invariant `calleeJSO` (`hcal_ofSO`). -/
theorem callC2R_ofCxG2MSL (hFW : CallC2FW) (hp : Scc.Lower.Accepted2 p = true) (hown : Room2OwnStmt h hp)
    (hrc : Room2CalleeStmt h hp) (hlc : Lim2CalleeStmt h hp) (hlok : LimOk2StmtL h hp)
    (htg : tgOkB OP = true) (hpc : ProCallG2L h hp) (hwc : WCallG2L h hp)
    {Dt : State → Prop} {J : InvS} {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat} {Bot : StkKey → List TermRun.Frame → Prop}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop}
    {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hcx : CxG2ML h hp Dt J L ls j R F fs fp ra tp G0 Ab) (hra : RAOK ra)
    (hS : ∀ (D : Int), (rbR R).lo = -((FC j d hd).fr.size : Int) - 8 - D →
      ∀ (g : String) (q : CallG) (frm : TermRun.Frame) (F' : MachineData → Prop),
      FStable (calleeR (rbR R) (FC j d hd).fr.size D) F' →
      CalleeF2 p L ls (FC j d hd).fr (rbR R) F D fp ra (imms2Me Λ p) (TailAt2 p j) q frm F' →
      (∃ c x a e, G0 c ∧ TailAt2 p j (.let_ x (.call g [] a []) e) ∧ c.term = .let_ x (.call g [] a []) e ∧
        CallTo p c q.cE frm) →
      (∃ pcB zc k, (FC j d hd).Bl ra pcB zc (Scc.Lower.Names.user g) k ∧ q.ra = (pcB + Int64.ofNat zc).toBitVec) →
      CallSite2F p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra) G0
        (TailAt2 p j) (_root_.Executable.labels (LY0).exe).label (imms2Me Λ p) (RetLk d.retTy) g q (rbR R) D fp ra
        frm F' →
      ∀ (j' : Nat) (dg : Decl), (compiled2 p)[j']? = some dg → p.find? (·.name == g) = some dg →
      CxG2L h hp Dt J L ls j' (calleeR (rbR R) (FC j d hd).fr.size D) F' (frm :: fs) q.fp q.ra tp
        (fun c => FrameRunM p (q.cE, frm :: fs) (c, frm :: fs)) Ab →
      CXS j' (calleeR (rbR R) (FC j d hd).fr.size D) F' (frm :: fs) q.fp q.ra tp
        (fun c => FrameRunM p (q.cE, frm :: fs) (c, frm :: fs)) Ab)
    (hIH : ∀ g dg, CallIn2 (FC j d hd).lcx d.body g → p.find? (·.name == g) = some dg →
      ∃ j' : Nat, j' < j ∧ ∃ hd' : (compiled2 p)[j']? = some dg,
        FnSpecC2 (W2L J L ls) (KT) p L ls (MSL J L ls) (CXS j') (FC j' dg hd')) :
    CallC2R p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra) (LY0).exe
      (LY0).endPc (rbR R) F (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab (RetLk d.retTy) := by
  have he1 := (fnCode2OfPMe_spec hp h Λ j d hd).1
  have hx : ∀ g, Spike.Lib.LowerCall.Callee (FC j d hd).lcx g →
      (Scc.Frontend.externs p).find? (·.1 == g) = none := by
    intro g hcl
    have := hcl.1
    rw [he1] at this
    exact this
  refine callC2R_FL h hFW (FC2 h hp) (Spike.Lib.LowerNode.PFacts.ofAcc2 hp)
    (fun j d hd => (fnCode2OfPMe_spec hp h Λ j d hd).1) (fun j d hd => (fnCode2OfPMe_spec hp h Λ j d hd).2.1)
    hown (fun Dt J L ls j d hd R F fs fp ra tp G0 Ab hcx hra => hwc Dt J L ls j d hd R F fs fp ra tp G0 Ab
      ((cxGMLF_iff2 h hp).1 hcx) hra) hd ((cxGMLF_iff2 h hp).2 hcx) hra ?_
  intro g q frm F' hF' hCF hex hav hbl hsite
  obtain ⟨c, x, a, e, hc0, hT, hterm, hct⟩ := hex
  obtain ⟨x', f', a', e', dg, t', ws', hct', hfd, hev, hcE, hfr⟩ := hct
  rw [hterm] at hct'
  cases hct'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcl, -⟩ := id hsite
  obtain ⟨j', -, hd', hs⟩ := hIH g dg ⟨x, [], a, [], e, hT d hd, hcl.1⟩ hfd
  have hgn : dg.name = g := by simpa using List.find?_some hfd
  have hint : dg.retTy = .int := Spike.Lib.LowerNode.callee_int hp hd (hT d hd) (hx g hcl) hfd
  have hex : ∃ c x a e, G0 c ∧ TailAt2 p j (.let_ x (.call g [] a []) e) ∧
      c.term = .let_ x (.call g [] a []) e ∧ CallTo p c q.cE frm :=
    ⟨c, x, a, e, hc0, hT, hterm, x, g, a, e, dg, t', ws', hterm, hfd, hev, hcE, hfr⟩
  have hDe : (rbR R).lo = -((FC j d hd).fr.size : Int) - 8 -
      (-(rbR R).lo - ((FC j d hd).fr.size : Int) - 8) := by omega
  have hpre := calleePre2_callG2ML h hp hown hlok htg hd hcx hra hDe hF' hex hav hbl hsite hd' hfd
    (hpc Dt J L ls j d hd R F fs fp ra tp G0 Ab hcx hra _ hDe g q frm F' hF' hCF hex hav hbl hsite j' dg hd' hfd)
    (hS _ hDe g q frm F' hF' hCF hex hbl hsite j' dg hd' hfd
      (CxG2ML.callG2 h hp hown hrc hlc hd hcx hDe hF' hCF hex hsite hd' hfd))
  subst hfr
  exact hcal_ofSO hgn hint rfl hpre hs

/-- **The plain calls at a base context at any frames, the callee's
records at the bottom** (`callC2R_ofCxG2MSL`, the callee's context
`CxOkS.bot`): at bottom keys `Bot` holding at every frame pushed on `fs`
(`main`'s calls at no frames, under a `Bot` admitting the call's frame). -/
theorem callC2R_ofCxG2ML (hFW : CallC2FW) (hp : Scc.Lower.Accepted2 p = true) (hown : Room2OwnStmt h hp)
    (hrc : Room2CalleeStmt h hp) (hlc : Lim2CalleeStmt h hp) (hlok : LimOk2StmtL h hp)
    (htg : tgOkB OP = true) (hpc : ProCallG2L h hp) (hwc : WCallG2L h hp)
    {Dt : State → Prop} {J : InvS} {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat} {Bot : StkKey → List TermRun.Frame → Prop}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop}
    {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hcx : CxG2ML h hp Dt J L ls j R F fs fp ra tp G0 Ab) (hra : RAOK ra)
    (hB : ∀ k f, Bot k (f :: fs))
    (hIH : ∀ g dg, CallIn2 (FC j d hd).lcx d.body g → p.find? (·.name == g) = some dg →
      ∃ j' : Nat, j' < j ∧ ∃ hd' : (compiled2 p)[j']? = some dg,
        FnSpecC2 (W2L J L ls) (KT) p L ls (MSL J L ls) (CXS j') (FC j' dg hd')) :
    CallC2R p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra) (LY0).exe
      (LY0).endPc (rbR R) F (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab (RetLk d.retTy) :=
  callC2R_ofCxG2MSL h hFW hp hown hrc hlc hlok htg hpc hwc hd hcx hra
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => CxOkS.bot hc' (hB _ _)) hIH

/-- **The plain calls at a base context** (`bodySpecC2_of`'s `hcon`, its
`CallC2` conjunct): `callC2R_ofCxG2MSL` at the context's base context, the
callee's records the caller's record pushed (`CxOkS.callG2`), at the
context's suspended frame (`CallC2R.ofCons`). -/
theorem callC2_ofCxG2L (hFW : CallC2FW) (hp : Scc.Lower.Accepted2 p = true) (hown : Room2OwnStmt h hp)
    (hrc : Room2CalleeStmt h hp) (hlc : Lim2CalleeStmt h hp) (hlok : LimOk2StmtL h hp)
    (htg : tgOkB OP = true) (hpc : ProCallG2L h hp) (hwc : WCallG2L h hp)
    {Dt : State → Prop} {J : InvS} {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat} {Bot : StkKey → List TermRun.Frame → Prop}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop}
    {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hcx : CXS j R F fs fp ra tp G0 Ab) (hra : RAOK ra)
    (hIH : ∀ g dg, CallIn2 (FC j d hd).lcx d.body g → p.find? (·.name == g) = some dg →
      ∃ j' : Nat, j' < j ∧ ∃ hd' : (compiled2 p)[j']? = some dg,
        FnSpecC2 (W2L J L ls) (KT) p L ls (MSL J L ls) (CXS j') (FC j' dg hd')) :
    CallC2 p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra) (LY0).exe
      (LY0).endPc (rbR R) F (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab (RetLk d.retTy) :=
  CallC2R.ofCons hcx.1.2 <| callC2R_ofCxG2MSL h hFW hp hown hrc hlc hlok htg hpc hwc hd hcx.1.1 hra
    (fun _ hDe _ _ _ _ hF' hCF hex hbl hsite _ _ hd' hf _ =>
      CxOkS.callG2L h hp hown hrc hlc hd hcx hra hDe hF' hCF hex hbl hsite hd' hf) hIH

end G1CallC2RL

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.callC2R_ofCxG2MSL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.callC2R_ofCxG2MSL

/-- info: 'Spike.Lib.LowerX64.callC2R_ofCxG2ML' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.callC2R_ofCxG2ML

/-- info: 'Spike.Lib.LowerX64.callC2_ofCxG2L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.callC2_ofCxG2L

/-- info: 'Spike.Lib.LowerX64.callC2R_FL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.callC2R_FL
