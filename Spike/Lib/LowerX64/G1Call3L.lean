/-
**Plain calls under a tail block's context at a reachable placement**
(x86-64): the `Accepted3a` twins of `G1CalleePreL`'s callee premises, at
the tail blocks' contexts `CxOkS3 … (CxT3 …) Bot` (`G1Tail3L`).

- `CxOkS3.callT3`: the callee's context with the caller's record pushed;
- `calleePre3_callLF`: the callee's `FnPre3` at the entry invariant
  `calleeJSO`;
- `hcal3_ofSO`: a plain call's callee segment from its `FnSpecC3`;
- `callC2_ofT3`: `CallC2` under a tail block's context.
-/
import Spike.Lib.LowerX64.G1Tail3L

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

section Hcal3

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {ms : List TermRun.Frame → MemSide isa} {exe : _root_.Executable} {cells : List (Directive × Nat)}
  {endPc : Int64} {W : FragS isa} {K : State → State → Prop}

/-- **A plain call's callee segment from its `FnSpecC3`** (`hcal_ofSO` at
`FnPre3`): the callee's premises at the entry invariant `calleeJSO`, the
callee `dg` named `g` returning `int`, the frame's type its; the exits in
`rbR R'`. -/
theorem hcal3_ofSO {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {dg : Decl}
    {CxOk : Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop}
    {c : FnCode3 exe cells endPc RaOk Cd i T dg} {g : String} (hg : dg.name = g) (hint : dg.retTy = .int)
    {q : CallG} {frm : TermRun.Frame} (hty : frm.ty = dg.retTy) {R' : Region} {F' : MachineData → Prop}
    {fs : List TermRun.Frame} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (h : FnPre3 W K p lbl lsize ms CxOk c R' F' (frm :: fs) q.fp q.ra tp G0 Ab (fun s c => W s c (frm :: fs))
      (calleeJSO R' F' (_root_.Executable.labels exe).label g tp q) q.cE)
    (hs : FnSpecC3 W K p lbl lsize ms CxOk c) :
    SegWS W K p lbl ms
      ((Spike.Lib.X64.At exe endPc R' F' (calleeN (_root_.Executable.labels exe).label g tp q)).at (frm :: fs))
      (ExitC2B p lbl exe endPc (rbR R') F' q.fp q.ra tp q.cE (frm :: fs) frm.ty Ab) := by
  have hft : frm.ty = .int := hty.trans hint
  have hseg := (hs R' F' (frm :: fs) q.fp q.ra tp G0 Ab _ _ q.cE h).mono_post
    fun _ _ _ h' => ExitC2SL.toB_int (hint ▸ h')
  rw [hft]
  refine hseg.mono_pre ?_
  rintro s c' fs' ⟨⟨he, hn, hdc, hpc, σ, hA, hF, hJ⟩, rfl⟩
  refine ⟨⟨he, hn, hdc, ?_, σ, hA, hF, hJ, hA.so, _, hF⟩, rfl⟩
  rw [hpc]
  show (_root_.Executable.labels exe).label (Scc.Lower.Names.user g) = _
  rw [c.hfn, hg]

end Hcal3

section G1Call3L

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

/-- **The callee's context at a plain call under a tail block's context**
(`CxOkS3.callFL` at `CxT3`): the caller's record pushed, the callee's base
context `CxGMLF.callF`, its return address the call's return site, a
position off the write abort (`posOff_ra_of_blC2L`). -/
theorem CxOkS3.callT3 (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hpf : Spike.Lib.LowerNode.PFacts p)
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).fr (Int64.ofBitVec ra))
    (hown : OwnRoomF h Fm) (hrc : CalleeRoomF h Fm) (hlc : CalleeLimF h Fm)
    {Dt : State → Prop} {J : InvS} {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat}
    {Bot : StkKey → List TermRun.Frame → Prop}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop}
    {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hcx : CXT3 j R F fs fp ra tp G0 Ab) (hra : RAOK ra)
    {D : Int} (hDe : (rbR R).lo = -((Fm j d hd).fr.size : Int) - 8 - D)
    {g : String} {q : CallG} {frm : TermRun.Frame} {F' : MachineData → Prop}
    (hF' : FStable (calleeR (rbR R) (Fm j d hd).fr.size D) F')
    (hCF : CalleeF2 p L ls (Fm j d hd).fr (rbR R) F D fp ra (imms2Me Λ p) (TailAt2 p j) q frm F')
    (hex : ∃ c x a e, G0 c ∧ TailAt2 p j (.let_ x (.call g [] a []) e) ∧ c.term = .let_ x (.call g [] a []) e ∧
      CallTo p c q.cE frm)
    (hbl : ∃ pcB zc k, (Fm j d hd).Bl ra pcB zc (Scc.Lower.Names.user g) k ∧
      q.ra = (pcB + Int64.ofNat zc).toBitVec)
    (hsite : CallSite2F p L ls (Fm j d hd).lcx (Fm j d hd).fr (CD ra)
      ((Fm j d hd).Bl ra) G0 (TailAt2 p j) (_root_.Executable.labels (LY0).exe).label (imms2Me Λ p)
      (RetLk d.retTy) g q (rbR R) D fp ra frm F')
    {j' : Nat} {dg : Decl} (hd' : (compiled2 p)[j']? = some dg) (hf : p.find? (·.name == g) = some dg) :
    CXT3 j' (calleeR (rbR R) (Fm j d hd).fr.size D) F' (frm :: fs) q.fp q.ra tp
      (fun c => FrameRunM p (q.cE, frm :: fs) (c, frm :: fs)) Ab := by
  have hc := hcx.1.1.1.1
  have hl := hc.hl
  have h16 := (Fm j d hd).h16
  obtain ⟨-, -, -, -, -, -, -, x, a, e, -, -, -, -, -, -, -, -, -, hT, -, -, -, -, -, hcl, -⟩ := id hsite
  have hx : (Scc.Frontend.externs p).find? (·.1 == g) = none := by
    have e1 := hlcx j d hd
    have := hcl.1
    rw [e1] at this
    exact this
  have hint : dg.retTy = .int := hpf.cint hd (hT d hd) hx hf
  have hfty : frm.ty = .int := by
    obtain ⟨c, x1, a1, e1, -, -, hterm, x', f', a', e', d', t', ws', hct, hfd, -, -, hfr⟩ := hex
    subst hfr
    rw [hterm] at hct
    cases hct
    rw [hf] at hfd
    cases hfd
    exact hint
  have hrow := hown j d hd 256 ((rbR R).lo - 8) (hc.room d hd)
  have hD0 : 0 ≤ D := by omega
  have hD8 : D % 8 = 0 := by omega
  have hlo : (rbR R).lo ≤ -((Fm j d hd).fr.size : Int) - 8 - D := by omega
  have hraP : PosOff OP (_root_.Executable.labels (LY0).exe).label (Int64.ofBitVec q.ra) := by
    obtain ⟨pcB, zcB, kB, hB, hqB⟩ := hbl
    rw [hBl j d hd] at hB
    haveI := (LY0).valid
    exact posOff_ra_of_blC2L (Fm j d hd).hp hB hqB
  exact CxOkS3.callSite hd hcx hra hsite hD0 hD8 hlo hF' hCF hbl
    ⟨CxGMLF.callF h Fm hpf hlcx hown hrc hlc hd hcx.1.1.1 hDe hF' hCF hex hsite hd' hf, hraP⟩ rfl rfl rfl
    (fun _ h => h) ⟨dg, hd', hint⟩ hfty

/-- **A plain callee's premises under a tail block's context**
(`calleePre2_callG2ML` at `FnPre3`): the callee's blocks `KindT`
(`cxBlkT_ofW2`, the tail calls' blocks with them), its prologue's edge
`proEdge3_ofTailInt` (the argument one number, `ArgV`), the limit facts
`limOkLF`; the prologue inside `W2` (`hpro`) and the callee's context
(`hcx'`) premises. -/
theorem calleePre3_callLF (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hpf : Spike.Lib.LowerNode.PFacts p)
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
    (hown : OwnRoomF h Fm) (htg : tgOkB OP = true)
    {Dt : State → Prop} {J : InvS} {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat}
    {Bot : StkKey → List TermRun.Frame → Prop}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop}
    {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hcx : CxGMLF h Fm Dt J L ls j R F fs fp ra tp G0 Ab) (hra : RAOK ra)
    {D : Int} (hDe : (rbR R).lo = -((Fm j d hd).fr.size : Int) - 8 - D)
    {g : String} {q : CallG} {frm : TermRun.Frame} {F' : MachineData → Prop}
    (hF' : FStable (calleeR (rbR R) (Fm j d hd).fr.size D) F')
    (hex : ∃ c x a e, G0 c ∧ TailAt2 p j (.let_ x (.call g [] a []) e) ∧ c.term = .let_ x (.call g [] a []) e ∧
      CallTo p c q.cE frm)
    (hav : ArgV L q)
    (hbl : ∃ pcB zc k, (Fm j d hd).Bl ra pcB zc (Scc.Lower.Names.user g) k ∧
      q.ra = (pcB + Int64.ofNat zc).toBitVec)
    (hsite : CallSite2F p L ls (Fm j d hd).lcx (Fm j d hd).fr (CD ra)
      ((Fm j d hd).Bl ra) G0 (TailAt2 p j) (_root_.Executable.labels (LY0).exe).label (imms2Me Λ p)
      (RetLk d.retTy) g q (rbR R) D fp ra frm F')
    {j' : Nat} {dg : Decl} (hd' : (compiled2 p)[j']? = some dg) (hf : p.find? (·.name == g) = some dg)
    (hpro : XProW (fun s c => (W2L J L ls) s c (frm :: fs)) (KT) (LY0).exe (LY0).endPc
      (calleeR (rbR R) (Fm j d hd).fr.size D) F' ((MSL J L ls) (frm :: fs))
      ((_root_.Executable.labels (LY0).exe).label (Fm j' dg hd').fn) (Int64.ofInt (Fm j' dg hd').fr.size)
      (Int64.ofNat Scc.IR.Tcb.stackLimit) (proL (Fm j' dg hd').fr) (Fm j' dg hd').zl (Fm j' dg hd').zf
      (Fm j' dg hd').z1 (Fm j' dg hd').z2 (Fm j' dg hd').zs (Fm j' dg hd').ps
      (calleeJSO (calleeR (rbR R) (Fm j d hd).fr.size D) F' (_root_.Executable.labels (LY0).exe).label
        g tp q))
    (hcx' : CXT3 j' (calleeR (rbR R) (Fm j d hd).fr.size D) F' (frm :: fs) q.fp q.ra tp
      (fun c => FrameRunM p (q.cE, frm :: fs) (c, frm :: fs)) Ab) :
    FnPre3 (W2L J L ls) (KT) p L ls (MSL J L ls) (CXT3 j') (Fm j' dg hd')
      (calleeR (rbR R) (Fm j d hd).fr.size D) F' (frm :: fs) q.fp q.ra tp
      (fun c => FrameRunM p (q.cE, frm :: fs) (c, frm :: fs)) Ab (fun s c => (W2L J L ls) s c (frm :: fs))
      (calleeJSO (calleeR (rbR R) (Fm j d hd).fr.size D) F' (_root_.Executable.labels (LY0).exe).label
        g tp q) q.cE := by
  haveI := (LY0).valid
  have hc' := hcx'.1.1.1.1
  have hc := hcx.1
  have hR := hc.hR
  have hl := hc.hl
  have hhi := hc.hhi
  have h16 := (Fm j d hd).h16
  have h16' := (Fm j' dg hd').h16
  obtain ⟨pcB, zcB, kB, hB, hqB⟩ := hbl
  rw [hBl j d hd] at hB
  obtain ⟨c, x1, a1, e1, -, hT1, hterm, hct⟩ := hex
  obtain ⟨ws, hcE⟩ := cE_of_callTo hct hterm hf
  obtain ⟨-, -, -, -, -, -, -, x, a, e, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcl, -⟩ := id hsite
  have hx : (Scc.Frontend.externs p).find? (·.1 == g) = none := by
    have e1 := hlcx j d hd
    have := hcl.1
    rw [e1] at this
    exact this
  have hint : dg.argTy = .int := hpf.carg hd (hT1 d hd) hx hf
  have hna : (Fm j' dg hd').na = 1 := by
    obtain ⟨w, hlow, hna, -, -⟩ := hs2 j' dg hd'
    have hv := hlow.1
    rw [hint] at hv
    have hv1 : Scc.Obj.valWords .int = some 1 := rfl
    rw [hv1] at hv
    rw [hna]
    exact (Option.some.inj hv).symm
  -- the callee's region and its rebased one
  have hrow := hown j d hd 256 ((rbR R).lo - 8) (hc.room d hd)
  have hD0 : 0 ≤ D := by omega
  have hRc : (calleeR (rbR R) (Fm j d hd).fr.size D).OK := calleeR_ok hR hD0 (by omega) (by omega)
  have hloD : (calleeR (rbR R) (Fm j d hd).fr.size D).lo = -D := by simp only [calleeR, Region.callee]
  have hhiD : (calleeR (rbR R) (Fm j d hd).fr.size D).hi = 8 := by simp only [calleeR, Region.callee]
  have hown' := hown j' dg hd' 256 _ (hc'.room dg hd')
  have hloR : (rbR (calleeR (rbR R) (Fm j d hd).fr.size D)).lo = -D + 8 := by
    simp only [rbR, calleeR, Region.callee]
  rw [hloR] at hown'
  have hb := rbR_base hRc (by omega) (by omega)
  have hal' := hc'.hal
  have hI := Spike.Lib.X64.PhRec.instOk_ofPlaceOK h (imms2Me Λ p) (rS := rS0 (Ly))
  have hraP : PosOff OP (_root_.Executable.labels (LY0).exe).label (Int64.ofBitVec q.ra) :=
    posOff_ra_of_blC2L (Fm j d hd).hp hB hqB
  have hWs := cxBlkT_ofW2 (rd := IsNum)
    (G := Spike.Lib.X64.PhRec.GOf (Ly) (Spike.Lib.X64.PhRec.m0Of (Ly).Λ OP (OUT).secs))
    (ar := Spike.Lib.X64.Rt.arOf (Ly).Λ)
    (J := Spike.Lib.AllocReach.IN (Spike.Lib.X64.Rt.arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (Dt := Dt)
    (lbl := L) (lsize := ls) (fs := frm :: fs) (fp := q.fp) (ra := q.ra)
    hI (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h)
    hpf.zb (Fm j' dg hd').hf (Fm j' dg hd').h1
    hc'.hFS hc'.hR hc'.hR8 (by rw [hloR]; omega) hc'.hhi hc'.hl hc'.hh (Spike.Lib.X64.Rt.rS0_sub (Ly))
    (Spike.Lib.X64.Rt.fitS_of_sub (Ly) (Spike.Lib.X64.Rt.rS0_sub (Ly))) hc'.hFO hc'.hfp hc'.hG0F
    (Cd := CD q.ra) (fun _ _ h => h) hraP
    (hTg_of_tgOkBT htg (fun _ _ h => h) _)
  refine
    { hcx := hcx'
      hra := raOk_of_blC2L hB hra hqB
      hF := hF'
      hR := hRc
      hlo := by rw [hloD]; omega
      hhi := by rw [hhiD]; omega
      hW₀ := fun _ _ h => h
      hG0 := hc'.hG0
      hW := fun c0 hg pc t s lits cs bufs blk hsub hk => hWs.1 c0 hg pc t s lits cs bufs blk hsub (.inl hk)
        fun e => absurd e (List.cons_ne_nil _ _)
      hWp := fun c0 hg pc t s lits cs bufs k blk hsub hk h1 =>
        hWs.2 c0 hg pc t s lits cs bufs k blk hsub (.inl hk) h1 fun e => absurd e (List.cons_ne_nil _ _)
      hWt := fun c0 hg pc f is a s lits cs bufs lw zs hsub hz ⟨ws, hn, hl⟩ =>
        hWs.1 c0 hg pc _ s lits cs bufs _ hsub (kindT_tail hz hn hl) fun e => absurd e (List.cons_ne_nil _ _)
      hab := fun c0 hg s c' hAt => hcx.2 s c' (frm :: fs)
        ⟨j', dg, hd', _, F', frm :: fs, q.fp, q.ra, tp, _, hc', .inl ⟨rfl, c0, hg, hAt⟩⟩
      hg0 := .refl _
      hpro := hpro
      hedge := ?_ }
  have henv : (Fm j' dg hd').env = Spike.Lib.LowerShape.env2 dg 1 := by rw [(Fm j' dg hd').henv, hna]
  obtain ⟨zs, hs⟩ := (Fm j' dg hd').hsp
  rw [hna] at hs
  obtain ⟨x0, t0, w0, hxe, hv0, n0, hn0, hlt0⟩ := hav
  have hcE' : q.cE = ⟨dg.body, [(dg.arg, dg.argTy, [w0])], none⟩ := by
    have hxe' := hxe
    rw [hcE] at hxe' ⊢
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hxe'
    obtain ⟨-, -, rfl⟩ := hxe'
    rfl
  refine proEdge3_ofTailInt (Fm j' dg hd') hint henv (Fm j' dg hd').hlits hs hcE' ⟨n0, hn0, hlt0⟩
    (fun σ c' hJ => ?_) ?_
  · obtain ⟨hc1, hfp1, hra1, hdi1, htp1⟩ := hJ.1
    refine ⟨hc1, hfp1, hra1, htp1, ?_⟩
    have e2 : σ.regs.get64 .rdi = q.v := hdi1
    rw [e2]
    exact hv0
  · rintro σ c' ⟨hJ, hso, m, hm⟩
    have htpσ : σ.regs.fsBase = TP0 := by rw [hJ.2.2.2.2, hc'.htp]
    have hun : ∀ m, F' m → Mem.loadInt m.dmem (limA (TP0)) 8 = none := by
      have := hc'.hun
      rw [hc'.htp] at this
      exact this
    have hsp : σ.regs.rsp.toBitVec = (calleeR (rbR R) (Fm j d hd).fr.size D).base := by
      have := hso .rsp 0 rfl
      simpa [Region.addr, Reg64s.get64] using this
    have hL := LimRoomX.frame (hc'.lim m hm dg hd') (fun s lo h => hown j' dg hd' s lo h)
    rw [hc'.htp] at hL
    refine limOkLF h J L ls hc'.hre F' (frm :: fs) σ (Fm j' dg hd').fr.size htpσ hun fun v hv => ?_
    have hv16 := Spike.Lib.X64.PhRec.g16_ofPlaceOK h (imms2Me Λ p) v (by
      revert hv
      rw [Spike.Lib.X64.Rt.pinA_lab0]
      dsimp only [MSAtL]; generalize ab2 p _ = ab; cases ab <;> exact fun h' => h')
    have hLv := hL v hv
    rw [hsp]
    refine limRoom_sub_frame (Fm j' dg hd').h1 ?_
    omega

/-- **The plain calls under a tail block's context** (`bodySpecC3_of`'s
`hcon`, its `CallC2` conjunct; `callC2R_FL` at `CxT3`'s base context, the
callee's context `CxOkS3.callT3`, its premises `calleePre3_callLF`, its
segment `hcal3_ofSO` from the callees of lower rank, `hIH`, a plain callee
ranking below its caller, `plain3_rank`). -/
theorem callC2_ofT3 (hp : Scc.Lower.Accepted3a p = true) (hFW : CallC2FW) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hpf : Spike.Lib.LowerNode.PFacts p)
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
    (hown : OwnRoomF h Fm) (hrc : CalleeRoomF h Fm) (hlc : CalleeLimF h Fm) (htg : tgOkB OP = true)
    (hpc : ProCallLF h Fm) (hwc : WCallLF h Fm)
    {Dt : State → Prop} {J : InvS} {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat}
    {Bot : StkKey → List TermRun.Frame → Prop}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop}
    {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hcx : CXT3 j R F fs fp ra tp G0 Ab) (hra : RAOK ra)
    (hIH : ∀ (j' : Nat) (d' : Decl) (hd' : (compiled2 p)[j']? = some d'), rk3 p j' < rk3 p j →
      FnSpecC3 (W2L J L ls) (KT) p L ls (MSL J L ls) (CXT3 j') (Fm j' d' hd')) :
    CallC2 p L ls (Fm j d hd).lcx (Fm j d hd).fr (CD ra) ((Fm j d hd).Bl ra) (LY0).exe
      (LY0).endPc (rbR R) F (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab
      (RetLk d.retTy) := by
  refine CallC2R.ofCons hcx.1.1.2 (callC2R_FL h hFW Fm hpf hlcx hBl hown hwc hd hcx.1.1.1 hra ?_)
  intro g q frm F' hF' hCF hex hav hbl hsite
  obtain ⟨c, x, a, e, hc0, hT, hterm, hct⟩ := id hex
  obtain ⟨x', f', a', e', dg, t', ws', hct', hfd, hev, hcE, hfr⟩ := id hct
  rw [hterm] at hct'
  cases hct'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcl, -⟩ := id hsite
  have hx : (Scc.Frontend.externs p).find? (·.1 == g) = none := by
    have e1 := hlcx j d hd
    have := hcl.1
    rw [e1] at this
    exact this
  obtain ⟨j', -, hd'⟩ := hpf.ord hd (hT d hd) hx hfd
  have hgn : dg.name = g := by simpa using List.find?_some hfd
  have hint : dg.retTy = .int := hpf.cint hd (hT d hd) hx hfd
  have hlt : rk3 p j' < rk3 p j := by
    rw [rk3_of hd', rk3_of hd, hgn]
    exact Spike.Lib.LowerNode.plain3_rank hp (List.mem_of_getElem? hd) (hT d hd)
  have hDe : (rbR R).lo = -((Fm j d hd).fr.size : Int) - 8 -
      (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8) := by omega
  have hcx' := CxOkS3.callT3 h Fm hpf hlcx hBl hown hrc hlc hd hcx hra hDe hF' hCF hex hbl hsite hd' hfd
  have hpre := calleePre3_callLF h Fm hpf hlcx hBl hs2 hown htg hd hcx.1.1.1 hra hDe hF' hex hav hbl hsite hd' hfd
    (hpc Dt J L ls j d hd R F fs fp ra tp G0 Ab hcx.1.1.1 hra _ hDe g q frm F' hF' hCF hex hav hbl hsite j' dg hd'
      hfd) hcx'
  subst hfr
  exact hcal3_ofSO hgn hint rfl hpre (hIH j' dg hd' hlt)

end G1Call3L

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.CxOkS3.callT3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.CxOkS3.callT3

/-- info: 'Spike.Lib.LowerX64.calleePre3_callLF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.calleePre3_callLF

/-- info: 'Spike.Lib.LowerX64.hcal3_ofSO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.hcal3_ofSO

/-- info: 'Spike.Lib.LowerX64.callC2_ofT3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.callC2_ofT3
