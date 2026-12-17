/-
**A tail block's plain calls at the branch-target check with gaps**
(AArch64): the twins of `Spike/Lib/LowerA64/G1Call3L.lean`'s
`calleePre3_callLF` and `callC2_ofT3` at `tgOkB2` (the callee's blocks'
jump targets by `hTg_of_tgOkBT2`).

- `calleePre3_callLF2`, `callC2_ofT3_2`.
-/
import Spike.Lib.LowerA64.G1Call3L
import Spike.Lib.LowerA64.UserTgt2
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
open Spike.Lib.A64.Rt (rS0 arOf)
open Spike.Lib.LowerNode (FrOk2 ZBad compiled2 TailAt2 imms2Me IsNum)
open Spike.Lib.AllocReach (IN Reach)

section Hcal3

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {ms : List TermRun.Frame → MemSide isaLSE2} {exe : _root_.Executable} {prog : List Directive}
  {endPc : Int64} {W : FragS isaLSE2} {K : State → State → Prop}

end Hcal3

section G1Call3L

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
/-- The first TCB. -/
local notation "TP0" => UInt64.ofBitVec (pinA (Ly).lab + 0#64 + 8#64)

set_option hygiene false in
/-- The code facts' return address condition. -/
local notation "RAOK" ra:max => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
  Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)

set_option hygiene false in
/-- The tail blocks' contexts at a family `Fm`, placement `L`, `ls`. -/
local notation "CXT3" => CxOkS3 (p := p) (lbl := L) (lsize := ls) Fm (CxT3 h Fm Dt J L ls) Bot

/-- **A plain callee's premises under a tail block's context**
(`calleePre2_callG2ML` at `FnPre3`): the callee's blocks `KindT`
(`cxBlkT_ofW2`, the tail calls' blocks with them), its prologue's edge
`proEdge3_ofTailInt` (the argument one number, `ArgV`), the limit facts
`limOkLF`; the prologue inside `W2` (`hpro`) and the callee's context
(`hcx'`) premises. -/
theorem calleePre3_callLF2 (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hpf : Spike.Lib.LowerNode.PFacts p)
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).cx (Int64.ofBitVec ra))
    (hpro3 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 (Fm j d hd))
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hown : OwnRoomF h Fm) (htg : tgOkB2 OP = true)
    {Dt : State → Prop} {J : InvS} {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat}
    {Bot : StkKey → List TermRun.Frame → Prop}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop}
    {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isaLSE2}
    (hcx : CxGMLF h Fm Dt J L ls j R F fs fp ra tp G0 Ab) (hra : RAOK ra)
    {D : Int} (hDe : R.lo = -((Fm j d hd).cx.frame : Int) - D)
    {g : String} {q : CallG} {frm : TermRun.Frame} {F' : MachineData → Prop}
    (hF' : FStable (R.callee (-((Fm j d hd).cx.frame : Int)) (-D) 0) F')
    (hex : ∃ c x a e, G0 c ∧ TailAt2 p j (.let_ x (.call g [] a []) e) ∧ c.term = .let_ x (.call g [] a []) e ∧
      CallTo p c q.cE frm)
    (hav : ArgV L q)
    (hbl : ∃ pcB k, (Fm j d hd).Bl ra pcB (Scc.Lower.Names.user g) k ∧ q.ra = (pcB + 4).toBitVec)
    (hsite : CallSite2F p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra)
      ((Fm j d hd).Bl ra) G0 (TailAt2 p j) (_root_.Executable.labels (LY0).exe).label (imms2Me Λ p)
      (RetLk d.retTy) g q R D fp ra frm F')
    {j' : Nat} {dg : Decl} (hd' : (compiled2 p)[j']? = some dg) (hf : p.find? (·.name == g) = some dg)
    (hpro : ProW (fun s c => (W2L J L ls) s c (frm :: fs)) (KT) (LY0).exe (LY0).endPc
      (R.callee (-((Fm j d hd).cx.frame : Int)) (-D) 0) F' ((MSL J L ls) (frm :: fs))
      ((_root_.Executable.labels (LY0).exe).label (Fm j' dg hd').fn) (Int64.ofInt (Fm j' dg hd').cx.frame)
      (Int64.ofNat Scc.IR.Tcb.stackLimit) (proL (Fm j' dg hd').cx) (Fm j' dg hd').ps
      (calleeJSO (R.callee (-((Fm j d hd).cx.frame : Int)) (-D) 0) F' (_root_.Executable.labels (LY0).exe).label
        g tp q))
    (hcx' : CXT3 j' (R.callee (-((Fm j d hd).cx.frame : Int)) (-D) 0) F' (frm :: fs) q.fp q.ra tp
      (fun c => FrameRunM p (q.cE, frm :: fs) (c, frm :: fs)) Ab) :
    FnPre3 (W2L J L ls) (KT) p L ls (MSL J L ls) (CXT3 j') (Fm j' dg hd')
      (R.callee (-((Fm j d hd).cx.frame : Int)) (-D) 0) F' (frm :: fs) q.fp q.ra tp
      (fun c => FrameRunM p (q.cE, frm :: fs) (c, frm :: fs)) Ab (fun s c => (W2L J L ls) s c (frm :: fs))
      (calleeJSO (R.callee (-((Fm j d hd).cx.frame : Int)) (-D) 0) F' (_root_.Executable.labels (LY0).exe).label
        g tp q) q.cE := by
  haveI := (LY0).valid
  have hc' := hcx'.1.1.1.1
  have hc := hcx.1
  obtain ⟨pcB, kB, hB, hqB⟩ := hbl
  rw [hBl j d hd] at hB
  obtain ⟨c, x1, a1, e1, -, hT1, hterm, hct⟩ := hex
  obtain ⟨ws, hcE⟩ := cE_of_callTo hct hterm hf
  obtain ⟨-, -, -, -, -, -, x, a, e, -, -, -, -, -, -, -, -, -, -, -, -, -, hcl, -⟩ := id hsite
  have hx : (Scc.Frontend.externs p).find? (·.1 == g) = none := by
    have e1 := hlcx j d hd
    have := hcl.1
    rw [e1] at this
    exact this
  have hint : dg.argTy = .int := hpf.carg hd (hT1 d hd) hx hf
  have hna : (Fm j' dg hd').na = 1 := by
    obtain ⟨w, -, hlow, hna, -, -⟩ := hs2 j' dg hd'
    have hv := hlow.1
    rw [hint] at hv
    have hv1 : Scc.Obj.valWords .int = some 1 := rfl
    rw [hv1] at hv
    rw [hna]
    exact (Option.some.inj hv).symm
  have hlo' : (R.callee (-((Fm j d hd).cx.frame : Int)) (-D) 0).lo ≤ -((Fm j' dg hd').cx.frame : Int) := by
    have := hown j' dg hd' 256 _ (hc'.room dg hd')
    omega
  have hI := Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (imms2Me Λ p) (rS := rS0 (Ly))
  have hraP : PosOff OP (Ly).lab (Int64.ofBitVec q.ra) :=
    posOff_ra_of_blC2L (Fm j d hd).hp hB (hpro3 j d hd).1 hqB
  have hWs := cxBlkT_ofW2 (rd := IsNum)
    (G := Spike.Lib.A64.PhRec.GOf (Ly) (Spike.Lib.A64.PhRec.m0Of (Ly).Λ OP (OUT).secs))
    (ar := Spike.Lib.A64.Rt.arOf (Ly).Λ)
    (J := Spike.Lib.AllocReach.IN (Spike.Lib.A64.Rt.arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (Dt := Dt)
    (lbl := L) (lsize := ls) (fs := frm :: fs) (fp := q.fp) (ra := q.ra)
    hI (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h)
    hpf.zb (Fm j' dg hd').hf (Fm j' dg hd').h1 (Fm j' dg hd').h16
    hF' hc'.hR hc'.hal hlo' hc'.hhi hc'.hl hc'.hh (Spike.Lib.A64.Rt.rS0_sub (Ly))
    (Spike.Lib.A64.Rt.fitS_of_sub (Ly) (Spike.Lib.A64.Rt.rS0_sub (Ly))) hc'.hFO hc'.hfp hc'.hG0F
    (Cd := CD q.ra) (fun _ _ h => h) hraP
    (hTg_of_tgOkBT2 hI htg (Fm j' dg hd').hf (Fm j' dg hd').h1 (Fm j' dg hd').h16 (fun _ _ h => h))
  refine
    { hcx := hcx'
      hra := raOk_of_blC2L hB hra hqB
      hF := hF'
      hR := hc'.hR
      hal := hc'.hal
      hlo := hlo'
      hhi := hc'.hhi
      hW₀ := fun _ _ h => h
      hG0 := hc'.hG0
      hW := fun c0 hg pc t s lits cs bufs blk hsub hk => hWs.1 c0 hg pc t s lits cs bufs blk hsub (.inl hk)
        fun e => absurd e (List.cons_ne_nil _ _)
      hWp := fun c0 hg pc t s lits cs bufs k blk hsub hk h1 =>
        hWs.2 c0 hg pc t s lits cs bufs k blk hsub (.inl hk) h1 fun e => absurd e (List.cons_ne_nil _ _)
      hWt := fun c0 hg pc f is a s lits cs bufs lw hsub ⟨vs, hn, hl⟩ =>
        hWs.1 c0 hg pc _ s lits cs bufs _ hsub (kindT_tail _ hn hl) fun e => absurd e (List.cons_ne_nil _ _)
      hab := fun c0 hg s c' hAt => hcx.2 s c' (frm :: fs)
        ⟨j', dg, hd', _, F', frm :: fs, q.fp, q.ra, tp, _, hc', .inl ⟨rfl, c0, hg, hAt⟩⟩
      hg0 := .refl _
      hpro := hpro
      hedge := ?_ }
  have henv : (Fm j' dg hd').env = Spike.Lib.LowerShape.env2 dg 1 := by rw [(Fm j' dg hd').henv, hna]
  have hs : Scc.Cert.Code1A64.spills (Fm j' dg hd').cx (Spike.Lib.LowerShape.paramsR dg 1) =
      some (Fm j' dg hd').ps := by
    rw [← hna]; exact (Fm j' dg hd').hsp
  obtain ⟨x0, t0, w0, hxe, hv0, n0, hn0, hlt0⟩ := hav
  have hcE' : q.cE = ⟨dg.body, [(dg.arg, dg.argTy, [w0])], none⟩ := by
    have hxe' := hxe
    rw [hcE] at hxe' ⊢
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hxe'
    obtain ⟨-, -, rfl⟩ := hxe'
    rfl
  refine proEdge3_ofTailInt (Fm j' dg hd') hint henv (Fm j' dg hd').hlits hs hcE' ⟨n0, hn0, hlt0⟩
    (fun σ c' hJ => ?_) ?_
  · obtain ⟨hc1, hfp1, hra1, hx1, htp1⟩ := hJ.1
    refine ⟨hc1, hfp1, hra1, htp1, ?_⟩
    have e2 : (σ.regs.getXReg .X0).toBitVec = q.v := hx1
    rw [e2]
    exact hv0
  · rintro σ c' ⟨hJ, hso, m, hm⟩
    have htpσ : σ.regs.TPIDR_EL0 = TP0 := by rw [hJ.2.2.2.2, hc'.htp]
    have hun : ∀ m, F' m → Mem.loadInt m.dmem (limA (TP0)) 8 = none := by
      have := hc'.hun
      rw [hc'.htp] at this
      exact this
    have hsp : σ.regs.SP.toBitVec = (R.callee (-((Fm j d hd).cx.frame : Int)) (-D) 0).base := by
      have := hso .SP 0 rfl
      rw [show (R.callee (-((Fm j d hd).cx.frame : Int)) (-D) 0).addr 0 =
        (R.callee (-((Fm j d hd).cx.frame : Int)) (-D) 0).base by simp [Region.addr]] at this
      exact this
    have hL := LimRoomA.frame (hc'.lim m hm dg hd') (fun s lo h => hown j' dg hd' s lo h)
    rw [hc'.htp] at hL
    exact limOkLF h J L ls hc'.hre F' (frm :: fs) σ (Fm j' dg hd').cx.frame htpσ hun fun v hv => by
      rw [hsp]; exact limRoom_sub_frame (Fm j' dg hd').h1 (hL v hv)

/-- **The plain calls under a tail block's context** (`bodySpecC3_of`'s
`hcon`, its `CallC2` conjunct; `callC2R_FL` at `CxT3`'s base context, the
callee's context `CxOkS3.callT3`, its premises `calleePre3_callLF2`, its
segment `hcal3_ofSO` from the callees of lower rank, `hIH`, a plain callee
ranking below its caller, `plain3_rank`). -/
theorem callC2_ofT3_2 (hp : Scc.Lower.Accepted3a p = true) (hFW : CallC2FW) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hpf : Spike.Lib.LowerNode.PFacts p)
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).cx (Int64.ofBitVec ra))
    (hpro3 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 (Fm j d hd))
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hown : OwnRoomF h Fm) (hrc : CalleeRoomF h Fm) (hlc : CalleeLimF h Fm) (htg : tgOkB2 OP = true)
    (hpc : ProCallLF h Fm) (hwc : WCallLF h Fm)
    {Dt : State → Prop} {J : InvS} {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat}
    {Bot : StkKey → List TermRun.Frame → Prop}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop}
    {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isaLSE2}
    (hcx : CXT3 j R F fs fp ra tp G0 Ab) (hra : RAOK ra)
    (hIH : ∀ (j' : Nat) (d' : Decl) (hd' : (compiled2 p)[j']? = some d'), rk3 p j' < rk3 p j →
      FnSpecC3 (W2L J L ls) (KT) p L ls (MSL J L ls) (CXT3 j') (Fm j' d' hd')) :
    CallC2 p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD ra) ((Fm j d hd).Bl ra) (LY0).exe
      (LY0).endPc R F (W2L J L ls) (KT) (MSL J L ls) fp ra tp fs G0 (imms2Me Λ p) (TailAt2 p j) Ab
      (RetLk d.retTy) := by
  refine CallC2R.ofCons hcx.1.1.2 (callC2R_FL h hFW Fm hpf hlcx hBl hown hwc hd hcx.1.1.1 hra ?_)
  intro g q frm F' hF' hCF hex hav hbl hsite
  obtain ⟨c, x, a, e, hc0, hT, hterm, hct⟩ := id hex
  obtain ⟨x', f', a', e', dg, t', ws', hct', hfd, hev, hcE, hfr⟩ := id hct
  rw [hterm] at hct'
  cases hct'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcl, -⟩ := id hsite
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
  have hDe : R.lo = -((Fm j d hd).cx.frame : Int) - (-R.lo - ((Fm j d hd).cx.frame : Int)) := by omega
  have hcx' := CxOkS3.callT3 h Fm hpf hlcx hBl hpro3 hown hrc hlc hd hcx hra hDe hF' hCF hex hbl hsite hd' hfd
  have hpre := calleePre3_callLF2 h Fm hpf hlcx hBl hpro3 hs2 hown htg hd hcx.1.1.1 hra hDe hF' hex hav hbl hsite
    hd' hfd
    (hpc Dt J L ls j d hd R F fs fp ra tp G0 Ab hcx.1.1.1 hra _ hDe g q frm F' hF' hCF hex hav hbl hsite j' dg hd'
      hfd) hcx'
  subst hfr
  exact hcal3_ofSO hgn hint rfl hpre (hIH j' dg hd' hlt)

end G1Call3L

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.calleePre3_callLF2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.calleePre3_callLF2

/-- info: 'Spike.Lib.LowerA64.callC2_ofT3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.callC2_ofT3_2
