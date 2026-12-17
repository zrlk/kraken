/-
**`main`'s segment at every reachable placement for an `Accepted3a`
program** (AArch64): the `Accepted3a` twin of `MainSeg2L`/`mainSeg2L_of`
(`Spike/Lib/LowerA64/G1MainSegL.lean`), over a code facts family `Fm`.
`main`'s walk has no tail call (`main_noTail3`), so its code facts are a
`FnCode2` (`FnCode3.toC2`).

At `main`'s frame (`cxGMLF_main`) the aborts' fragment is `AbGLF`. The
plain calls are `callC2R_FL` and `callC2H_FL`: the callee's premises are
`calleePre3_callLF` at the bottom keys `fun _ _ => True`, and the callee's
segment comes from `FnSpecC3AtLF` (`hcal3_ofSO`). The lane stores, buffers
and output calls are `LaneBufLF`, `PrintLF` and `PrintHLF`. `CalleePre2R`
is built as in `calleePre2R_main`.

- `MainSeg3LF`: the statement;
- `mainSeg3LF_of`: its proof from `FnSpecC3AtLF`.
-/
import Spike.Lib.LowerA64.G1FnSpec3L
import Spike.Lib.LowerA64.G1MainSegL
import Spike.Lib.LowerA64.G1MainCx
import Spike.Lib.LowerA64.G1PrintHL
import Spike.Lib.LowerA64.G1CallC2HL
import Spike.Lib.LowerA64.G1AbG2L
import Spike.Lib.Src.MainNoBuf3

namespace Spike.Lib.LowerA64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem (Marks Range)
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib (Region FrameRunM)
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow
open Spike.Lib.A64.Flow.Ret0 (StackOff limA pinA WcG)
open Spike.Lib.A64.Rt (rS0 arOf)
open Spike.Lib.LowerNode (FrOk2 ZBad compiled2 TailAt2 imms2Me IsNum)
open Spike.Lib.AllocReach (IN Reach)

section G1MainSeg3L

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
/-- `main`'s code facts (its walk has no tail call). -/
local notation "FC" => FnCode3.toC2 (Fm j d hd) (Spike.Lib.LowerNode.main_noTail3 hp hd hn)

set_option hygiene false in
/-- The ghosts at `main`'s frame. -/
local notation "GM" cP:max => fun c => FrameRunM p (cP, []) (c, [])

set_option linter.unusedVariables false in
/-- **`main`'s segment at its callee frames at every reachable placement**
(`MainSeg2L`'s statement for an `Accepted3a` program, at `main`'s code
facts `FnCode3.toC2 (Fm j d hd) _` of a code facts family `Fm`). -/
def MainSeg3LF (hp : Scc.Lower.Accepted3a p = true) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (Dt : State → Prop) (J : InvS) : Prop :=
  ∀ (L : WeakMem.AllocLabel → Option Nat) (ls : WeakMem.AllocLabel → Nat),
    Reach (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) L ls →
  ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hn : d.name = "main"),
    ∀ (R : Region) (F' : MachineData → Prop) (g : WcG) (cP : Ctl), MainCx2L h L ls R F' g.ra g.tp →
    FrOk2 cP [] →
    ∃ Ab : FragS isaLSE2,
      CalleePre2R (W2L J L ls) (KT) p L ls (MSL J L ls) (fun _ _ _ _ _ _ _ _ => True) (FC)
        (rS0 (Ly)) R F' [] g.fp g.ra g.tp (GM cP) Ab cP ∧
      CallC2R p L ls (FC).lcx (FC).cx (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        R F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab
        (RetLk d.retTy) ∧
      LaneC p L ls (FC).lcx (FC).cx (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        R F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab ∧
      NewBufC p L ls (FC).lcx (FC).cx (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        R F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab
        (RetLk d.retTy) ∧
      PrintCallC p L ls (FC).lcx (FC).cx (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        R F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab ∧
      CallC2H p L ls (FC).lcx (FC).cx (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        R F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab
        (RetLk d.retTy) ∧
      PrintCallCH p L ls (FC).lcx (FC).cx (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        R F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab ∧
      SegWS (W2L J L ls) (KT) p L (MSL J L ls) Ab (fun _ _ _ => False)

/-- **`main`'s segment at every reachable placement for an `Accepted3a`
program** (`mainSeg2L_of`'s proof at a code facts family `Fm`): `main`'s
base context `cxGMLF_main` (`main` allocates no buffer,
`main_noNewBufT3`); the plain calls `callC2R_FL`/`callC2H_FL` with the
callee's context at the bottom (`CxOkS3.bot`), premises
`calleePre3_callLF` and segment `hcal3_ofSO` from `FnSpecC3AtLF`; the lane
stores, buffers and output calls `LaneBufLF`, `PrintLF`, `PrintHLF`; the
aborts' segment `abGLF_seg`; `CalleePre2R` as `calleePre2R_main`'s. The
frame indices (`hpro`, `ProOK3`'s first conjunct) give the return sites
and the aborts. -/
theorem mainSeg3LF_of (hp : Scc.Lower.Accepted3a p = true) (hFW : CallC2FW)
    (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hpf : Spike.Lib.LowerNode.PFacts p)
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
    (hown : OwnRoomF h Fm) (hrc : CalleeRoomF h Fm) (hlc : CalleeLimF h Fm) (htg : tgOkB OP = true)
    (hpc : ProCallLF h Fm) (hwc : WCallLF h Fm) (hlb : LaneBufLF h Fm) (hpr : PrintLF h Fm)
    (hph : PrintHLF h Fm) {Dt : State → Prop}
    (hDt : ∀ (R' : Region) (F' : MachineData → Prop) (Pc Qc : AS → Nat → Ctl → Prop) (σC : AS) s c',
      Spike.Lib.A64.Flow.At (Ly).exe (Ly).endPc R' F'
        (Spike.Lib.A64.Flow.PrintCall.pN (_root_.Executable.labels (Ly).exe).label Pc Qc σC .svc) s c' → Dt s)
    (hDtO : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (A64.Abort.N (Ly).lab A64.Abort.overflow c .svc) s c' → Dt s)
    (hDtW : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (A64.Abort.N (Ly).lab A64.Abort.write c .svc) s c' → Dt s)
    (hDtH : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (A64.Abort.N (Ly).lab A64.Abort.heap c .svc) s c' → Dt s)
    {J : InvS} (HF : FnSpecC3AtLF h Fm Dt J (fun _ _ => True)) : MainSeg3LF h hp Fm Dt J := by
  intro L ls hre j d hd hn R F' g cP hc hE
  haveI := (LY0).valid
  have hcx : CxGMLF h Fm Dt J L ls j R F' [] g.fp g.ra g.tp (fun c => FrameRunM p (cP, []) (c, []))
      (AbGLF h Fm Dt J L ls) :=
    cxGMLF_main h Fm hpf.zb hown hre hd hn
      (fun ⟨x, cn, τ, e, ht⟩ => Spike.Lib.LowerNode.main_noNewBufT3 hp hd hn x cn τ e ht) hc hE
  have hra := hc.hraK
  -- the plain calls' callee segments (as `callC2_ofT3`'s, the callee's context at the bottom)
  have hcal : ∀ (gn : String) (q : CallG) (frm : TermRun.Frame) (F'' : MachineData → Prop),
      FStable (R.callee (-((Fm j d hd).cx.frame : Int)) (-(-R.lo - ((Fm j d hd).cx.frame : Int))) 0) F'' →
      CalleeF2 p L ls (Fm j d hd).cx R F' (-R.lo - ((Fm j d hd).cx.frame : Int)) g.fp g.ra (imms2Me Λ p) (TailAt2 p j) q frm F'' →
      (∃ c x a e, FrameRunM p (cP, []) (c, []) ∧ TailAt2 p j (.let_ x (.call gn [] a []) e) ∧
        c.term = .let_ x (.call gn [] a []) e ∧ CallTo p c q.cE frm) → ArgV L q →
      (∃ pcB k, (Fm j d hd).Bl g.ra pcB (Scc.Lower.Names.user gn) k ∧ q.ra = (pcB + 4).toBitVec) →
      CallSite2F p L ls (Fm j d hd).lcx (Fm j d hd).cx (CD g.ra) ((Fm j d hd).Bl g.ra)
        (fun c => FrameRunM p (cP, []) (c, []))
        (TailAt2 p j) (_root_.Executable.labels (LY0).exe).label (imms2Me Λ p) (RetLk d.retTy) gn q R
        (-R.lo - ((Fm j d hd).cx.frame : Int)) g.fp g.ra frm F'' →
      SegWS (W2L J L ls) (KT) p L (MSL J L ls)
        ((Spike.Lib.A64.Flow.At (LY0).exe (LY0).endPc (R.callee (-((Fm j d hd).cx.frame : Int)) (-(-R.lo - ((Fm j d hd).cx.frame : Int))) 0) F''
          (calleeN (_root_.Executable.labels (LY0).exe).label gn g.tp q)).at [frm])
        (ExitC2B p L (LY0).exe (LY0).endPc (R.callee (-((Fm j d hd).cx.frame : Int)) (-(-R.lo - ((Fm j d hd).cx.frame : Int))) 0) F''
          q.fp q.ra g.tp q.cE [frm] frm.ty (AbGLF h Fm Dt J L ls)) := by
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
    have hcx' : CxOkS3 (p := p) (lbl := L) (lsize := ls) Fm (CxT3 h Fm Dt J L ls) (fun _ _ => True) j'
        (R.callee (-((Fm j d hd).cx.frame : Int)) (-(-R.lo - ((Fm j d hd).cx.frame : Int))) 0) F'' [frm] q.fp q.ra g.tp (fun c => FrameRunM p (q.cE, [frm]) (c, [frm])) (AbGLF h Fm Dt J L ls) :=
      CxOkS3.bot ⟨CxGMLF.callF h Fm hpf hlcx hown hrc hlc hd hcx hDe hF'' hCF hex hsite hd' hfd, hraP⟩ trivial
    have hpre := calleePre3_callLF h Fm hpf hlcx hBl hpro hs2 hown htg hd hcx hra hDe hF'' hex hav hbl hsite hd'
      hfd (hpc Dt J L ls j d hd R F' [] g.fp g.ra g.tp _ _ hcx hra _ hDe gn q frm F'' hF'' hCF hex hav hbl hsite j'
        dg hd' hfd) hcx'
    subst hfr
    exact hcal3_ofSO hgn hint rfl hpre (HF L ls hre j' dg hd')
  obtain ⟨hlane, hbuf⟩ := hlb Dt J L ls j d hd R F' [] g.fp g.ra g.tp _ _ hcx hra
  refine ⟨AbGLF h Fm Dt J L ls, ?_,
    callC2R_FL h hFW Fm hpf hlcx hBl hown hwc hd hcx hra hcal,
    hlane, hbuf,
    hpr Dt hDt J L ls j d hd R F' [] g.fp g.ra g.tp _ _ hcx hra,
    callC2H_FL h Fm hpf hlcx hBl hown hwc hd hcx hra hcal,
    hph Dt hDt J L ls j d hd R F' [] g.fp g.ra g.tp _ _ hcx hra,
    abGLF_seg h Fm hpf.zb hs2 (fun j d hd => (hpro j d hd).1) hown J L ls hre hDtO hDtW hDtH⟩
  -- `CalleePre2R` at the prologue's region `R` (as `calleePre2R_main`'s)
  have hC := hcx.1
  have hlo0 := hown j d hd 256 R.lo (hC.room d hd)
  have hlo : R.lo ≤ -((Fm j d hd).cx.frame : Int) := by omega
  have hI := Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (imms2Me Λ p) (rS := rS0 (Ly))
  have hWs := cxBlk2_ofW2 (rd := IsNum)
    (G := Spike.Lib.A64.PhRec.GOf (Ly) (Spike.Lib.A64.PhRec.m0Of (Ly).Λ OP (OUT).secs))
    (ar := Spike.Lib.A64.Rt.arOf (Ly).Λ)
    (J := Spike.Lib.AllocReach.IN (Spike.Lib.A64.Rt.arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (Dt := Dt)
    (lbl := L) (lsize := ls) (fs := []) (fp := g.fp) (ra := g.ra)
    hI (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h)
    hpf.zb (Fm j d hd).hf (Fm j d hd).h1 (Fm j d hd).h16
    hC.hFS hC.hR hC.hal hlo hC.hhi hC.hl hC.hh (Spike.Lib.A64.Rt.rS0_sub (Ly))
    (Spike.Lib.A64.Rt.fitS_of_sub (Ly) (Spike.Lib.A64.Rt.rS0_sub (Ly))) hC.hFO hC.hfp hC.hG0F
    (Cd := CD g.ra) (fun _ _ h => h) hc.hraP
    (hTg_of_tgOkB htg (Fm j d hd).hf (Fm j d hd).h1 (Fm j d hd).h16 (fun _ _ h => h) _)
  exact
    { hcx := trivial
      hF := hC.hFS
      hR := hC.hR
      hal := hC.hal
      hlo := hlo
      hhi := hC.hhi
      hG0 := hC.hG0
      hW := hWs.1
      hWp := hWs.2
      hab := fun c0 hg s c' hAt => hcx.2 s c' []
        ⟨j, d, hd, R, F', [], g.fp, g.ra, g.tp, _, hC, .inl ⟨rfl, c0, hg, hAt⟩⟩
      hg0 := .refl _
      hl := hC.hl
      hh := hC.hh
      hFO := hC.hFO }

end G1MainSeg3L

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.mainSeg3LF_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.mainSeg3LF_of
