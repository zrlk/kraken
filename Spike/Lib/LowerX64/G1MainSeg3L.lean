/-
**`main`'s segment at every reachable placement for an `Accepted3a`
program** (x86-64): the `Accepted3a` twin of `MainSeg2L`/`mainSeg2L_of`
(`Spike/Lib/LowerX64/G1MainSegL.lean`), over a code facts family `Fm`.
`main`'s walk has no tail call (`main_noTail3`), so its code facts are a
`FnCode2` (`FnCode3.toC2`).

At `main`'s frame (`cxGMLF_main`) the aborts' fragment is `AbGLF`. The
plain calls are `callC2R_FL` and `callC2H_FL`: the callee's premises are
`calleePre3_callLF` at the bottom keys `fun _ _ => True`, and the callee's
segment comes from `FnSpecC3AtLF` (`hcal3_ofSO`). The lane stores, buffers
and output calls are `LaneBufLF`, `PrintLF` and `PrintHLF`. `CalleePre2R`
is built as in `mainSeg2L_of`.

- `FnCode3.toC2`: code facts without tail calls as a `FnCode2`;
- `MainSeg3LF`: the statement;
- `mainSeg3LF_of`: its proof from `FnSpecC3AtLF`.
-/
import Spike.Lib.LowerX64.G1FnSpec3L
import Spike.Lib.LowerX64.G1MainSegL
import Spike.Lib.Src.MainNoBuf3

namespace Spike.Lib.LowerX64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Sem (Marks Range)
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Spike.Lib (Region FrameRunM)
open Spike.Lib.Consumer1 Spike.Lib.X64Consumer Spike.Lib.X64ConsumerS Spike.Lib.X64ConsumerA
open Spike.Lib.X64 (FStable AS)
open Spike.Lib.X64.Flow
open Spike.Lib.X64.Flow.Ret0 (StackOff limA pinA tpOf WcG)
open Spike.Lib.X64.Rt (rS0 arOf)
open Spike.Lib.LowerNode (FrOk2 ZBad compiled2 TailAt2 imms2Me IsNum)
open Spike.Lib.AllocReach (Reach)

section G1MainSeg3L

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
/-- The code facts' return address condition. -/
local notation "RAOK" ra:max => Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
  Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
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
    ∀ (R : Region) (F' : MachineData → Prop) (g : WcG) (cP : Ctl), MainCx2L h L ls (rbR R) F' g.ra g.tp →
    FrOk2 cP [] →
    ∃ Ab : FragS isa,
      (∀ JE : AS → Ctl → Prop, ProEdge2 p L ls ((MSL J L ls) []) F' (FC) g.fp g.ra g.tp cP JE →
        CalleePre2R (W2L J L ls) (KT) p L ls (MSL J L ls) (fun _ _ _ _ _ _ _ _ => True) (FC)
          (rS0 (Ly)) R F' [] g.fp g.ra g.tp (GM cP) Ab JE cP) ∧
      CallC2R p L ls (FC).lcx (FC).fr (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        (rbR R) F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab
        (RetLk d.retTy) ∧
      LaneC p L ls (FC).lcx (FC).fr (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        (rbR R) F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab ∧
      NewBufC p L ls (FC).lcx (FC).fr (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        (rbR R) F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab
        (RetLk d.retTy) ∧
      PrintCallC p L ls (FC).lcx (FC).fr (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        (rbR R) F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab ∧
      CallC2H p L ls (FC).lcx (FC).fr (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        (rbR R) F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab
        (RetLk d.retTy) ∧
      PrintCallCH p L ls (FC).lcx (FC).fr (CD g.ra) ((FC).Bl g.ra) (LY0).exe (LY0).endPc
        (rbR R) F' (W2L J L ls) (KT) (MSL J L ls) g.fp g.ra g.tp [] (GM cP) (imms2Me Λ p) (TailAt2 p j) Ab ∧
      SegWS (W2L J L ls) (KT) p L (MSL J L ls) Ab (fun _ _ _ => False)

/-- **`main`'s segment at every reachable placement for an `Accepted3a`
program** (`MainSeg3LF`; the twin of `mainSeg2L_of`): `main`'s frame by
`cxGMLF_main` (no buffer, `main_noNewBufT3`); its plain calls by
`callC2R_FL`, `callC2H_FL` with the callee's premises `calleePre3_callLF`
(the callee's context `CxOkS3.bot` at `fun _ _ => True`) and its segment
from `HF` (`hcal3_ofSO`); lane stores, buffers and output calls by `hlb`,
`hpr`, `hph`; the aborts by `abGLF_seg`; `CalleePre2R` as in
`mainSeg2L_of`. -/
theorem mainSeg3LF_of (hp : Scc.Lower.Accepted3a p = true) (hFW : CallC2FW)
    (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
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
    (hpc : ProCallLF h Fm) (hwc : WCallLF h Fm) (hlb : LaneBufLF h Fm) (hpr : PrintLF h Fm)
    (hph : PrintHLF h Fm) {Dt : State → Prop}
    (hDt : ∀ (R' : Region) (F' : MachineData → Prop) (Pc Qc : AS → Nat → Ctl → Prop) (ko : Int) (σC : AS) s c',
      Spike.Lib.X64.At (Ly).exe (Ly).endPc R' F'
        (Spike.Lib.X64.PrintCall.pN (_root_.Executable.labels (Ly).exe).label Pc Qc ko σC .sys) s c' → Dt s)
    (hDtO : ∀ (R' : Region) (F' : MachineData → Prop) c s c', Spike.Lib.X64.At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.overflow c .sys) s c' → Dt s)
    (hDtW : ∀ (R' : Region) (F' : MachineData → Prop) c s c', Spike.Lib.X64.At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.write c .sys) s c' → Dt s)
    (hDtH : ∀ (R' : Region) (F' : MachineData → Prop) c s c', Spike.Lib.X64.At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.heap c .sys) s c' → Dt s)
    {J : InvS} (HF : FnSpecC3AtLF h Fm Dt J (fun _ _ => True)) : MainSeg3LF h hp Fm Dt J := by
  intro L ls hre j d hd hn R F' g cP hc hE
  haveI := (LY0).valid
  have hcx : CxGMLF h Fm Dt J L ls j R F' [] g.fp g.ra g.tp (fun c => FrameRunM p (cP, []) (c, []))
      (AbGLF h Fm Dt J L ls) :=
    cxGMLF_main h Fm hpf.zb hown hd hn
      (fun ⟨x, cn, τ, e, ht⟩ => Spike.Lib.LowerNode.main_noNewBufT3 hp hd hn x cn τ e ht) hre hc hE
  have hra := hc.hraK
  -- the plain calls' callee segments (as `callC2_ofT3`'s, the callee's context at the bottom)
  have hcal : ∀ (gn : String) (q : CallG) (frm : TermRun.Frame) (F'' : MachineData → Prop),
      FStable (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)) F'' →
      CalleeF2 p L ls (Fm j d hd).fr (rbR R) F' (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)
        g.fp g.ra (imms2Me Λ p) (TailAt2 p j) q frm F'' →
      (∃ c x a e, FrameRunM p (cP, []) (c, []) ∧ TailAt2 p j (.let_ x (.call gn [] a []) e) ∧
        c.term = .let_ x (.call gn [] a []) e ∧ CallTo p c q.cE frm) → ArgV L q →
      (∃ pcB zc k, (Fm j d hd).Bl g.ra pcB zc (Scc.Lower.Names.user gn) k ∧
        q.ra = (pcB + Int64.ofNat zc).toBitVec) →
      CallSite2F p L ls (Fm j d hd).lcx (Fm j d hd).fr (CD g.ra) ((Fm j d hd).Bl g.ra)
        (fun c => FrameRunM p (cP, []) (c, []))
        (TailAt2 p j) (_root_.Executable.labels (LY0).exe).label (imms2Me Λ p) (RetLk d.retTy) gn q (rbR R)
        (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8) g.fp g.ra frm F'' →
      SegWS (W2L J L ls) (KT) p L (MSL J L ls)
        ((Spike.Lib.X64.At (LY0).exe (LY0).endPc
          (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)) F''
          (calleeN (_root_.Executable.labels (LY0).exe).label gn g.tp q)).at [frm])
        (ExitC2B p L (LY0).exe (LY0).endPc
          (rbR (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8))) F''
          q.fp q.ra g.tp q.cE [frm] frm.ty (AbGLF h Fm Dt J L ls)) := by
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
    have hcx' : CxOkS3 (p := p) (lbl := L) (lsize := ls) Fm (CxT3 h Fm Dt J L ls) (fun _ _ => True) j'
        (calleeR (rbR R) (Fm j d hd).fr.size (-(rbR R).lo - ((Fm j d hd).fr.size : Int) - 8)) F'' [frm]
        q.fp q.ra g.tp (fun c => FrameRunM p (q.cE, [frm]) (c, [frm])) (AbGLF h Fm Dt J L ls) :=
      CxOkS3.bot ⟨CxGMLF.callF h Fm hpf hlcx hown hrc hlc hd hcx hDe hF'' hCF hex hsite hd' hfd, hraP⟩ trivial
    have hpre := calleePre3_callLF h Fm hpf hlcx hBl hs2 hown htg hd hcx hra hDe hF'' hex hav hbl hsite hd' hfd
      (hpc Dt J L ls j d hd R F' [] g.fp g.ra g.tp _ _ hcx hra _ hDe gn q frm F'' hF'' hCF hex hav hbl hsite j' dg
        hd' hfd) hcx'
    subst hfr
    exact hcal3_ofSO hgn hint rfl hpre (HF L ls hre j' dg hd')
  obtain ⟨hlane, hbuf⟩ := hlb Dt J L ls j d hd R F' [] g.fp g.ra g.tp _ _ hcx hra
  refine ⟨AbGLF h Fm Dt J L ls, fun JE hedge => ?_,
    callC2R_FL h hFW Fm hpf hlcx hBl hown hwc hd hcx hra hcal,
    hlane, hbuf,
    hpr Dt hDt J L ls j d hd R F' [] g.fp g.ra g.tp _ _ hcx hra,
    callC2H_FL h Fm hpf hlcx hBl hown hwc hd hcx hra hcal,
    hph Dt hDt J L ls j d hd R F' [] g.fp g.ra g.tp _ _ hcx hra,
    abGLF_seg h Fm hpf.zb hs2 hown J L ls hre hDtO hDtW hDtH⟩
  -- `CalleePre2R` at the prologue's region `R` (as `mainSeg2L_of`'s)
  have hc' := hcx.1
  have hRb := hc'.hR
  have hhib := hc'.hhi
  have hlo' : (rbR R).lo = R.lo + 8 := rfl
  have hhi' : (rbR R).hi = R.hi + 8 := rfl
  have hb := rbR_base_inv hRb hhib
  have hrow := hown j d hd 256 ((rbR R).lo - 8) (hc'.room d hd)
  have hR8b := hc'.hR8
  have hlb' := hc'.hl
  have hhb := hc'.hh
  have hI := Spike.Lib.X64.PhRec.instOk_ofPlaceOK h (imms2Me Λ p) (rS := rS0 (Ly))
  have hWs := cxBlk2_ofW2 (rd := IsNum)
    (G := Spike.Lib.X64.PhRec.GOf (Ly) (Spike.Lib.X64.PhRec.m0Of (Ly).Λ OP (OUT).secs))
    (ar := Spike.Lib.X64.Rt.arOf (Ly).Λ)
    (J := Spike.Lib.AllocReach.IN (Spike.Lib.X64.Rt.arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (Dt := Dt)
    (lbl := L) (lsize := ls) (fs := []) (fp := g.fp) (ra := g.ra)
    hI (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h)
    hpf.zb (Fm j d hd).hf (Fm j d hd).h1
    hc'.hFS hRb hR8b (by omega) hhib hlb' hhb (Spike.Lib.X64.Rt.rS0_sub (Ly))
    (Spike.Lib.X64.Rt.fitS_of_sub (Ly) (Spike.Lib.X64.Rt.rS0_sub (Ly))) hc'.hFO hc'.hfp hc'.hG0F
    (Cd := CD g.ra) (fun _ _ h => h) hc.hraP
    (hTg_of_tgOkB htg (fun _ _ h => h) _)
  exact
    { hcx := trivial
      hF := rbR_fstable_inv hRb hhib hc'.hFS
      hR := rbR_ok_inv hRb hhib
      hlo := show R.lo ≤ -8 - ((Fm j d hd).fr.size : Int) by omega
      hhi := by omega
      hG0 := hc'.hG0
      hW := hWs.1
      hWp := hWs.2
      hab := fun c0 hg s c' hAt => hcx.2 s c' []
        ⟨j, d, hd, _, F', [], g.fp, g.ra, g.tp, _, hc', .inl ⟨rfl, c0, hg, hAt⟩⟩
      hg0 := .refl _
      hedge := hedge
      hR8 := by omega
      hl := by omega
      hh := by omega
      hFO := fun m hm => stackOff_of_rbR hRb hhib (hc'.hFO m hm) }

end G1MainSeg3L

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.mainSeg3LF_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.mainSeg3LF_of
