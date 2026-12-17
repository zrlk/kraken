/-
**Tail calls at a reachable placement over a code facts family**
(x86-64): the `Accepted3a` tail pieces in the `L` world.

- `CxCoreLF.tail`: a tail call keeps `CxCoreLF` (`CxCore3.tail`'s proof);
- `CxT3`, `rk3`: the tail blocks' base context (`CxGLF` with the return
  address a position off the write abort) and the blocks' ranks;
- `tailProvLF`: `htail3_of`'s callee premises at a tail exit.
-/
import Spike.Lib.LowerX64.G1FamL
import Spike.Lib.LowerX64.G1CxTail3
import Spike.Lib.LowerX64.G1LimOkL
import Spike.Lib.LowerX64.G1CallC2RL
import Spike.Lib.LowerX64.G1MainSegL
import Spike.Lib.LowerX64.TailPre3
import Spike.Lib.LowerX64.CxBlk3Of
import Spike.Lib.LowerX64.FnCode3Me
import Spike.Lib.Src.Tail3Caller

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

section G1Tail3L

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

/-- **A tail call keeps the base context of a code facts family at a
reachable placement** (`CxCore3.tail`'s proof over `CxCoreLF`): from the
caller's at block `j`, the callee's block `j'` with no buffer allocation
(`hnb`), its row needing at most the caller's (`hedge`), its room covering
its frame and saved `%rbp` (`hown`): `CxCoreLF` at `j'` at the same
context. -/
theorem CxCoreLF.tail {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d}
    {Dt : State → Prop} {J : InvS} {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat}
    {j : Nat} {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} (hc : CxCoreLF h FC Dt J L ls j R F fs fp ra tp G0)
    {d : Decl} (hd : (compiled2 p)[j]? = some d) {j' : Nat} (hnb : ¬ HasNewBuf2 p j')
    (hedge : ∀ dg, (compiled2 p)[j']? = some dg → ∃ ag fg ng,
      Scc.Cert.NeedX64.row? (OUT).place.need (Scc.Lower.Names.user dg.name) = some (ag, fg, ng) ∧
      ∀ af ff nf, Scc.Cert.NeedX64.row? (OUT).place.need (Scc.Lower.Names.user d.name) = some (af, ff, nf) →
        ng ≤ nf)
    (hown : ∀ dg (hdg : (compiled2 p)[j']? = some dg) (s : Nat) (lo : Int),
      NeedRoomX (OUT).place.need (Scc.Lower.Names.user dg.name) s lo →
        lo ≤ -(((FC j' dg hdg).fr.size : Int) + 8 + s)) :
    CxCoreLF h FC Dt J L ls j' R F fs fp ra tp G0 := by
  have hroom : ∀ dg, (compiled2 p)[j']? = some dg →
      NeedRoomX (OUT).place.need (Scc.Lower.Names.user dg.name) 256 (R.lo - 8) := fun dg hdg => by
    obtain ⟨ag, fg, ng, hr, hle⟩ := hedge dg hdg
    exact (hc.room d hd).tail hr hle
  refine
    { hre := hc.hre
      hR := hc.hR
      hR8 := hc.hR8
      hal := hc.hal
      hl := hc.hl
      hh := hc.hh
      hhi := hc.hhi
      hFS := hc.hFS
      hFO := hc.hFO
      hrs := ?_
      hfp := hc.hfp
      hes := hc.hes
      hfs := fun hn => absurd hn hnb
      hrd := hc.hrd
      hwn := hc.hwn
      hG0F := hc.hG0F
      hG0 := hc.hG0
      hK := hc.hK
      hAW := fun _ _ hn => absurd hn hnb
      room := hroom
      lim := fun m hm dg hdg => by
        obtain ⟨ag, fg, ng, hr, hle⟩ := hedge dg hdg
        exact (hc.lim m hm d hd).tail hr hle
      htp := hc.htp
      hun := hc.hun }
  intro dg hdg r k hk
  obtain ⟨hk1, hk2, hk3⟩ := rsOf_bounds (FC j' dg hdg).hf hk
  have := hown dg hdg 256 (R.lo - 8) (hroom dg hdg)
  have := hc.hhi
  simp only [Region.Off]
  omega

/-- **A tail block's base context at a reachable placement** (`CxGLF`,
some frame suspended, and the return address a position off the write
abort, as a plain call's return site is: the callee's `ret` blocks, and a
tail callee's, return there). -/
def CxT3 (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (Dt : State → Prop) (J : InvS) (L : WeakMem.AllocLabel → Option Nat) (ls : WeakMem.AllocLabel → Nat)
    (j : Nat) (R : Region) (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64)
    (G0 : Ctl → Prop) (Ab : FragS isa) : Prop :=
  CxGLF h Fm Dt J L ls j R F fs fp ra tp G0 Ab ∧
    PosOff OP (_root_.Executable.labels (LY0).exe).label (Int64.ofBitVec ra)

omit h in
/-- **The rank of the `j`th compiled block** (`ranks`, `0` past the end). -/
def rk3 (p : Prog) (j : Nat) : Nat :=
  match (compiled2 p)[j]? with
  | some d => Scc.Lower.rankIn (Scc.Lower.ranks p) d.name
  | none => 0

omit h in
theorem rk3_of {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) :
    rk3 p j = Scc.Lower.rankIn (Scc.Lower.ranks p) d.name := by
  simp [rk3, hd]

/-- **A tail exit's callee premises** (`htail3_of`'s `hprov`, at the
contexts `CxOkS3 … (CxT3 …) Bot` of a code facts family `Fm` at a reachable
placement): at a tail exit to `g` of the `j`th block with its premises, `g`'s
compiled block `j'` (`tailEdge3`) of rank at most the caller's
(`tail3_caller`), returning `Int` as the caller does, with an `Int`
parameter of one word; at the caller's context data its context (`CxCoreLF.tail`,
`CxOkS3.tail`: a tail callee allocates no buffer, `tailCallee3_noNewBuf`),
frame room, blocks inside `W2AtL` (`cxBlkT_ofW2`), aborts, prologue at
`tailJ3` (`proW_w2F3`, the entry placed from `%rdi`, `placed_argV`) and the
stack limit's facts there (`limOkLF`, the callee's limit room covering its
frame, 16-aligned). -/
theorem tailProvLF (hp : Scc.Lower.Accepted3a p = true)
    (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc (fun ra => RAOK ra) (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d)
    (hpf : Spike.Lib.LowerNode.PFacts p)
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 d (Fm j d hd))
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
    (hBot : ∀ (j j' : Nat) (R : Region) (F : MachineData → Prop) (fp ra : BitVec 64) (tp : UInt64)
      (G0 : Ctl → Prop) (fs : List TermRun.Frame),
      Bot ⟨j, R, F, fp, ra, tp, G0⟩ fs → Bot ⟨j', R, F, fp, ra, tp, G0⟩ fs) :
    ∀ (j : Nat) d (hd : (compiled2 p)[j]? = some d) R F fs fp ra tp G0 Ab W₀ Jn c0,
      FnPre3 (W2L J L ls) (KT) p L ls (MSL J L ls)
        (CxOkS3 (p := p) (lbl := L) (lsize := ls) Fm (CxT3 h Fm Dt J L ls) Bot j) (Fm j d hd)
        R F fs fp ra tp G0 Ab W₀ Jn c0 →
      ∀ c0' g is a s cc, TailAt2 p j (.tail g is a []) → FrameRunM p (c0, fs) (c0', fs) →
        Spike.Lib.X64.At (Ly).exe (Ly).endPc (rbR R) F
          ((tailN2 p L fp ra c0' ((_root_.Executable.labels (Ly).exe).label (Scc.Lower.Names.user g)) g).withTp tp)
          s cc →
        ∃ (j' : Nat) (d' : Decl) (hd' : (compiled2 p)[j']? = some d'),
          rk3 p j' ≤ rk3 p j ∧ d'.retTy = d.retTy ∧ p.find? (·.name == g) = some d' ∧ d'.argTy = .int ∧
          (Fm j' d' hd').na = 1 ∧
          TailPrem3 (fun s c => (W2L J L ls) s c fs) (KT) p L ls (MSL J L ls)
            (CxOkS3 (p := p) (lbl := L) (lsize := ls) Fm (CxT3 h Fm Dt J L ls) Bot j') (Fm j' d' hd')
            R F fs fp ra tp G0 Ab
            (tailJ3 p L fp ra c0' ((_root_.Executable.labels (Ly).exe).label (Scc.Lower.Names.user g)) g tp cc R F) := by
  intro j d hd R F fs fp ra tp G0 Ab W₀ Jn c0 hpre c0' g is a s cc hTg hrun hat
  haveI := (LY0).valid
  have core := hpre.hcx.1.1.1.1
  have habI := hpre.hcx.1.1.1.2
  have hfs := hpre.hcx.1.1.2
  have hraP := hpre.hcx.1.2
  -- the callee's block, its row, rank and types
  obtain ⟨j', dg, hd', hdn, hf, hint, hrt, ag, fg, ng, hrow, hle⟩ := tailEdge3 hp h (lay2 Λ p) hd hTg
  have hc := Spike.Lib.LowerNode.tail3_caller hp (List.mem_of_getElem? hd) (hTg d hd)
  have hnb := tailCallee3_noNewBuf hp hd hTg hd' hdn
  have hna : (Fm j' dg hd').na = 1 := by
    obtain ⟨w, hlow, hna, -, -⟩ := hs2 j' dg hd'
    have hv := hlow.1
    rw [hint] at hv
    have hv1 : Scc.Obj.valWords .int = some 1 := rfl
    rw [hv1] at hv
    rw [hna]
    exact (Option.some.inj hv).symm
  -- the callee's base context
  have core' : CxCoreLF h Fm Dt J L ls j' (rbR R) F fs fp ra tp G0 :=
    CxCoreLF.tail h core hd hnb (fun dg2 hdg2 => by
      rw [hd'] at hdg2; cases hdg2; exact ⟨ag, fg, ng, hrow, hle⟩) (fun dg2 hdg2 s lo hr => hown j' dg2 hdg2 s lo hr)
  have hcx' : CxT3 h Fm Dt J L ls j' R F fs fp ra tp G0 Ab := ⟨⟨⟨core', habI⟩, hfs⟩, hraP⟩
  have h16' := (Fm j' dg hd').h16
  have hrbl : (rbR R).lo = R.lo + 8 := rfl
  have hrbh : (rbR R).hi = R.hi + 8 := rfl
  have hown' := hown j' dg hd' 256 _ (core'.room dg hd')
  have hloR : R.lo ≤ -8 - ((Fm j' dg hd').fr.size : Int) := by omega
  -- the region `R`'s facts from its rebased region's
  have hhi0 := core.hhi
  have hRR : R.OK := rbR_ok_inv core.hR core.hhi
  have hbR := rbR_base_inv core.hR core.hhi
  have hR8R : R.base.toNat % 8 = 0 := by have := core.hR8; omega
  have hlR : R.lo % 8 = 0 := by have := core.hl; omega
  have hhR : R.hi % 8 = 0 := by have := core.hh; omega
  have hhiR : (0 : Int) ≤ R.hi := by omega
  have hFSR := rbR_fstable_inv core.hR core.hhi core.hFS
  have hFOR : ∀ m, F m → StackOff (rS0 (Ly)) R m := fun m hm => stackOff_of_rbR core.hR core.hhi (core.hFO m hm)
  -- the callee's blocks inside `W2AtL`
  have hI := Spike.Lib.X64.PhRec.instOk_ofPlaceOK h (imms2Me Λ p) (rS := rS0 (Ly))
  have hWs := cxBlkT_ofW2 (rd := IsNum)
    (G := Spike.Lib.X64.PhRec.GOf (Ly) (Spike.Lib.X64.PhRec.m0Of (Ly).Λ OP (OUT).secs))
    (ar := Spike.Lib.X64.Rt.arOf (Ly).Λ)
    (J := Spike.Lib.AllocReach.IN (Spike.Lib.X64.Rt.arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (Dt := Dt)
    (lbl := L) (lsize := ls) (fs := fs) (fp := fp) (ra := ra)
    hI (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h) hpf.zb (Fm j' dg hd').hf (Fm j' dg hd').h1
    core'.hFS core'.hR core'.hR8 (by omega) core'.hhi core'.hl core'.hh (Spike.Lib.X64.Rt.rS0_sub (Ly))
    (Spike.Lib.X64.Rt.fitS_of_sub (Ly) (Spike.Lib.X64.Rt.rS0_sub (Ly))) core'.hFO core'.hfp core'.hG0F
    (Cd := CD ra) (fun _ _ h => h) hraP (hTg_of_tgOkBT htg (fun _ _ h => h) _)
  -- the callee's prologue
  have hI2 := Spike.Lib.X64.PhRec.instOk_ofPlaceOK h (Scc.Lower.imms2Of p) (rS := rS0 (Ly))
  obtain ⟨hfr, hen, hph, hent⟩ := hpro j' dg hd'
  have hEn : PosOff (LY0).prog (LY0).lab ((LY0).lab (Fm j' dg hd').entry) :=
    hen ▸ posOff_labelOf_user (hen ▸ hent)
  have htp : ∀ σ c, tailJ3 p L fp ra c0' ((_root_.Executable.labels (Ly).exe).label (Scc.Lower.Names.user g)) g
      tp cc R F σ c → σ.regs.fsBase = tp := fun σ c hJ => hJ.2.1.2
  have hL8 : (limA tp).toNat % 8 = 0 := by
    rw [core.htp]; exact hL8_TP0 h
  have hab := proW_abStC3 (Fm j' dg hd') (ms := (MSL J L ls) fs) hI2
    (printIn_of_placeOKAt h) (abortIn_of_placeOKAt h) hph hfr (posOff_proLF h (hs2 j' dg hd') _) hEn htp hRR
    hloR hhiR core.hun
  have hmr : Scc.Sem.Kernel.mapped (Spike.Lib.X64Consumer.K0 (Ly).Λ) false ⟨limA tp, 8⟩ = true := by
    rw [core.htp]; exact hmr_TP0 h
  have hproW := proW_w2F3 (Fm j' dg hd') hI2 htp hph hRR hR8R hloR hhiR hlR hhR hmr core.hun
    (Spike.Lib.X64.Rt.rS0_sub (Ly)) (Spike.Lib.X64.Rt.fitS_of_sub (Ly) (Spike.Lib.X64.Rt.rS0_sub (Ly))) hFOR
    hpf.zb hFSR hab (fs := fs) (lbl := L) (lsize := ls) (Dt := Dt) (rd := IsNum)
    (G := Spike.Lib.X64.PhRec.GOf (Ly) (Spike.Lib.X64.PhRec.m0Of (Ly).Λ OP (OUT).secs))
    (ar := Spike.Lib.X64.Rt.arOf (Ly).Λ)
    (J := Spike.Lib.AllocReach.IN (Spike.Lib.X64.Rt.arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J)
    (fun σ c hJ s hF ha => by
      obtain ⟨rfl, ⟨⟨htj, -⟩, -⟩, -, -⟩ := hJ
      obtain ⟨d2, ws, -, hc2, -, hrep, -, -, -, w, rfl, n, hn, hlt⟩ := htj
      have hv : ArgV L ⟨0, 0, σ.regs.get64 .rdi, c⟩ :=
        ⟨d2.arg, _, w, by rw [hc2], hrep 0 (by simp) (by simp [Spike.Lib.X64.argRegsT]), n, hn, hlt⟩
      obtain ⟨B, hB⟩ := core.hfp s hF
      refine Spike.Lib.X64ConsumerS.PlacedS.ofFrames (placed_argV hv ?_) hB.toFramesPlaced
      show s.st.1.regs.get64 .rdi = σ.regs.get64 .rdi
      exact ha 0 (by decide))
    (fun σ c hJ => by
      obtain ⟨rfl, ⟨⟨-, hloc⟩, -⟩, -, -⟩ := hJ
      exact ⟨fun e => absurd e hfs,
        core.hG0F _ (hpre.hG0 c0 _ hpre.hg0 (hrun.trans (FrameRunM.ofLocal hloc fs)))⟩)
  refine ⟨j', dg, hd', by rw [rk3_of hd', rk3_of hd, hdn]; exact hc.1, hrt.trans hc.2.symm, hf, hint, hna,
    { hcx := CxOkS3.tail hpre.hcx hcx' ⟨dg, hd', hrt⟩ fun fs => hBot j j' R F fp ra tp G0 fs
      hlo := hloR
      hW := fun c0 hg pc t s lits cs bufs blk hsub hk => hWs.1 c0 hg pc t s lits cs bufs blk hsub (.inl hk)
        fun e => absurd e hfs
      hWp := fun c0 hg pc t s lits cs bufs k blk hsub hk h1 =>
        hWs.2 c0 hg pc t s lits cs bufs k blk hsub (.inl hk) h1 fun e => absurd e hfs
      hWt := fun c0 hg pc f is a s lits cs bufs lw zs hsub hz ⟨ws, hn, hl⟩ =>
        hWs.1 c0 hg pc _ s lits cs bufs _ hsub (kindT_tail hz hn hl) fun e => absurd e hfs
      hab := fun c0 hg s c'' hAt => habI s c'' fs
        ⟨j', dg, hd', _, F, fs, fp, ra, tp, G0, core', .inl ⟨rfl, c0, hg, hAt⟩⟩
      hpro := hproW
      hlim := ?_ }⟩
  rintro σ c'' ⟨-, ⟨-, htpσ0⟩, hso, m, hm⟩
  have htpσ : σ.regs.fsBase = TP0 := by rw [← core.htp]; exact htpσ0
  have hun : ∀ m, F m → Mem.loadInt m.dmem (limA (TP0)) 8 = none := by
    have := core.hun
    rw [core.htp] at this
    exact this
  have hsp : σ.regs.rsp.toBitVec = R.base := by
    have := hso .rsp 0 rfl
    simpa [Region.addr, Reg64s.get64] using this
  have hL := LimRoomX.frame (core'.lim m hm dg hd') (fun s lo h => hown j' dg hd' s lo h)
  rw [core.htp] at hL
  refine limOkLF h J L ls core.hre F fs σ (Fm j' dg hd').fr.size htpσ hun fun v hv => ?_
  have hv16 := Spike.Lib.X64.PhRec.g16_ofPlaceOK h (imms2Me Λ p) v (by
    revert hv
    rw [Spike.Lib.X64.Rt.pinA_lab0]
    dsimp only [MSAtL]; generalize ab2 p _ = ab; cases ab <;> exact fun h' => h')
  have hLv := hL v hv
  have hal := core.hal
  rw [hsp]
  refine limRoom_sub_frame (Fm j' dg hd').h1 ?_
  omega

end G1Tail3L

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.CxCoreLF.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.CxCoreLF.tail

/-- info: 'Spike.Lib.LowerX64.tailProvLF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.tailProvLF
