/-
**The allocator's `W2` instance at a reachable placement for an
`Accepted3a` program, at a code facts family** (AArch64):
`Spike/Lib/LowerA64/G1AllocL.lean` at a family `Fm` of `FnCode3` code facts
(the setup block's `FnCode2` by `rodata_noTail3`), the landings' contexts
`CxOkHF` with records `CxOkS3`, the landings `ElGF`.

- `hstubLF`, `allocPtV_ofCxOkSLF`, `allocW2AtL_ofCxOkSF`,
  `allocW2AtL_ofCxOkHF`: `hstubL`, `allocPtV_ofCxOkSL`,
  `allocW2AtL_ofCxOkS`, `allocW2AtL_ofCxOkH` at `Fm`.
-/
import Spike.Lib.LowerA64.G1AllocL
import Spike.Lib.LowerA64.G1AllocOpen3

namespace Spike.Lib.LowerA64

set_option linter.unusedVariables false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64 Scc.Cert.WideA64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib (Region)
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow
open Spike.Lib.A64.Flow.Ret0
open Spike.Lib.A64.Rt (setupMC rS0 arOf swFSL rtF CtrZ)
open Spike.Lib.A64.WriteAb (Ab)
open Spike.Lib.A64.Alloc (Call mOf)
open Spike.Lib.LowerNode (FrOk2 setupWords2 compiled2 TailAt2 imms2Me rodata_noTail3)
open Spike.Lib.A64.Flow.Ret0 (WcG CallerCells limA)
open Spike.Lib.A64.Flow.NewBuf (nbJc)
open Spike.Lib.AllocReach (Reach IN)
open Scc.Emit.A64 (FnCtx directives)

section Assembled

set_option hygiene false in
/-- The setup block's `FnCode2` (`rodata_noTail3`). -/
local notation "FCRr" => fun j d hd hn => FnCode3.toC2 (Fm j d hd) (rodata_noTail3 hp hd hn hty)

set_option hygiene false in
/-- The program facts. -/
local notation "HS" => Spike.Lib.LowerNode.SFacts.ofAcc3a hp

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

set_option hygiene false in
local notation "Ly" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)
set_option hygiene false in
local notation "LY0" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)
set_option hygiene false in
local notation "Ar" => Spike.Lib.A64.Rt.arOf (lay2 Λ p)
set_option hygiene false in
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))
set_option hygiene false in
local notation "M0" => Spike.Lib.A64.PhRec.m0Of (Ly).Λ OP (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).secs
set_option hygiene false in
local notation "WNF" => fun m => Spike.Lib.DmemPriv.WordsNone (Ly).Λ (MachineData.dmem m) ∧ rtF (Ly) m
set_option hygiene false in
/-- The frame invariant `J` holds at the starts of the landings `ElGF`
(`OpenAHA`'s at the write tail `fun _ => True`). -/
local notation "StJ" J:max => ∀ L ls, Reach (Ar) (fun _ => none) (fun _ => 0) L ls →
  ∀ s c fs, StartsSA h E (WNF) (ElGF h Fm (FCRr)) (fun _ => True) (ab2 p (Ly).lab) L ls s c fs → J L ls s c fs
set_option hygiene false in
/-- The `j`th block's code facts. -/
local notation "FC" => Fm j d hd
set_option hygiene false in
/-- A context's code at the saved return address (`Fm`'s). -/
local notation "CD" ra:max =>
  CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab (Int64.ofBitVec ra)
set_option hygiene false in
/-- The take's outside moves. -/
local notation "KT" => TakeK ((Ly).lab StackTake.siteL) (rS0 (Ly))
set_option hygiene false in
/-- **The rows' memory side at the placement `L`, `ls`** over `IN … J`
(`AllocPtV`'s at `OpenAPtV`'s instance). -/
local notation "MSX" J:max L:max ls:max => msOfAX (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum
  (Spike.Lib.A64.PhRec.GOf Ly M0) (fun s _ => Spike.Lib.A64.PhRec.own (Ly) s) (arOf (Ly).Λ)
  (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (ab2 p (Ly).lab) L ls fs
set_option hygiene false in
/-- **The allocation's call node** after the argument moves `la`, at the
placement `L`, `ls`. -/
local notation "NJL" la:max L:max ls:max => nbJc (_root_.Executable.labels (Ly).exe).label
  [blD Scc.Lower.Names.alloc] (pc + Int64.ofNat (4 * (directives la).length)) (oF (FC).cx)
  (nbJ1 p L ls (FC).cx fp ra tp c0 (.let_ x (.newBuf cn τ) e) env lits cs bufs
    (Scc.Lower.imm hh) (.imm kv) (Spike.Lib.LowerShape.unitsOf ((Scc.Frontend.words τ).getD (en + em)) kv))

/-- **`AllocPtV.hstub` at a reachable placement** (`hello1_hstubA` at `L`,
`ls`): at a landing context `CxOkH` of the `rodata` block and an allocation
of an `elem2` element type placed by its resumption facts, the allocator's
heap abort path's obligations without code inside `W2` at the record at the
placement (`hstub_ofNbJc` at the call node `nbJcOf_nbJ1`, the frame `[fr]`
placed at no label and so at `L`, `FramesPlacedInI.mono_lbl`). -/
theorem hstubLF (hp : Scc.Lower.Accepted3a p = true) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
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
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    {E : Entry} {El : Lbl → Lsize → WeakMem.AllocLabel → Nat → Nat → FragS isaLSE2} {L : Lbl} {ls : Lsize}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d)
    {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64}
    {G0 : Ctl → Prop} {Ab' : FragS isaLSE2} (hc : CxOkHF h (FCRr) j R F fs fp ra tp G0 Ab') {J : InvS}
    {c0 : Ctl} {pc : Int64} {kk : Nat} {x : String} {cn : At} {τ : Ty} {e : Expr} {env : Scc.Lower.Env} {n : Nat}
    {lits : List (String × Scc.Lower.LitV)} {cs bufs : List (String × Nat)} {kv : UInt64} {en em hh : Nat}
    (hel : Scc.Lower.elem2 τ = true)
    (hpt : PtC2 (FC).lcx (FC).cx (CD ra)
      (BlC2L OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab (FC).cx
        (Int64.ofBitVec ra))
      (_root_.Executable.labels (Ly).exe).label (imms2Me Λ p) (TailAt2 p j) (RetLk d.retTy) kk pc env n lits
      cs bufs (.let_ x (.newBuf cn τ) e)) :
    ∀ la : List Scc.Emit.A64.Item, (FC).cx.getArgs [Scc.Lower.imm hh, .imm kv,
        Spike.Lib.LowerShape.unitsOf ((Scc.Frontend.words τ).getD (en + em)) kv] = .ok la →
      ∀ q : Call, q.OK (MSX J L ls) (_root_.Executable.labels (Ly).exe).label →
        ∀ J' : InvS, (∀ L ls, Reach (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) L ls → ∀ s c fs,
          StartsN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) (S0A h E (WNF)) El L ls s c fs →
            J' L ls s c fs) →
        ∀ m0 σC c0', (HeldAb (_root_.Executable.labels (Ly).exe).label (MSX J' L ls) q L R
          (FC).cx.frame (fun σC => (NJL la L ls) σC q.c0)).J σC c0' →
        StubHN (fun s c => W2 (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum
            (Spike.Lib.A64.PhRec.GOf Ly M0) (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly))
            (Spike.Lib.A64.PhRec.Tk (Ly)) (arOf (Ly).Λ) (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J')
            (fun _ => True) (Ab (LY0).lab) L ls s c fs)
          (KT) (MSX J' L ls) (Ly).exe (Ly).endPc
          (R.callee (-((FC).cx.frame : Int) + -160) (-48) 0)
          (fun m => F m ∧ CKept R (-((FC).cx.frame : Int) + -160) (-48) 0 m0 m ∧
            Abs R ⟨-((FC).cx.frame : Int) + -160, []⟩ m0 σC) c0' := by
  intro la _ q hq J' _
  obtain ⟨d', hd', L', D1', fS', nS', v', g, fr, J'', hn, hfS, hnS, hL0, hLm, hL8, hD18, hL1, hrow,
    ⟨hR0, hal, hF', hFF, -, -, hct, -⟩, -, -, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hc
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
  obtain ⟨w, fi, -, -, hmem, hcx⟩ := hs2 j d hd
  have hframe : (FC).cx.frame = fS' := by
    rw [hcx]; exact hrow _ _ hmem rfl (by show Scc.Lower.Names.user d.name = _; rw [hn])
  have hs' : (Scc.Lower.setupOf p).isSome = true := by rw [hty]; rfl
  have hsw := (setupIn_sw_eq h (tail_setup_of_accepted2AF h HS hs') (rtCodeOkS_setupWords2AF h HS hs')).1
  have hZ := setupMC_Z _ hsw
  have hFO : ∀ m, F m → StackOff (rS0 (Ly))
      ((swR v' (-L') 0).callee (-(setupMC (setupWords2 p)).Z.toInt) (-D1') 0) m := by
    intro m hm
    obtain ⟨⟨⟨hv, -⟩, hoff⟩, hcc⟩ := hFF m hm
    subst hv
    have hok : (swR (stacksA (Ly).lab + 0#64 + 16384#64) (-L') 0).OK := by
      rw [Spike.Lib.A64.Rt.stacksA_lab0]; exact Spike.Lib.A64.Rt.rt_hokD _ hL0 hLm
    have h8 : (swR (stacksA (Ly).lab + 0#64 + 16384#64) (-L') 0).base.toNat % 8 = 0 := by
      show (stacksA (Ly).lab + 0#64 + 16384#64).toNat % 8 = 0
      rw [Spike.Lib.A64.Rt.stacksA_lab0]; have := Spike.Lib.A64.Rt.rt_h16 (Ly); omega
    exact Spike.Lib.A64.Flow.Ret0.Inst.stackOff_callee hok h8 (by show (-L') % 8 = 0; omega)
      (by show (0 : Int) % 8 = 0; rfl)
      (by show -L' ≤ _; omega) (by omega) (by show _ < (0 : Int); omega) (by omega) hoff hcc
  have hq' := callOK_msOfAX (I' := IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J') hq
  have hJc := nbJcOf_nbJ1 (p := p) (lbl := L) (lsize := ls) (cx := (FC).cx)
    (fp := g.fp) (ra := g.ra) (tp := UInt64.ofBitVec (pinA (Ly).lab + 0#64 + 8#64))
    (c0 := c0) (lits := lits) (cs := cs) (bufs := bufs) (a0 := Scc.Lower.imm hh)
    (a1 := .imm kv) (a2 := Spike.Lib.LowerShape.unitsOf ((Scc.Frontend.words τ).getD (en + em)) kv)
    (_root_.Executable.labels (Ly).exe).label (pc + Int64.ofNat (4 * (directives la).length)) hel
    (PtC2.newBufW hpt).1 (PtC2.newBufW hpt).2.1 (PtC2.newBufW hpt).2.2.1
  exact hstub_ofNbJc h (imms2Me Λ p) (FC).hf (FC).h16 hR0 hal
    (by
      show -D1' ≤ _
      simp only [Spike.Lib.A64.Flow.NewBuf.allocAbortDepth, Spike.Lib.A64.Flow.NewBuf.allocFrame]
      rw [hframe]; omega)
    (by show (0 : Int) ≤ 0; exact Int.le_refl _) (by show (-D1') % 8 = 0; omega)
    (by show (0 : Int) % 8 = 0; rfl) hF' (Spike.Lib.A64.Rt.rS0_sub _)
    (Spike.Lib.A64.Rt.fitS_of_sub _ (Spike.Lib.A64.Rt.rS0_sub _)) hFO
    (fun s _ => (framesPlaced_setupF h HS hty hct s).imp fun _ hB =>
      FramesPlacedInI.mono_lbl (fun _ _ h0 => by cases h0) hB)
    (fun _ _ _ _ _ _ => trivial) hJc q hq'

/-- **`AllocPtV` at every allocation at a reachable placement**
(`openAPtVF_of` at `L`, `ls`): at a landings' context `CxOkS` at
the placement (the context `CxOkH` with its records), for any family `J`
containing the starts, the walk fields by `allocPt_of_accepted3a`, `hms` by
`callMsOK_arOfL`, `hxa`, `hxaF` by `landStk_hxa` at the reachable placement
and `hstub` by `hstubLF`. -/
theorem allocPtV_ofCxOkSLF (hp : Scc.Lower.Accepted3a p = true) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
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
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hobj : Scc.Obj.nShift cfg.layout.obj < 22) (E : Entry) {J : InvS} (hJ : StJ J) {L : Lbl} {ls : Lsize}
    (hR : Reach (Ar) (fun _ => none) (fun _ => 0) L ls) {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d)
    {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64}
    {G0 : Ctl → Prop} {Ab' : FragS isaLSE2}
    (hcx : CxOkS3 (p := p) (lbl := L) (lsize := ls) Fm (CxOkHF h (FCRr)) (BotH h) j R F fs fp ra tp
      G0 Ab')
    {c0 : Ctl} {pc : Int64} {kk : Nat} {x : String} {cn : At} {τ : Ty} {e : Expr} {env : Scc.Lower.Env} {n : Nat}
    {lits : List (String × Scc.Lower.LitV)} {cs bufs : List (String × Nat)} {tk : Ty} {kv : UInt64}
    {en em hh : Nat} (hc0 : G0 c0) (hT : TailAt2 p j (.let_ x (.newBuf cn τ) e))
    (hfr : Spike.Lib.LowerNode.Fresh env n) (hat : Scc.Lower.Inv.atomV env cn = some (tk, [.imm kv]))
    (hco : Spike.Lib.LowerShape.countsO (FC).lcx.obj τ = some (en, em))
    (hhd : Scc.Obj.header0 (FC).lcx.obj .array en em = some hh)
    (hpt : PtC2 (FC).lcx (FC).cx (CD ra)
      (BlC2L OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab (FC).cx
        (Int64.ofBitVec ra))
      (_root_.Executable.labels (Ly).exe).label (imms2Me Λ p) (TailAt2 p j) (RetLk d.retTy) kk pc env n lits
      cs bufs (.let_ x (.newBuf cn τ) e)) :
    AllocPtV (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum (Spike.Lib.A64.PhRec.GOf Ly M0)
      (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly)) (arOf (Ly).Λ)
      (fun _ => none) (fun _ => 0) (S0A h E (WNF)) (ElGF h Fm (FCRr)) J (ab2 p (Ly).lab) (fun _ => True) (LY0).lab
      ((Ly).lab StackTake.siteL) L ls fs (Ly).exe (Ly).endPc R F (FC).cx fp ra tp
      c0 pc x cn τ e env lits cs bufs hh kv
      (Spike.Lib.LowerShape.unitsOf ((Scc.Frontend.words τ).getD (en + em)) kv) := by
  have hc := Spike.Lib.A64.Rt.ctrZ_ofPlaceOK h
  have hC := hcx.1
  -- the setup call's return address has the phase anchor's phase
  have hra : Spike.Lib.A64.PhRec.ph (LY0) (Int64.ofBitVec ra).toBitVec.toNat =
      Spike.Lib.A64.PhRec.ph (LY0)
        (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat := by
    obtain ⟨-, -, -, -, -, -, -, g, fr, -, -, -, -, -, -, -, -, -, -, ⟨-, -, -, -, hgra, -⟩, -, -, -, -, -,
      hra, -⟩ := id hC
    rw [hra, hgra]
    exact raOk_setup _ _
  -- the allocation a resumption point of the block's code
  have hpt' : BodyPtW3 (Fm j d hd) ra pc
      (.let_ x (.newBuf cn τ) e) env n lits cs bufs := by
    obtain ⟨l, k, r, h1, h2, h3, h4, h5, h6, h7⟩ := hpt
    unfold BodyPtW3
    rw [hBl j d hd]
    exact ⟨l, k, r, kk, h1, hfr, h2, h3, h4, h5, h6, h7⟩
  have he2 := (Spike.Lib.LowerNode.newBufK_of_accepted3a hp hd hT).1
  have hfs : fs ≠ [] := by
    obtain ⟨-, -, -, -, -, -, -, -, fr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfs, -⟩ := id hC
    rw [hfs]; exact List.cons_ne_nil _ _
  have H := allocPt_of_accepted3a Λ (Ly).Λ p hp j d hd _ _ _ _ _ _ kk pc env n lits cs bufs x cn τ e tk kv en em fs
    hat hco hpt hfs
  refine { toAllocPtWk := AllocPtWk.ofAr H, hms := ?hms, hxa := ?hxa, hxaF := ?hxaF, hstub := ?hstub }
  case hms =>
    intro q _ hτ hh'
    have hm : (Spike.Lib.A64.Alloc.mOf q.h).toNat = 0 := by
      rw [hh']
      exact mOf_header_elem2 hobj he2 (by rw [hlcx j d hd] at hco; exact hco)
        (by rw [hlcx j d hd] at hhd; exact hhd)
    have hq : ∃ us, TermRun.accs (TermRun.close [] q.τ) = some us := by rw [hτ]; exact H.hacc
    exact callMsOK_arOfL h hc Entry.linux _ (gOf_ctr_arOf h _ _) (gOf_heap_arOf h _ _) hR hq hm
  case hxa =>
    intro la hla
    exact landStk_hxa3 (Spike.Lib.A64.Rt.arOf_ok h hc) (startsN_of_startsS hJ) hR hd
      hcx hra hc0 hpt' ⟨tk, en, em, hat, hco, hhd, rfl⟩ hla (arOf_units_fit _)
  case hxaF =>
    intro la hla q hq J' hJ' l b w s c hl hAt htp
    -- the call's premises at the family `J'` (the memory sides differ only in `xa`)
    have hq' : q.OK (MSX J' L ls) (_root_.Executable.labels (Ly).exe).label :=
      callOK_msOfAX (I' := IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J') hq
    exact landStk_hxa3 (J := J') (Spike.Lib.A64.Rt.arOf_ok h hc) hJ' hR hd hcx hra
      hc0 hpt' ⟨tk, en, em, hat, hco, hhd, rfl⟩ hla (arOf_units_fit _) ⟨q, hq'⟩ _ (fun m hm => hm.1)
      (fun m hm => allocCtx_msOfAX hm.2.2) l b w s c hl hAt htp
  case hstub =>
    exact hstubLF h hp Fm hlcx hBl hs2 hty hd hC he2 hpt

/-- **The allocator's `W2` instance at a landings' context at a reachable
placement** (`allocW2At_ofV` at `L`, `ls`, as `cxLB_hAW_noneV` at no label):
for any family `J` containing the starts of the landings `ElGF`, at a
placement `L`, `ls` reachable from none and a context `CxOkS` there, the
record's facts from the placement check, the frame's from `hs2`,
the region's from `CxOkH`'s `PRE`, the frame placed at no label and so at
`L` (`FramesPlacedInI.mono_lbl`), the arena's words from `ArCallMs` at
`CxOkH`'s `WordsNone`, the labels' sizes vacuous above the floor
(`hsz_arOfL`), each allocation by `allocPtV_ofCxOkSLF`. -/
theorem allocW2AtL_ofCxOkSF (hp : Scc.Lower.Accepted3a p = true) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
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
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hobj : Scc.Obj.nShift cfg.layout.obj < 22) (E : Entry) {J : InvS} (hJ : StJ J) {L : Lbl} {ls : Lsize}
    (hR : Reach (Ar) (fun _ => none) (fun _ => 0) L ls) {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d)
    {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64}
    {G0 : Ctl → Prop} {Ab' : FragS isaLSE2}
    (hcx : CxOkS3 (p := p) (lbl := L) (lsize := ls) Fm (CxOkHF h (FCRr)) (BotH h) j R F fs fp ra tp
      G0 Ab') :
    AllocW2At p L ls (FC).lcx (FC).cx (CD ra) ((FC).Bl ra)
      (fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum
        (Spike.Lib.A64.PhRec.GOf Ly M0) (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly))
        (arOf (Ly).Λ) (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (fun _ => True) (Ab (Ly).lab) lbl lsize
        s c fs)
      (KT) (Ly).exe (Ly).endPc R F (MSX J L ls) fp ra tp G0 (imms2Me Λ p) (TailAt2 p j) (RetLk d.retTy) := by
  have hC := hcx.1
  obtain ⟨d', hd', L', D1', fS', nS', v', g, fr, J', hn, hfS, hnS, hL0, hLm, hL8, hD18, hL1, hrow,
    ⟨hR0, hal, hF', hFF, -, -, hct, -⟩, hwn, -, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hC
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
  obtain ⟨w, fi, -, -, hmem, hcx'⟩ := hs2 j d hd
  have hframe : (FC).cx.frame = fS' := by
    rw [hcx']; exact hrow _ _ hmem rfl (by show Scc.Lower.Names.user d.name = _; rw [hn])
  have hpN := (HS).zb
  have hlo0 : -D1' ≤ -((FC).cx.frame : Int) := by rw [hframe]; omega
  have hhi : (0 : Int) ≤ 0 := Int.le_refl _
  have hs' : (Scc.Lower.setupOf p).isSome = true := by rw [hty]; rfl
  have hsw := (setupIn_sw_eq h (tail_setup_of_accepted2AF h HS hs') (rtCodeOkS_setupWords2AF h HS hs')).1
  have hZ := setupMC_Z _ hsw
  have hFO : ∀ m, F m → StackOff (rS0 (Ly))
      ((swR v' (-L') 0).callee (-(setupMC (setupWords2 p)).Z.toInt) (-D1') 0) m := by
    intro m hm
    obtain ⟨⟨⟨hv, -⟩, hoff⟩, hcc⟩ := hFF m hm
    subst hv
    have hok : (swR (stacksA (Ly).lab + 0#64 + 16384#64) (-L') 0).OK := by
      rw [Spike.Lib.A64.Rt.stacksA_lab0]; exact Spike.Lib.A64.Rt.rt_hokD _ hL0 hLm
    have h8 : (swR (stacksA (Ly).lab + 0#64 + 16384#64) (-L') 0).base.toNat % 8 = 0 := by
      show (stacksA (Ly).lab + 0#64 + 16384#64).toNat % 8 = 0
      rw [Spike.Lib.A64.Rt.stacksA_lab0]; have := Spike.Lib.A64.Rt.rt_h16 (Ly); omega
    exact Spike.Lib.A64.Flow.Ret0.Inst.stackOff_callee hok h8 (by show (-L') % 8 = 0; omega)
      (by show (0 : Int) % 8 = 0; rfl)
      (by show -L' ≤ _; omega) (by omega) (by show _ < (0 : Int); omega) (by omega) hoff hcc
  have hc := Spike.Lib.A64.Rt.ctrZ_ofPlaceOK h
  haveI : Kraken.Executable.ValidLayout (Ly).exe := (Ly).valid
  obtain ⟨-, -, -, -, hH, hCt, hU, hO, hCl, -⟩ := msOfAX_fields (Λ := (Ly).Λ) (μ := Spike.Lib.A64.PhRec.μ (Ly))
    (p := p) (rd := Spike.Lib.LowerNode.IsNum) (G := Spike.Lib.A64.PhRec.GOf Ly M0)
    (own := fun s _ => Spike.Lib.A64.PhRec.own (Ly) s)
    (ar := arOf (Ly).Λ) (I := IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (lbl := L) (lsize := ls)
    (fs := [fr]) (ab2 p (Ly).lab)
  rw [hBl j d hd]
  exact allocW2At_ofV (ownOf := Spike.Lib.A64.PhRec.ownOf (Ly))
    (Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (Scc.Lower.imms2Of p) (rS := rS0 (Ly))) (allocIn_of_placeOKAt h)
    (Spike.Lib.A64.Rt.allocPhOk_ofPlaceOK h (Scc.Lower.imms2Of p))
    (Spike.Lib.A64.Rt.allocAbOk_ofPlaceOK h (Scc.Lower.imms2Of p)) (printIn_of_placeOKAt h)
    (abortIn_of_placeOKAt h) (fun _ => rfl) (FC).hf (FC).h1 (FC).h16 hR0 hal
    (by show (-D1') % 8 = 0; omega) (by show (0 : Int) % 8 = 0; rfl)
    (by show -D1' ≤ -((FC).cx.frame : Int) + -160 - 48; rw [hframe]; omega) hhi hF'
    (Spike.Lib.A64.Rt.rS0_sub _) (Spike.Lib.A64.Rt.fitS_of_sub _ (Spike.Lib.A64.Rt.rS0_sub _)) hFO hpN hJ
    hR (fun s _ => (framesPlaced_setupF h HS hty hct s).imp fun _ hB =>
      FramesPlacedInI.mono_lbl (fun _ _ h0 => by cases h0) hB)
    (fun _ _ hr => regionOff_of_rsOf (FC).hf hlo0 hhi hr)
    (fun q hq a ha => hmem_arOf h hc hwn hH hCl hCt hU hO q hq a (by rw [hCt, hU, hCl]; exact ha))
    (hno_arOf h (imms2Me Λ p) hH hO) (hlt_arOf h hc) (h64_arOf h hc)
    hsz_arOfL
    (fun x cn τ e hT => (Spike.Lib.LowerNode.newBufK_of_accepted3a hp hd hT).1)
    (fun _ hc0 => FrOk2.runM hpN hc0 (FrOk2.step hpN (hct.step []) (hf0_start2A hty _)))
    (fun c0 pc kk x cn τ e env n lits cs bufs tk kv en em hh hc0 hT hfr hat hco hhd hpt =>
      allocPtV_ofCxOkSLF h hp Fm hlcx hBl hs2 hty hobj E hJ hR hd hcx hc0 hT hfr hat hco hhd hpt)

/-- **At a landings' context with no records** (`allocW2AtL_ofCxOkSF` at
`CxOkS3.bot`), at any walk predicate `T` within the block's tails. -/
theorem allocW2AtL_ofCxOkHF (hp : Scc.Lower.Accepted3a p = true) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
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
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hobj : Scc.Obj.nShift cfg.layout.obj < 22) (E : Entry) {J : InvS} (hJ : StJ J) {L : Lbl} {ls : Lsize}
    (hR : Reach (Ar) (fun _ => none) (fun _ => 0) L ls) {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d)
    {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64}
    {G0 : Ctl → Prop} {Ab' : FragS isaLSE2} (hC : CxOkHF h (FCRr) j R F fs fp ra tp G0 Ab')
    (hB : BotH h ⟨j, R, F, fp, ra, tp, G0⟩ fs) {T : Expr → Prop} (hT : ∀ t, T t → TailAt2 p j t) :
    AllocW2At p L ls (FC).lcx (FC).cx (CD ra) ((FC).Bl ra)
      (fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum
        (Spike.Lib.A64.PhRec.GOf Ly M0) (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly))
        (arOf (Ly).Λ) (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) (fun _ => True) (Ab (Ly).lab) lbl lsize
        s c fs)
      (KT) (Ly).exe (Ly).endPc R F (MSX J L ls) fp ra tp G0 (imms2Me Λ p) T (RetLk d.retTy) :=
  AllocW2At.monoT hT (allocW2AtL_ofCxOkSF h hp Fm hlcx hBl hs2 hty hobj E hJ hR hd (CxOkS3.bot hC hB))

end Assembled

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.hstubLF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.hstubLF

/-- info: 'Spike.Lib.LowerA64.allocPtV_ofCxOkSLF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.allocPtV_ofCxOkSLF

/-- info: 'Spike.Lib.LowerA64.allocW2AtL_ofCxOkSF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.allocW2AtL_ofCxOkSF

/-- info: 'Spike.Lib.LowerA64.allocW2AtL_ofCxOkHF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.allocW2AtL_ofCxOkHF
