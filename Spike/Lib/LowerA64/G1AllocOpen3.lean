/-
**The allocator's `W2` instance at the setup frame, for any `Accepted3a`
program, at a code facts family** (AArch64): `Spike/Lib/LowerA64/G1AllocOpen.lean`
at a family `Fm` of `FnCode3` code facts (the setup block's `FnCode2` by
`rodata_noTail3`), the landings `ElGF` (`ElA3`, `CxOkHF`), the program facts
`SFacts`.

- `OpenAPtVF`, `cxLB_hAW_noneVF`: `OpenAPtV`, `cxLB_hAW_noneV` at `Fm`;
- `ElGF`: `ElH` at `Fm` and a chooser of the setup block's `FnCode2`;
- `openAPtVF_of`, `openAWFF_of`: `openAPtV_of_accepted2`,
  `openAHA_of_accepted2` for `Accepted3a` at `Fm`.
-/
import Spike.Lib.LowerA64.G1AllocOpen
import Spike.Lib.LowerA64.G1SetupCx
import Spike.Lib.LowerA64.G1AllocPt3
import Spike.Lib.LowerA64.H1InLandA
import Spike.Lib.LowerA64.BodyPt3
import Spike.Lib.Src.MainPrint3
import Spike.Test.A64Hello1CxOkH
import Spike.Test.A64Hello1AllocStubH

namespace Spike.Lib.LowerA64

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64 Scc.Cert.WideA64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib (Region)
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow
open Spike.Lib.A64.Flow.Ret0
open Spike.Lib.A64.Rt (setupMC rS0 arOf swFSL rtF)
open Spike.Lib.A64.WriteAb (Ab)
open Spike.Lib.LowerNode (FrOk2 setupWords2 compiled2 TailAt2 imms2Me rodata_noTail3)
open Spike.Lib.A64.Flow.Ret0 (WcG CallerCells limA)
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
/-- `MSAt` at `Closed2AtA`'s instance (the nodes' abort `ab2`). -/
local notation "MSS" J:max =>
  MSAt h (imms2Me Λ p) p Spike.Lib.LowerNode.IsNum J (ab2 p (Ly).lab) (fun _ => 0)

set_option hygiene false in
/-- **The start's frame condition** (`Closed2AtWA`'s). -/
local notation "WNF" => fun m => Spike.Lib.DmemPriv.WordsNone (Ly).Λ (MachineData.dmem m) ∧ rtF (Ly) m

set_option hygiene false in
/-- The frame invariant `J` holds at the starts (`StartsSA` at `WNF`). -/
local notation "StJ" J:max => ∀ L ls, Reach (Ar) (fun _ => none) (fun _ => 0) L ls →
  ∀ s c fs, StartsSA h E (WNF) El Dt (ab2 p (Ly).lab) L ls s c fs → J L ls s c fs

set_option hygiene false in
/-- The program's start control (`S0A`'s). -/
local notation "C0" => (⟨(th02 p (meW2 (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)))).term,
  (th02 p (meW2 (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)))).env, none⟩ : Ctl)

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
/-- The switch region's frame condition with `WordsNone`, below the top `v`. -/
local notation "FS" v:max => fun m => Spike.Lib.DmemPriv.WordsNone (Ly).Λ (MachineData.dmem m) ∧
  swFSL L (rS0 (Ly)) (TOP) (limA (TP0)) v m

set_option hygiene false in
/-- The setup call's callee region. -/
local notation "RC" => (swR v (-L) 0).callee (-(setupMC (setupWords2 p)).Z.toInt) (-D1) 0

set_option hygiene false in
set_option linter.unusedVariables false in
/-- The ghosts at the setup frame. -/
local notation "GR" g:max fr:max => fun c => Spike.Lib.FrameRunM p (g.c0, [fr]) (c, [fr])

set_option hygiene false in
/-- The setup call's segment's premises at `FS` with `WordsNone` (`OpenAWFF`'s `PREF`). -/
local notation "PREF" F':max g:max fr:max => (RC).OK ∧ (RC).base.toNat % 16 = 0 ∧ FStable (RC) F' ∧
  (∀ m, F' m → (FS v) m ∧ CallerCells (swR v (-L) 0) (-(setupMC (setupWords2 p)).Z.toInt) (-D1) 0 m) ∧
  g.ra = ((Ly).lab (setupMC (setupWords2 p)).e0 + 4).toBitVec ∧ g.tp = TP0 ∧
  Spike.Lib.A64.Flow.CallTo p C0 g.c0 fr ∧ (RC).base = g.sp

set_option hygiene false in
/-- The stack records' bottom keys at the setup frame (`SetupBot` at `FS`
with `WordsNone`). -/
local notation "SB" J:max v:max D1:max fS:max => fun k fs =>
  SetupBot p (Ly).lab ((MSS J) []) (Ly).exe (Ly).endPc (swR v (-L) 0) (FS v)
    (setupMC (setupWords2 p)) D1 (Int64.ofInt fS) ⟨TOP, TP0, C0⟩ (X0) k fs

set_option hygiene false in
/-- The `j`th block's code facts (`Fm`'s). -/
local notation "FC" => Fm j d hd

set_option linter.unusedVariables false in
/-- **`OpenAPtV` at a code facts family `Fm`** (`allocW2At_ofV`'s per-allocation
premise at `OpenAWFF`'s instance, at every choice of the bounds): `AllocPtV`
at each allocation of the setup frame's walk. -/
def OpenAPtVF (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d)
    (E : Entry) (El : Lbl → Lsize → WeakMem.AllocLabel → Nat → Nat → FragS isaLSE2) (Dt : State → Prop) : Prop :=
  ∀ (L D1 D2 : Int) (lS lM : String) (fS nS fM nM : Nat),
    Bounds2A cfg p (Ly) L D1 D2 lS lM fS nS fM nM →
    ∀ J : InvS, StJ J → ∀ (v : BitVec 64) j d (hd : (compiled2 p)[j]? = some d), d.name = "rodata" →
      ∀ (F' : MachineData → Prop) (g : WcG) (fr : TermRun.Frame), PREF F' g fr →
        (SB J v D1 fS) ⟨j, RC, F', g.fp, g.ra, TP0, GR g fr⟩ [fr] →
        ∀ (c0 : Ctl) (pc : Int64) (kk : Nat) (x : String) (cn : At) (τ : Ty) (e : Expr)
          (env : Scc.Lower.Env) (n : Nat) (lits : List (String × Scc.Lower.LitV)) (cs bufs : List (String × Nat))
          (tk : Ty) (kv : UInt64) (en em hh : Nat), (GR g fr) c0 → TailAt2 p j (.let_ x (.newBuf cn τ) e) →
          Spike.Lib.LowerNode.Fresh env n → Scc.Lower.Inv.atomV env cn = some (tk, [.imm kv]) →
          Spike.Lib.LowerShape.countsO (FC).lcx.obj τ = some (en, em) →
          Scc.Obj.header0 (FC).lcx.obj .array en em = some hh →
          PtC2 (FC).lcx (FC).cx
            (CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab (Int64.ofBitVec g.ra))
            (BlC2L OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab (FC).cx
              (Int64.ofBitVec g.ra))
            (_root_.Executable.labels (Ly).exe).label (imms2Me Λ p) (TailAt2 p j) (RetLk d.retTy) kk pc env n lits
            cs bufs (.let_ x (.newBuf cn τ) e) →
          AllocPtV (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum (Spike.Lib.A64.PhRec.GOf Ly M0)
            (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly)) (arOf (Ly).Λ)
            (fun _ => none) (fun _ => 0) (S0A h E (WNF)) El J (ab2 p (Ly).lab) Dt (LY0).lab
            ((Ly).lab StackTake.siteL) (fun _ => none) (fun _ => 0) [fr] (Ly).exe (Ly).endPc (RC) F' (FC).cx
            g.fp g.ra (TP0) c0 pc x cn τ e env lits cs bufs hh kv
            (Spike.Lib.LowerShape.unitsOf ((Scc.Frontend.words τ).getD (en + em)) kv)

/-- **`OpenAWFF` from `OpenAPtVF`** (`cxLB_hAW_noneV` at a code facts family
`Fm`, the program facts `SFacts`, the frame by `hs2`, the calls by `hBl`; the
elements one word by `hTn`). -/
theorem cxLB_hAW_noneVF (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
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
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).cx (Int64.ofBitVec ra))
    (hTn : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      ∀ x cn τ e, TailAt2 p j (.let_ x (.newBuf cn τ) e) → Scc.Lower.elem2 τ = true)
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    {E : Entry} {El : Lbl → Lsize → WeakMem.AllocLabel → Nat → Nat → FragS isaLSE2} {Dt : State → Prop}
    (HA : OpenAPtVF h Fm E El Dt) : OpenAWFF h Fm E El Dt := by
  intro L D1 D2 lS lM fS nS fM nM hB J hJ v j d hd hn F' g fr hP hSB
  have HP := HA L D1 D2 lS lM fS nS fM nM hB J hJ v j d hd hn F' g fr hP hSB
  obtain ⟨-, hfS, -, hnS, -, -, -, -, hrow, -, hL0, hLm, hL8, hD10, hD18, -, -, hL1, -, -, -, -, -⟩ := id hB
  obtain ⟨hR0, hal, hF', hFF, -, -, hct, -⟩ := id hP
  have hwn : ∀ m, F' m → Spike.Lib.DmemPriv.WordsNone (Ly).Λ m.dmem := fun m hm => (hFF m hm).1.1
  obtain ⟨w, fi, -, -, hmem, hcx⟩ := hs2 j d hd
  have hframe : (FC).cx.frame = fS := by
    rw [hcx]; exact hrow _ _ hmem rfl (by show Scc.Lower.Names.user d.name = _; rw [hn])
  have hpN := H.zb
  have hlo0 : -D1 ≤ -((FC).cx.frame : Int) := by rw [hframe]; omega
  have hhi : (0 : Int) ≤ 0 := Int.le_refl _
  have hs' : (Scc.Lower.setupOf p).isSome = true := by rw [hty]; rfl
  have hsw := (setupIn_sw_eq h (tail_setup_of_accepted2AF h H hs') (rtCodeOkS_setupWords2AF h H hs')).1
  have hZ := setupMC_Z _ hsw
  have hFO : ∀ m, F' m → StackOff (rS0 (Ly)) (RC) m := by
    intro m hm
    obtain ⟨⟨-, ⟨hv, -⟩, hoff⟩, hcc⟩ := hFF m hm
    subst hv
    have hok : (swR (TOP) (-L) 0).OK := by
      rw [Spike.Lib.A64.Rt.stacksA_lab0]; exact Spike.Lib.A64.Rt.rt_hokD _ hL0 hLm
    have h8 : (swR (TOP) (-L) 0).base.toNat % 8 = 0 := by
      show (TOP).toNat % 8 = 0
      rw [Spike.Lib.A64.Rt.stacksA_lab0]; have := Spike.Lib.A64.Rt.rt_h16 (Ly); omega
    exact Spike.Lib.A64.Flow.Ret0.Inst.stackOff_callee hok h8 (by show (-L) % 8 = 0; omega)
      (by show (0 : Int) % 8 = 0; rfl)
      (by show -L ≤ _; omega) (by omega) (by show _ < (0 : Int); omega) (by omega) hoff hcc
  have hc := Spike.Lib.A64.Rt.ctrZ_ofPlaceOK h
  haveI : Kraken.Executable.ValidLayout (Ly).exe := (Ly).valid
  obtain ⟨-, -, -, -, hH, hCt, hU, hO, hCl, -⟩ := msOfAX_fields (Λ := (Ly).Λ) (μ := Spike.Lib.A64.PhRec.μ (Ly))
    (p := p) (rd := Spike.Lib.LowerNode.IsNum) (G := G2 h p) (own := fun s _ => Spike.Lib.A64.PhRec.own (Ly) s)
    (ar := Ar) (I := IN (Ar) (fun _ => none) (fun _ => 0) J) (lbl := fun _ => none) (lsize := fun _ => 0)
    (fs := [fr]) (ab2 p (Ly).lab)
  rw [hBl j d hd]
  exact allocW2At_ofV (ownOf := Spike.Lib.A64.PhRec.ownOf (Ly))
    (Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (Scc.Lower.imms2Of p) (rS := rS0 (Ly))) (allocIn_of_placeOKAt h)
    (Spike.Lib.A64.Rt.allocPhOk_ofPlaceOK h (Scc.Lower.imms2Of p))
    (Spike.Lib.A64.Rt.allocAbOk_ofPlaceOK h (Scc.Lower.imms2Of p)) (printIn_of_placeOKAt h)
    (abortIn_of_placeOKAt h) (fun _ => rfl) (FC).hf (FC).h1 (FC).h16 hR0 hal
    (by show (-D1) % 8 = 0; omega) (by show (0 : Int) % 8 = 0; rfl)
    (by show -D1 ≤ -((FC).cx.frame : Int) + -160 - 48; rw [hframe]; omega) hhi hF'
    (Spike.Lib.A64.Rt.rS0_sub _) (Spike.Lib.A64.Rt.fitS_of_sub _ (Spike.Lib.A64.Rt.rS0_sub _)) hFO hpN hJ
    Reach.base (fun s _ => framesPlaced_setupF h H hty hct s)
    (fun _ _ hr => regionOff_of_rsOf (FC).hf hlo0 hhi hr)
    (fun q hq a ha => hmem_arOf h hc hwn hH hCl hCt hU hO q hq a (by rw [hCt, hU, hCl]; exact ha))
    (hno_arOf h (imms2Me Λ p) hH hO) (hlt_arOf h hc) (h64_arOf h hc)
    (fun _ _ _ _ _ hl => nomatch hl) (hTn j d hd)
    (fun _ hc0 => FrOk2.runM hpN hc0 (FrOk2.step hpN (hct.step []) (hf0_start2A hty _))) HP

/-- **The landings' states at the setup frame's context, at a code facts
family** `Fm` (`ElH`'s: `ElA3` at `Fm`, the context `CxOkHF` at a chooser
`FCr` of the setup block's `FnCode2`, the bottom keys `BotH`). -/
def ElGF (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d)
    (FCr : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d → d.name = "rodata" →
      FnCode2 (LY0).exe (LY0).prog (LY0).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY0
            (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d) :
    Lbl → Lsize → WeakMem.AllocLabel → Nat → Nat → FragS isaLSE2 :=
  ElA3 h Fm (CxOkHF h FCr) (BotH h)

/-- **`OpenAPtVF` at any `Accepted3a` program** (`openAPtV_of_accepted2` at a
code facts family `Fm` with its lowering context, calls and lowering, `hlcx`,
`hBl`, `hs2`; the setup block's `FnCode2` by `rodata_noTail3`; the landings
`ElGF`, the write tail `fun _ => True`), when the object layout's count field
ends below bit `22` (`hobj`): the walk fields by `allocPt_of_accepted3a`, `hms`
by `mOf_header_elem2`, `hstub` by `hello1_hstubAF`, and `hxa`, `hxaF` by
`landStk_hxa3` at the setup frame's context `CxOkHF` with no records. -/
theorem openAPtVF_of (hp : Scc.Lower.Accepted3a p = true) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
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
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty) (hobj : Scc.Obj.nShift cfg.layout.obj < 22) (E : Entry) :
    OpenAPtVF h Fm E (ElGF h Fm (fun j d hd hn => FnCode3.toC2 (Fm j d hd) (rodata_noTail3 hp hd hn hty)))
      (fun _ => True) := by
  have H := Spike.Lib.LowerNode.SFacts.ofAcc3a hp
  intro L D1 D2 lS lM fS nS fM nM hB J hJ v j d hd hn F' g fr hP hSB c0 pc kk x cn τ e env n lits cs
    bufs tk kv en em hh hc0 hT hfr hat hco hhd hpt
  have hc := Spike.Lib.A64.Rt.ctrZ_ofPlaceOK h
  obtain ⟨-, hfS, -, hnS, -, -, -, -, hrow, -, hL0, hLm, hL8, -, hD18, -, -, hL1, -, -, -, -, -⟩ := id hB
  obtain ⟨hR0, hal, hF', hFF, hgra, htp, hct, hbase⟩ := id hP
  -- the setup frame's context with no records: its key the setup frame's bottom key
  have hC : CxOkHF h (fun j d hd hn => FnCode3.toC2 (Fm j d hd) (rodata_noTail3 hp hd hn hty)) j (RC) F' [fr]
      g.fp g.ra (TP0) (GR g fr)
      (AbU2 p (MSS J) (fun _ => none) (FnCode3.toC2 (FC) (rodata_noTail3 hp hd hn hty)) (RC) F' [fr] g.fp g.ra
        (GR g fr)) :=
    ⟨d, hd, L, D1, fS, nS, v, g, fr, J, hn, hfS, hnS, hL0, hLm, hL8, hD18, hL1, hrow,
      ⟨hR0, hal, hF', fun m hm => ⟨(hFF m hm).1.2, (hFF m hm).2⟩, hgra, htp, hct, hbase⟩,
      fun m hm => (hFF m hm).1.1, hSB, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcx : CxOkS3 (p := p) (lbl := fun _ => none) (lsize := fun _ => 0)
      Fm (CxOkHF h (fun j d hd hn => FnCode3.toC2 (Fm j d hd) (rodata_noTail3 hp hd hn hty))) (BotH h) j (RC)
      F' [fr] g.fp g.ra (TP0) (GR g fr)
      (AbU2 p (MSS J) (fun _ => none) (FnCode3.toC2 (FC) (rodata_noTail3 hp hd hn hty)) (RC) F' [fr] g.fp g.ra
        (GR g fr)) :=
    CxOkS3.bot hC ⟨⟨J, L, D1, fS, v, D2, lS, lM, nS, fM, nM, hB, hSB⟩, d, hd, hn⟩
  -- the setup call's return address has the phase anchor's phase
  have hra : Spike.Lib.A64.PhRec.ph (LY0) (Int64.ofBitVec g.ra).toBitVec.toNat =
      Spike.Lib.A64.PhRec.ph (LY0)
        (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat := by
    rw [hgra]
    exact raOk_setup _ _
  -- the allocation a resumption point of the block's code
  have hpt' : BodyPtW3 (FC) g.ra pc (.let_ x (.newBuf cn τ) e) env n lits cs bufs := by
    obtain ⟨l, k, r, h1, h2, h3, h4, h5, h6, h7⟩ := hpt
    unfold BodyPtW3
    rw [hBl j d hd]
    exact ⟨l, k, r, kk, h1, hfr, h2, h3, h4, h5, h6, h7⟩
  have he2 := (Spike.Lib.LowerNode.newBufK_of_accepted3a hp hd hT).1
  have W := allocPt_of_accepted3a Λ (Ly).Λ p hp j d hd _ _ _ _ _ _ kk pc env n lits cs bufs x cn τ e tk kv en em
    [fr] hat hco hpt (List.cons_ne_nil _ _)
  refine { toAllocPtWk := AllocPtWk.ofAr W, hms := ?hms, hxa := ?hxa, hxaF := ?hxaF, hstub := ?hstub }
  case hms =>
    intro q _ hτ hh'
    have hm : (Spike.Lib.A64.Alloc.mOf q.h).toNat = 0 := by
      rw [hh']
      exact mOf_header_elem2 hobj he2 (by rw [hlcx j d hd] at hco; exact hco)
        (by rw [hlcx j d hd] at hhd; exact hhd)
    have hq : ∃ us, TermRun.accs (TermRun.close [] q.τ) = some us := by rw [hτ]; exact W.hacc
    exact callMsOK_arOf h hc Entry.linux _ (gOf_ctr_arOf h _ _) (gOf_heap_arOf h _ _) hq hm
  case hxa =>
    intro la hla
    exact landStk_hxa3 (Spike.Lib.A64.Rt.arOf_ok h hc) (startsN_of_startsS hJ) Spike.Lib.AllocReach.Reach.base
      hd hcx hra hc0 hpt' ⟨tk, en, em, hat, hco, hhd, rfl⟩ hla (arOf_units_fit _)
  case hxaF =>
    intro la hla q hq J' hJ' l b w s c hl hAt htp
    exact landStk_hxa3 (J := J') (Spike.Lib.A64.Rt.arOf_ok h hc) hJ' Spike.Lib.AllocReach.Reach.base hd hcx hra
      hc0 hpt' ⟨tk, en, em, hat, hco, hhd, rfl⟩ hla (arOf_units_fit _) ⟨q, callOK_msOfAX hq⟩ _ (fun m hm => hm.1)
      (fun m hm => allocCtx_msOfAX hm.2.2) l b w s c hl hAt htp
  case hstub =>
    exact hello1_hstubAF h H hty (fun j d hd hn => FnCode3.toC2 (Fm j d hd) (rodata_noTail3 hp hd hn hty))
      (fun j d hd hn fS hrow => by
        obtain ⟨w, fi, -, -, hmem, hcx'⟩ := hs2 j d hd
        show (Fm j d hd).cx.frame = fS
        rw [hcx']; exact hrow _ _ hmem rfl (by show Scc.Lower.Names.user d.name = _; rw [hn]))
      hd hn hC he2 hpt

/-- **The allocator's `W2` instance at the setup frame of any `Accepted3a`
program, at a code facts family** (`OpenAWFF` at the landings `ElGF` and
the write tail `fun _ => True`): `cxLB_hAW_noneVF` at `openAPtVF_of`. -/
theorem openAWFF_of (hp : Scc.Lower.Accepted3a p = true) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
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
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty) (hobj : Scc.Obj.nShift cfg.layout.obj < 22) (E : Entry) :
    OpenAWFF h Fm E (ElGF h Fm (fun j d hd hn => FnCode3.toC2 (Fm j d hd) (rodata_noTail3 hp hd hn hty)))
      (fun _ => True) :=
  cxLB_hAW_noneVF h Fm (Spike.Lib.LowerNode.SFacts.ofAcc3a hp) hs2 hBl
    (fun _ _ hd _ _ _ _ hT => (Spike.Lib.LowerNode.newBufK_of_accepted3a hp hd hT).1) hty
    (openAPtVF_of h hp Fm hlcx hBl hs2 hty hobj E)

end Assembled

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.cxLB_hAW_noneVF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.cxLB_hAW_noneVF

/-- info: 'Spike.Lib.LowerA64.openAPtVF_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.openAPtVF_of

/-- info: 'Spike.Lib.LowerA64.openAWFF_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.openAWFF_of
