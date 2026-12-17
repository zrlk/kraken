/-
**The setup call's open premises for any `Accepted2` program with a setup
block** (x86-64; the twin of `Spike/Lib/LowerA64/G1SetupOpen.lean`):
`OpenSG` (`Spike/Lib/LowerX64/G1SetupHS.lean`) at the generic base context
`CxG2` (`Spike/Lib/LowerX64/G1FnSpec.lean`), so the setup call's `hS`
(`HSBVF`) for any such program.

At each choice of the bounds and the setup block `rodata`:

- the setup function's segment: `FnSpecC2At` at the setup frame's bottom
  keys (the program-wide function segment, a premise `HF`);
- the base context at the setup frame: `CxG2` with the aborts' fragment
  `AbG2` itself, its core by `cxCore2_setup`
  (`Spike/Lib/LowerX64/G1SetupCx.lean`; the allocator's `W2` instance from
  `OpenAWF`, a premise `HA`), the abort node's states the first kind of
  `AbG2`'s, and `AbG2` never ending by `abG2_seg`
  (`Spike/Lib/LowerX64/G1AbG2.lean`; the room `Room2OwnStmt` and the abort
  stubs' write tails premises);
- the construct blocks' targets off the write abort: `hTg_of_tgOkB` at the
  branch-target check `tgOkB`.

- `openSG_of_accepted2`: `OpenSG` from these;
- `hSBVF_of_accepted2`: `HSBVF` from them (`hSBVF_ofOpenSG`);
- `hSBVF_of_accepted2H`: `HSBVF` at the landings `ElG` and the write tail
  `fun _ => True`, `OpenAWF` by `openAWF_of_accepted2` (`hobj`).
-/
import Spike.Lib.LowerX64.G1SetupCx
import Spike.Lib.LowerX64.G1AbG2
import Spike.Lib.LowerX64.G1AllocOpen
import Spike.Lib.LowerX64.G1MainSeg3L
import Spike.Lib.LowerX64.FnCode3Me

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Sem Scc.Sem.X64 Scc.Cert.WideX64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Spike.Lib (Region FrameRun EnvSmall)
open Spike.Lib.Consumer1 Spike.Lib.X64Consumer Spike.Lib.X64ConsumerS Spike.Lib.X64ConsumerA
open Spike.Lib.X64 (swR FStable At)
open Spike.Lib.X64.Flow.Ret0
open Spike.Lib.X64.Flow.Ret0 (LimOk WcG CallerCells limA)
open Spike.Lib.X64.Rt (SetupCallWSB SetupGF swFSL rS0 rtF setupMC arOf)
open Spike.Lib.X64.WriteAb (Ab)
open Spike.Lib.LowerNode (FrOk2 ZBad setupWords2 compiled2 addFreeT TailAt2 imms2Me)
open Spike.Lib.AllocReach (Reach IN)

section Assembled

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  {sizes : List Nat} {labelOffs : List (String × Nat)}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.X64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates (`fnCode2OfP`'s). -/
local notation "LY0" => Spike.Lib.X64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The output. -/
local notation "OUT" => Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs

set_option hygiene false in
/-- The allocator's arena of the output. -/
local notation "Ar" => Spike.Lib.X64.Rt.arOf (lay2 Λ p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)

set_option hygiene false in
/-- The canonical load's memory of the output. -/
local notation "M0" => Spike.Lib.X64.PhRec.m0Of (Ly).Λ OP
  (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs).secs

set_option hygiene false in
/-- The program's start control (`S0X`'s). -/
local notation "C0" => (⟨(th02 p (meW2 (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs))).term,
  (th02 p (meW2 (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs))).env, none⟩ : Ctl)

set_option hygiene false in
/-- `W2At` at `Closed2At`'s instance. -/
local notation "W2S" J:max => W2At h (imms2Me Λ p) p Spike.Lib.LowerNode.IsNum (rS0 (Ly)) J Dt (fun _ => 0)

set_option hygiene false in
/-- `MSAt` at `Closed2At`'s instance (the nodes' abort `ab2`). -/
local notation "MSS" J:max =>
  MSAt h (imms2Me Λ p) p Spike.Lib.LowerNode.IsNum J (ab2 p (Ly).lab) (fun _ => 0)

set_option hygiene false in
/-- **The start's frame condition**: the runtime's words unloaded and no
heap or image word loaded (`Closed2AtW`'s). -/
local notation "WNF" => fun m => Spike.Lib.DmemPriv.WordsNone (Ly).Λ (MachineData.dmem m) ∧ rtF (Ly) m

set_option hygiene false in
/-- The frame invariant `J` holds at the starts (`StartsSX` at `WNF`). -/
local notation "StJ" J:max => ∀ L ls, Reach (Ar) (fun _ => none) (fun _ => 0) L ls →
  ∀ s c fs, StartsSX h E (WNF) El Dt (ab2 p (Ly).lab) L ls s c fs → J L ls s c fs

set_option hygiene false in
/-- The switch region at depth `L`, below the top `v`. -/
local notation "RS" v:max => ((swR v (-L) 0).callee (-8 - 0) (8 - L) 8)

set_option hygiene false in
/-- The switch region's frame condition with `WordsNone`, below the top
`v` (`X64Hello1ClosedBVBF`'s). -/
local notation "FS" v:max => (fun m => (Spike.Lib.DmemPriv.WordsNone (Ly).Λ m.dmem ∧
  swFSL L (rS0 (Ly)) (stacksA (Ly).lab + 0#64 + 16384#64) (limA (tpOf (pinA (Ly).lab + 0#64 + 8#64))) v m) ∧
  CallerCells (swR v (-L) 0) (-8 - 0) (8 - L) 8 m)

set_option hygiene false in
/-- The first TCB. -/
local notation "TP0" => tpOf (pinA (Ly).lab + 0#64 + 8#64)

set_option hygiene false in
/-- The first stack's top. -/
local notation "TOP" => stacksA (Ly).lab + 0#64 + 16384#64

set_option hygiene false in
/-- The setup call's callee region. -/
local notation "RC" => (RS v).callee (-8 - (setupMC (setupWords2 p)).Z.toInt - 8 - 0) (-D1) 8

set_option hygiene false in
/-- The take's outside moves. -/
local notation "KT" => TakeK ((Ly).lab StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
set_option linter.unusedVariables false in
/-- The setup call's segment's premises at the callee's frame condition
`F'`, ghost `g` and frame `fr` (`X64Hello1HS`'s `PRE` at `FS` with
`WordsNone`). -/
local notation "PREF" F':max g:max fr:max => (RC).OK ∧ FStable (RC) F' ∧
  (∀ m, F' m → (FS v) m ∧ CallerCells (RS v) (-8 - (setupMC (setupWords2 p)).Z.toInt - 8 - 0) (-D1) 8 m) ∧
  g.ra = ((Ly).lab (setupMC (setupWords2 p)).sp0).toBitVec ∧ g.tp = TP0 ∧
  Spike.Lib.X64.Flow.CallTo p C0 g.c0 fr ∧ (RC).base = g.sp

set_option hygiene false in
set_option linter.unusedVariables false in
/-- The ghosts at the setup frame: the controls a frame run reaches from
the callee's entry `g.c0` at the frames `[fr]`. -/
local notation "GR" g:max fr:max => fun c => Spike.Lib.FrameRunM p (g.c0, [fr]) (c, [fr])

set_option hygiene false in
/-- The stack records' bottom keys at the setup frame (`SetupBot` at `FS`
with `WordsNone`). -/
local notation "SB" J:max v:max D1:max fS:max => fun k fs =>
  SetupBot p (Ly).lab ((MSS J) []) (RS v) (FS v) (setupMC (setupWords2 p)) D1 (Int64.ofInt fS)
    ⟨TOP - 8#64, TP0, C0⟩ (TP0).toBitVec k fs

/-- **`OpenSG` for any `Accepted2` program with a setup block** at the
contexts `CxG2` (see the module docstring): the program-wide function
segment at every family and bottom keys (`HF`), the allocator's `W2`
instance (`HA`), the room covering each block's frame and slack
(`hRo`), the branch-target check (`hTgB`), the configuration's need check
(`hcfg`) and the abort stubs' write tails (`hDtO`, `hDtW`, `hDtH`). -/
theorem openSG_of_accepted2 (hp : Scc.Lower.Accepted2 p = true) {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hcfg : CfgNeedOk pcfg = true)
    (hTgB : tgOkB (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)) = true)
    (hRo : Room2OwnStmt h hp) {E : Entry} {El : Lbl → Lsize → WeakMem.AllocLabel → Nat → Nat → FragS isa}
    {Dt : State → Prop} (HF : ∀ J Bot, FnSpecC2At h hp Dt J Bot) (HA : OpenAWF h hp E El Dt)
    (hDtO : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.overflow c .sys) s c' → Dt s)
    (hDtW : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.write c .sys) s c' → Dt s)
    (hDtH : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.heap c .sys) s c' → Dt s) :
    OpenSG h hp E El Dt := by
  intro L D1 D2 lS lM fS nS fM nM hB J hJ j d hd hn
  refine ⟨CxG2 h hp Dt J, { hs := HF J _ j d hd, hcx := ?_, hTg := ?_ }⟩
  · intro F' g fr hP hSB
    have hC := cxCore2_setup h hp hty hcfg hB J rfl hd hn hP
      (HA L D1 D2 lS lM fS nS fM nM hB J hJ j d hd hn _ rfl F' g fr hP hSB)
    exact ⟨AbG2 h hp Dt J, ⟨⟨hC, fun _ _ _ h' => h'⟩, List.cons_ne_nil _ _⟩,
      fun _ _ _ hA => ⟨j, d, hd, _, F', [fr], g.fp, g.ra, _, _, hC, .inl hA⟩,
      abG2_seg h hp hRo J hDtO hDtW hDtH⟩
  · exact hTg_of_tgOkB hTgB (fun _ _ h' => h') (Ly).lab

/-- **The setup call's `hS` for any `Accepted2` program with a setup
block** (`hSBVF_ofOpenSG` at `openSG_of_accepted2`). -/
theorem hSBVF_of_accepted2 (hp : Scc.Lower.Accepted2 p = true) {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hcfg : CfgNeedOk pcfg = true)
    (hTgB : tgOkB (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)) = true)
    (hRo : Room2OwnStmt h hp) {E : Entry} {El : Lbl → Lsize → WeakMem.AllocLabel → Nat → Nat → FragS isa}
    {Dt : State → Prop} (HF : ∀ J Bot, FnSpecC2At h hp Dt J Bot) (HA : OpenAWF h hp E El Dt)
    (hDtO : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.overflow c .sys) s c' → Dt s)
    (hDtW : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.write c .sys) s c' → Dt s)
    (hDtH : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.heap c .sys) s c' → Dt s) :
    HSBVF h ty E El Dt :=
  hSBVF_ofOpenSG h hp hty (openSG_of_accepted2 h hp hty hcfg hTgB hRo HF HA hDtO hDtW hDtH)

/-- **`HSBVF` at the landings `ElG` and the write tail `fun _ => True`**
for any `Accepted2` program with a setup block whose object layout starts
the header's scalar count below bit 22 (`hobj`): `OpenAWF` by
`openAWF_of_accepted2`, the write tails trivial. -/
theorem hSBVF_of_accepted2H (hp : Scc.Lower.Accepted2 p = true) {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hobj : Scc.Obj.nShift cfg.layout.obj < 22) (hcfg : CfgNeedOk pcfg = true)
    (hTgB : tgOkB (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)) = true)
    (hRo : Room2OwnStmt h hp) (E : Entry) (HF : ∀ J Bot, FnSpecC2At h hp (fun _ => True) J Bot) :
    HSBVF h ty E (ElG h hp) (fun _ => True) :=
  hSBVF_of_accepted2 h hp hty hcfg hTgB hRo HF (openAWF_of_accepted2 h hp hty hobj E)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)


/-- **`OpenSGF` at a code facts family `Fm`** for any program with
`SFacts` and a setup block (`openSG_of_accepted2`'s proof at `Fm`): the
setup block's code facts `FnCode3.toC2 (Fm j d hd) _` (no tail call,
`SFacts.rodataNoTail`), its segment at the contexts `CxOkS3 … (CxGF …)`
(`HF`), the base context by `cxCore3_setupF`, the aborts' segment by
`abGF_seg`. -/
theorem openSGF_of (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d)
    (H : Spike.Lib.LowerNode.SFacts p)
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ w : Spike.Lib.LowerNode.Low2, Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧ (Fm j d hd).na = w.na ∧
        Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs ∧
        (Fm j d hd).fr = frOf (Scc.Lower.X64.lowerAll cfg p).low.ir
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 d (Fm j d hd))
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty) (hcfg : CfgNeedOk pcfg = true)
    (hTgB : tgOkB (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)) = true)
    (hRo : OwnRoomF h Fm) {E : Entry} {El : Lbl → Lsize → WeakMem.AllocLabel → Nat → Nat → FragS isa}
    {Dt : State → Prop}
    (HF : ∀ (J : InvS) (Bot : StkKey → List TermRun.Frame → Prop) (j : Nat) (d : Decl)
      (hd : (compiled2 p)[j]? = some d) (hn : d.name = "rodata"),
      FnSpecC2 (W2S J) (KT) p (fun _ => none) (fun _ => 0) (MSS J)
        (CxOkS3 (p := p) (lbl := fun _ => none) (lsize := fun _ => 0) Fm (CxGF h Fm Dt J) Bot j)
        (FnCode3.toC2 (Fm j d hd) (H.rodataNoTail hty hd hn)))
    (HA : OpenAWFF h Fm E El Dt)
    (hDtO : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.overflow c .sys) s c' → Dt s)
    (hDtW : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.write c .sys) s c' → Dt s)
    (hDtH : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.heap c .sys) s c' → Dt s) :
    OpenSGF h E El Dt := by
  intro L D1 D2 lS lM fS nS fM nM hB J hJ j d hd hn
  refine ⟨FnCode3.toC2 (Fm j d hd) (H.rodataNoTail hty hd hn),
    CxOkS3 (p := p) (lbl := fun _ => none) (lsize := fun _ => 0) Fm (CxGF h Fm Dt J) (SB J (TOP) D1 fS) j,
    { hpro := hpro j d hd, hs2 := hs2 j d hd, hs := HF J _ j d hd hn, hcx := ?_, hTg := ?_ }⟩
  · intro F' g fr hP hSB
    have hC := cxCore3_setupF h Fm H hs2 hty hcfg hB J rfl hd hn hP
      (HA L D1 D2 lS lM fS nS fM nM hB J hJ j d hd hn _ rfl F' g fr hP hSB)
    exact ⟨AbGF h Fm Dt J, CxOkS3.bot ⟨⟨hC, fun _ _ _ h' => h'⟩, List.cons_ne_nil _ _⟩ hSB,
      fun _ _ _ hA => ⟨j, d, hd, _, F', [fr], g.fp, g.ra, _, _, hC, .inl hA⟩,
      abGF_seg h Fm H.zb hs2 hRo J hDtO hDtW hDtH⟩
  · exact hTg_of_tgOkB hTgB (fun _ _ h' => h') (Ly).lab

/-- **`HSBVF` at a code facts family `Fm`** (`hSBVF_ofOpenSGF` at
`openSGF_of`). -/
theorem hSBVF_ofF (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d)
    (H : Spike.Lib.LowerNode.SFacts p)
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ w : Spike.Lib.LowerNode.Low2, Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧ (Fm j d hd).na = w.na ∧
        Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs ∧
        (Fm j d hd).fr = frOf (Scc.Lower.X64.lowerAll cfg p).low.ir
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 d (Fm j d hd))
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty) (hcfg : CfgNeedOk pcfg = true)
    (hTgB : tgOkB (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)) = true)
    (hRo : OwnRoomF h Fm) {E : Entry} {El : Lbl → Lsize → WeakMem.AllocLabel → Nat → Nat → FragS isa}
    {Dt : State → Prop}
    (HF : ∀ (J : InvS) (Bot : StkKey → List TermRun.Frame → Prop) (j : Nat) (d : Decl)
      (hd : (compiled2 p)[j]? = some d) (hn : d.name = "rodata"),
      FnSpecC2 (W2S J) (KT) p (fun _ => none) (fun _ => 0) (MSS J)
        (CxOkS3 (p := p) (lbl := fun _ => none) (lsize := fun _ => 0) Fm (CxGF h Fm Dt J) Bot j)
        (FnCode3.toC2 (Fm j d hd) (H.rodataNoTail hty hd hn)))
    (HA : OpenAWFF h Fm E El Dt)
    (hDtO : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.overflow c .sys) s c' → Dt s)
    (hDtW : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.write c .sys) s c' → Dt s)
    (hDtH : ∀ (R' : Region) (F' : MachineData → Prop) c s c', At (Ly).exe (Ly).endPc R' F'
      (Spike.Lib.X64.Abort.N (Ly).lab Spike.Lib.X64.Abort.heap c .sys) s c' → Dt s) :
    HSBVF h ty E El Dt :=
  hSBVF_ofOpenSGF h H hty (openSGF_of h Fm H hs2 hpro hty hcfg hTgB hRo HF HA hDtO hDtW hDtH)

end Assembled

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.openSG_of_accepted2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.openSG_of_accepted2

/-- info: 'Spike.Lib.LowerX64.hSBVF_of_accepted2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.hSBVF_of_accepted2

/-- info: 'Spike.Lib.LowerX64.hSBVF_of_accepted2H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.hSBVF_of_accepted2H
