/-
**The G1 statements over a code facts family** (x86-64): `G1FnSpec`'s base
contexts, aborts and segment statement stated once over a family `FC` of
`FnCode3` code facts of the compiled blocks, so that one producer serves
`Accepted2` (at `FnCode3.ofC2 ∘ fnCode2OfPMe`, the bridges below) and
`Accepted3a` (at `fnCode3OfPMe`, `G1FnSpec3`).

- `AbGF`, `CxGMF`, `CxGF`, `FnSpecC3AtF`: `AbG2`, `CxG2M`, `CxG2`,
  `FnSpecC2At`'s shape at `FC` (over `CxCore3`, `CxOkS3`, `FnSpecC3`);
- `OwnRoomF`, `CalleeRoomF`, `CalleeLimF`, `LimOkF`: `Room2OwnStmt`,
  `Room2CalleeStmt`, `Lim2CalleeStmt`, `LimOk2Stmt` at `FC`;
- `FC2`: the `Accepted2` family;
- `bodyPtW3_ofC2`, `stkFrOk3_ofC2`, `stkOk3_ofC2`, `cxOkS3_ofC2`: the
  records at `FnCode3.ofC2 ∘ hcode` are the `FnCode2` ones (`Iff.rfl`);
- `cxCore3_iff2`, `abGF_iff2`, `cxGMF_iff2`, `cxGF_iff2`, `cxGF_eq2`:
  `CxCore2`, `AbG2`, `CxG2M`, `CxG2` are their generic twins at `FC2`.
-/
import Spike.Lib.LowerX64.Stk3
import Spike.Lib.LowerX64.G1CxTail3
import Spike.Lib.LowerX64.ProgC3
import Spike.Lib.LowerX64.G1FnSpec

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
open Spike.Lib.AllocReach (IN)

section Bridge

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {exe : _root_.Executable} {cells : List (Directive × Nat)} {endPc : Int64}
  {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
  {i : Expr → String → Nat → Option Nat} {T : Nat → Expr → Prop} {P : Prog}

theorem bodyPtW3_ofC2 {T : Expr → Prop} {d : Decl} (c : FnCode2 exe cells endPc RaOk Cd i T d) (ra : BitVec 64)
    (pc : Int64) (t : Expr) (env : Scc.Lower.Env) (n : Nat) (lits : List (String × Scc.Lower.LitV))
    (cs bufs : List (String × Nat)) :
    BodyPtW3 (FnCode3.ofC2 c) ra pc t env n lits cs bufs ↔ BodyPtW c ra pc t env n lits cs bufs := Iff.rfl

theorem stkFrOk3_ofC2 (hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode2 exe cells endPc RaOk Cd i (T j) d)
    (CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop) (k : StkKey) (a : StkFr) (f : TermRun.Frame) (fs : List TermRun.Frame) :
    StkFrOk3 (p := p) (lbl := lbl) (lsize := lsize) (fun j d hd => FnCode3.ofC2 (hcode j d hd)) CxOk k a f fs ↔
      StkFrOk (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk k a f fs := Iff.rfl

theorem stkOk3_ofC2 (hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode2 exe cells endPc RaOk Cd i (T j) d)
    (CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop) (Bot : StkKey → List TermRun.Frame → Prop) (k : StkKey) (st : List StkFr)
    (fs : List TermRun.Frame) :
    StkOk3 (p := p) (lbl := lbl) (lsize := lsize) (fun j d hd => FnCode3.ofC2 (hcode j d hd)) CxOk Bot k st fs ↔
      StkOk (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot k st fs := Iff.rfl

theorem cxOkS3_ofC2 (hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode2 exe cells endPc RaOk Cd i (T j) d)
    (CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop) (Bot : StkKey → List TermRun.Frame → Prop) (j : Nat) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop)
    (Ab : FragS isa) :
    CxOkS3 (p := p) (lbl := lbl) (lsize := lsize) (fun j d hd => FnCode3.ofC2 (hcode j d hd)) CxOk Bot j R F fs fp ra
        tp G0 Ab ↔
      CxOkS (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot j R F fs fp ra tp G0 Ab := Iff.rfl

end Bridge

section G1Fam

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
/-- `W2At` at `Closed2At`'s instance. -/
local notation "W2S" J:max => W2At h (imms2Me Λ p) p IsNum (rS0 (Ly)) J Dt (fun _ => 0)

set_option hygiene false in
/-- `MSAt` at `Closed2At`'s instance (the nodes' abort `ab2`). -/
local notation "MSS" J:max => MSAt h (imms2Me Λ p) p IsNum J (ab2 p (Ly).lab) (fun _ => 0)

set_option hygiene false in
/-- The take's outside moves. -/
local notation "KT" => Spike.Lib.X64.Flow.Ret0.TakeK ((Ly).lab Spike.Lib.X64.Flow.Ret0.StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- The first TCB. -/
local notation "TP0" => tpOf (pinA (Ly).lab + 0#64 + 8#64)

set_option hygiene false in
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)

variable {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}

/-- **The aborts of every base context**: at a context with `CxCore2` at
the `j`th compiled block (a ghost `c0` in `G0`), the abort node's states
(`abortN2`), the buffer allocations' heap abort exits (`nbX … .abort` from
a call node placing its controls, `NbJcOf`) at its frames `fs`, and its
output calls' abort states (`printNAS`) at the output call's frame on
`fs`. -/
def AbGF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) (Dt : State → Prop) (J : InvS) : FragS isa := fun s c fs' =>
  ∃ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (R : Region) (F : MachineData → Prop)
    (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop),
    CxCore3 h FC Dt J j R F fs fp ra tp G0 ∧
    ((fs' = fs ∧ ∃ c0, G0 c0 ∧ Spike.Lib.X64.At (Ly).exe (Ly).endPc R F
        (abortN2 (imms2Me Λ p) (TailAt2 p j) p (fun _ => none) (FC j d hd).fr
          (_root_.Executable.labels (Ly).exe).label fp ra c0) s c) ∨
     (fs' = fs ∧ ∃ (Jc : AS → Ctl → Prop) (pcR : Int64), NbJcOf (imms2Me Λ p) (fun _ => none) (FC j d hd).fr Jc ∧
        (∀ σ c', Jc σ c' → TailAt2 p j c'.term) ∧
        Spike.Lib.X64.At (Ly).exe (Ly).endPc R F (nbX ((MSS J) fs) (_root_.Executable.labels (Ly).exe).label
          (fun _ => none) R (FC j d hd).fr.size pcR Jc .abort) s c) ∨
     (∃ c0 x is a e c1, G0 c0 ∧ TailAt2 p j (.let_ x (.call "print" is a []) e) ∧
        fs' = Spike.Lib.LowerNode.printFrame x e c1 :: fs ∧
        Spike.Lib.X64.At (Ly).exe (Ly).endPc R F (printNAS (_root_.Executable.labels (Ly).exe).label (FC j d hd).fr
          (fun _ => none) (imms2Me Λ p) x e c1) s c))

/-- **A base context at any frames** at the `j`th compiled block and the
context's region `R` (its base the entry `%rsp`): `CxCore2` at the rebased
region `rbR R` (the block's, as `fnSpecC2_ofCxLB`'s `CxLB`), the aborts'
fragment `Ab` containing every base context's aborts (`AbGF`). The shape of
`main`'s context (at no frames). -/
def CxGMF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) (Dt : State → Prop) (J : InvS) (j : Nat) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop)
    (Ab : FragS isa) : Prop :=
  CxCore3 h FC Dt J j (rbR R) F fs fp ra tp G0 ∧ ∀ s c fs', AbGF h FC Dt J s c fs' → Ab s c fs'

/-- **The generic base context** at the `j`th compiled block: `CxGMF`, some
frame suspended (a called block's). -/
def CxGF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) (Dt : State → Prop) (J : InvS) (j : Nat) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop)
    (Ab : FragS isa) : Prop :=
  CxGMF h FC Dt J j R F fs fp ra tp G0 Ab ∧ fs ≠ []

/-- **Every compiled block's segment at one instance** (`FnSpecC3` at the
assembled theorem's world, the placement check's code facts at the
theorem's immediates, the contexts `CxOkS3 … (CxGF …) Bot`). -/
def FnSpecC3AtF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) (Dt : State → Prop) (J : InvS)
    (Bot : StkKey → List TermRun.Frame → Prop) : Prop :=
  ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
    FnSpecC3 (W2S J) (KT) p (fun _ => none) (fun _ => 0) (MSS J)
      (CxOkS3 (p := p) (lbl := fun _ => none) (lsize := fun _ => 0) FC (CxGF h FC Dt J) Bot j)
      (FC j d hd)

/-- **Every block's room covers its frame and saved `%rbp`** (`Room2OwnStmt`
at `FC`). -/
def OwnRoomF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) : Prop :=
  ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (s : Nat) (lo : Int),
    NeedRoomX (OUT).place.need (Scc.Lower.Names.user d.name) s lo →
      lo ≤ -(((FC j d hd).fr.size : Int) + 8 + s)

/-- **A plain callee's room below its caller's** (`Room2CalleeStmt` at
`FC`). -/
def CalleeRoomF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) : Prop :=
  ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (x g : String) (a : At) (e : Expr) (s : Nat)
    (lo : Int),
    TailAt2 p j (.let_ x (.call g [] a []) e) → Spike.Lib.LowerCall.Callee (FC j d hd).lcx g →
    NeedRoomX (OUT).place.need (Scc.Lower.Names.user d.name) s lo →
    ∃ (j' : Nat) (dg : Decl) (_ : (compiled2 p)[j']? = some dg), j' < j ∧ dg.name = g ∧
      NeedRoomX (OUT).place.need (Scc.Lower.Names.user g) s (lo + ((FC j d hd).fr.size : Int) + 16)

/-- **A plain callee's limit room below its caller's** (`Lim2CalleeStmt`
at `FC`). -/
def CalleeLimF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) : Prop :=
  ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (x g : String) (a : At) (e : Expr)
    (G : Val → Prop) (sp sp' : Nat),
    TailAt2 p j (.let_ x (.call g [] a []) e) → Spike.Lib.LowerCall.Callee (FC j d hd).lcx g →
    sp' + (FC j d hd).fr.size + 16 = sp →
    LimRoomX (OUT).place.need (Scc.Lower.Names.user d.name) G sp →
    LimRoomX (OUT).place.need (Scc.Lower.Names.user g) G sp'

/-- **The limit check's bound at a prologue** (`LimOk2Stmt`, which does not
depend on the fragment). -/
def LimOkF : Prop :=
  ∀ (J : InvS) (F : MachineData → Prop) (fs : List TermRun.Frame) (σ : AS) (fsz : Int),
    σ.regs.fsBase = TP0 →
    (∀ m, F m → Mem.loadInt m.dmem (limA (TP0)) 8 = none) →
    (∀ v, ((MSS J) []).G ⟨limA (TP0), 8⟩ v →
      (v.setWidth 64).toNat ≤ (σ.regs.rsp.toBitVec - 8#64 - (Int64.ofInt fsz).toBitVec).toNat) →
    Spike.Lib.X64.Flow.Ret0.LimOk ((MSS J) fs) F
      (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec)
      (σ.regs.rsp.toBitVec - 8#64 - (Int64.ofInt fsz).toBitVec)


/-! ## The `Accepted2` family -/

/-- **The `Accepted2` family**: the placement check's code facts at the
theorem's immediates (`fnCode2OfPMe`) as `FnCode3`. -/
noncomputable abbrev FC2 (hp : Scc.Lower.Accepted2 p = true) : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
    FnCode3 (Ly).exe (Ly).prog (Ly).endPc
      (fun ra => Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
        Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat)
      (fun ra => CD ra) (imms2Me Λ p) (TailAt2 p j) d :=
  fun j d hd => FnCode3.ofC2 (fnCode2OfPMe hp h Λ j d hd)

/-- **`CxCore2` is `CxCore3` at the `Accepted2` family.** -/
theorem cxCore3_iff2 (hp : Scc.Lower.Accepted2 p = true) {Dt : State → Prop} {J : InvS} {j : Nat} {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} :
    CxCore3 h (FC2 h hp) Dt J j R F fs fp ra tp G0 ↔ CxCore2 h hp Dt J j R F fs fp ra tp G0 :=
  ⟨fun x => ⟨x.hR, x.hR8, x.hal, x.hl, x.hh, x.hhi, x.hFS, x.hFO, x.hrs, x.hfp, x.hes, x.hfs, x.hrd, x.hwn, x.hG0F, x.hG0, x.hK, x.hAW, x.room, x.lim, x.htp, x.hun⟩, fun x => ⟨x.hR, x.hR8, x.hal, x.hl, x.hh, x.hhi, x.hFS, x.hFO, x.hrs, x.hfp, x.hes, x.hfs, x.hrd, x.hwn, x.hG0F, x.hG0, x.hK, x.hAW, x.room, x.lim, x.htp, x.hun⟩⟩

/-- **`AbG2` is `AbGF` at the `Accepted2` family.** -/
theorem abGF_iff2 (hp : Scc.Lower.Accepted2 p = true) {Dt : State → Prop} {J : InvS} (s : State) (c : Ctl)
    (fs' : List TermRun.Frame) : AbGF h (FC2 h hp) Dt J s c fs' ↔ AbG2 h hp Dt J s c fs' := by
  constructor
  · rintro ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, hc, hx⟩
    exact ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, (cxCore3_iff2 h hp).1 hc, hx⟩
  · rintro ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, hc, hx⟩
    exact ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, (cxCore3_iff2 h hp).2 hc, hx⟩

/-- **`CxG2M` is `CxGMF` at the `Accepted2` family.** -/
theorem cxGMF_iff2 (hp : Scc.Lower.Accepted2 p = true) {Dt : State → Prop} {J : InvS} {j : Nat} {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa} :
    CxGMF h (FC2 h hp) Dt J j R F fs fp ra tp G0 Ab ↔ CxG2M h hp Dt J j R F fs fp ra tp G0 Ab :=
  ⟨fun x => ⟨(cxCore3_iff2 h hp).1 x.1, fun s c fs' hA => x.2 s c fs' ((abGF_iff2 h hp s c fs').2 hA)⟩,
    fun x => ⟨(cxCore3_iff2 h hp).2 x.1, fun s c fs' hA => x.2 s c fs' ((abGF_iff2 h hp s c fs').1 hA)⟩⟩

/-- **`CxG2` is `CxGF` at the `Accepted2` family.** -/
theorem cxGF_iff2 (hp : Scc.Lower.Accepted2 p = true) {Dt : State → Prop} {J : InvS} {j : Nat} {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa} :
    CxGF h (FC2 h hp) Dt J j R F fs fp ra tp G0 Ab ↔ CxG2 h hp Dt J j R F fs fp ra tp G0 Ab :=
  ⟨fun x => ⟨(cxGMF_iff2 h hp).1 x.1, x.2⟩, fun x => ⟨(cxGMF_iff2 h hp).2 x.1, x.2⟩⟩

/-- **`CxG2` is `CxGF` at the `Accepted2` family**, as an equation of the
context families (for the stack records, `CxOkS3` over it). -/
theorem cxGF_eq2 (hp : Scc.Lower.Accepted2 p = true) {Dt : State → Prop} {J : InvS} :
    CxGF h (FC2 h hp) Dt J = CxG2 h hp Dt J := by
  funext j R F fs fp ra tp G0 Ab
  exact propext (cxGF_iff2 h hp)

end G1Fam

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.cxCore3_iff2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.cxCore3_iff2

/-- info: 'Spike.Lib.LowerX64.abGF_iff2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.abGF_iff2

/-- info: 'Spike.Lib.LowerX64.cxGMF_iff2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.cxGMF_iff2

/-- info: 'Spike.Lib.LowerX64.cxGF_iff2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.cxGF_iff2

/-- info: 'Spike.Lib.LowerX64.cxGF_eq2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.cxGF_eq2
