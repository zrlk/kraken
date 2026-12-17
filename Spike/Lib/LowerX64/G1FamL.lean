/-
**The G1 statements at a reachable placement over a code facts family**
(x86-64): `G1FnSpecL`'s base contexts and aborts at a placement `L`, `ls`
stated once over a family `FC` of `FnCode3` code facts (as `G1Fam` for the
start's placement), with the bridges to the `Accepted2` ones.

- `CxCoreLF`, `AbGLF`, `CxGMLF`, `CxGLF`: `CxCore2L`, `AbG2L`, `CxG2ML`,
  `CxG2L` at `FC`;
- `cxCoreLF_iff2`, `abGLF_iff2`, `cxGMLF_iff2`, `cxGLF_iff2`, `cxGLF_eq2`:
  they are the `Accepted2` ones at `FC2`.
-/
import Spike.Lib.LowerX64.G1FnSpecL
import Spike.Lib.LowerX64.G1Fam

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

section G1FamL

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
/-- The code predicate at the return address `ra`. -/
local notation "CD" ra:max => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
  (Int64.ofBitVec ra)

variable {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}

/-- **A base context's facts at the `j`th compiled block of a code facts
family `FC` and a reachable placement** (`CxCore2L` at `FC`): `L`, `ls`: `CxCore2`'s, the placement reachable from the
start's (`hre`), the frames placed at `L`, the memory side `MSAtL … L ls`,
the allocations' `AllocW2At` at `L`, `ls`. -/
structure CxCoreLF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) (Dt : State → Prop) (J : InvS)
    (L : WeakMem.AllocLabel → Option Nat) (ls : WeakMem.AllocLabel → Nat) (j : Nat) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop) :
    Prop where
  hre : Reach (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) L ls
  hR : R.OK
  hR8 : R.base.toNat % 8 = 0
  hal : R.base.toNat % 16 = 0
  hl : R.lo % 8 = 0
  hh : R.hi % 8 = 0
  hhi : 16 ≤ R.hi
  hFS : FStable R F
  hFO : ∀ m, F m → StackOff (rS0 (Ly)) R m
  hrs : ∀ d (hd : (compiled2 p)[j]? = some d) r k, rsOf (FC j d hd).fr r = some k → R.Off k
  hfp : ∀ s : State, F s.st.1 → ∃ B, FramesPlacedInI (Ly).Λ L s fs B
  hes : ∀ m, F m → ∀ f ∈ fs, EnvSmall f.env
  hfs : HasNewBuf2 p j → fs ≠ []
  hrd : ∀ w', ((MSL J L ls) fs).rd w' → IsNum w'
  hwn : ∀ m, F m → Spike.Lib.DmemPriv.WordsNone (Ly).Λ m.dmem
  hG0F : ∀ c0, G0 c0 → FrOk2 c0 fs
  hG0 : ∀ c c', G0 c → FrameRunM p (c, fs) (c', fs) → G0 c'
  hK : ((MSL J L ls) fs).K = some Scc.Sem.X64.abi
  hAW : ∀ d (hd : (compiled2 p)[j]? = some d), HasNewBuf2 p j →
    AllocW2At p L ls (FC j d hd).lcx (FC j d hd).fr (CD ra) ((FC j d hd).Bl ra)
      (fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.X64.PhRec.μ (Ly)) p IsNum (Spike.Lib.X64.PhRec.GOf Ly M0)
        (Spike.Lib.X64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.X64.PhRec.Tk (Ly)) (arOf (Ly).Λ)
        (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) Dt (Spike.Lib.X64.WriteAb.Ab (Ly).lab) lbl lsize s c fs)
      (KT) (Ly).exe (Ly).endPc R F ((MSL J L ls) fs) fp ra tp G0 (imms2Me Λ p) (TailAt2 p j) (RetLk d.retTy)
  room : ∀ d, (compiled2 p)[j]? = some d →
    NeedRoomX (OUT).place.need (Scc.Lower.Names.user d.name) 256 (R.lo - 8)
  lim : ∀ m, F m → ∀ d, (compiled2 p)[j]? = some d →
    LimRoomX (OUT).place.need (Scc.Lower.Names.user d.name) (((MSL J L ls) []).G ⟨limA tp, 8⟩) (R.base.toNat + 8)
  htp : tp = TP0
  hun : ∀ m, F m → Mem.loadInt m.dmem (limA tp) 8 = none

/-- **The aborts of every base context at a placement** `L`, `ls`
(`AbG2`'s at a context with `CxCore2L` at `L`, `ls`, the nodes at `L`; a
segment runs at one placement). -/
def AbGLF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) (Dt : State → Prop) (J : InvS)
    (L : WeakMem.AllocLabel → Option Nat) (ls : WeakMem.AllocLabel → Nat) : FragS isa := fun s c fs' =>
  ∃ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (R : Region) (F : MachineData → Prop)
    (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop),
    CxCoreLF h FC Dt J L ls j R F fs fp ra tp G0 ∧
    ((fs' = fs ∧ ∃ c0, G0 c0 ∧ Spike.Lib.X64.At (Ly).exe (Ly).endPc R F
        (abortN2 (imms2Me Λ p) (TailAt2 p j) p L (FC j d hd).fr
          (_root_.Executable.labels (Ly).exe).label fp ra c0) s c) ∨
     (fs' = fs ∧ ∃ (Jc : AS → Ctl → Prop) (pcR : Int64), NbJcOf (imms2Me Λ p) L (FC j d hd).fr Jc ∧
        (∀ σ c', Jc σ c' → TailAt2 p j c'.term) ∧
        Spike.Lib.X64.At (Ly).exe (Ly).endPc R F (nbX ((MSL J L ls) fs) (_root_.Executable.labels (Ly).exe).label
          L R (FC j d hd).fr.size pcR Jc .abort) s c) ∨
     (∃ c0 x is a e c1, G0 c0 ∧ TailAt2 p j (.let_ x (.call "print" is a []) e) ∧
        fs' = Spike.Lib.LowerNode.printFrame x e c1 :: fs ∧
        Spike.Lib.X64.At (Ly).exe (Ly).endPc R F (printNAS (_root_.Executable.labels (Ly).exe).label (FC j d hd).fr
          L (imms2Me Λ p) x e c1) s c))

/-- **A base context at any frames and a reachable placement**
(`CxG2M`'s at `L`, `ls`: `CxCore2L` at the rebased region `rbR R`). -/
def CxGMLF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) (Dt : State → Prop) (J : InvS)
    (L : WeakMem.AllocLabel → Option Nat) (ls : WeakMem.AllocLabel → Nat) (j : Nat) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop)
    (Ab : FragS isa) : Prop :=
  CxCoreLF h FC Dt J L ls j (rbR R) F fs fp ra tp G0 ∧ ∀ s c fs', AbGLF h FC Dt J L ls s c fs' → Ab s c fs'

/-- **The generic base context at a reachable placement** (`CxG2`'s at
`L`, `ls`). -/
def CxGLF (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) (Dt : State → Prop) (J : InvS)
    (L : WeakMem.AllocLabel → Option Nat) (ls : WeakMem.AllocLabel → Nat) (j : Nat) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop)
    (Ab : FragS isa) : Prop :=
  CxGMLF h FC Dt J L ls j R F fs fp ra tp G0 Ab ∧ fs ≠ []


/-! ## The `Accepted2` family -/

/-- **`CxCore2L` is `CxCoreLF` at the `Accepted2` family.** -/
theorem cxCoreLF_iff2 (hp : Scc.Lower.Accepted2 p = true) {Dt : State → Prop} {J : InvS}
    {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat} {j : Nat} {R : Region}
    {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} :
    CxCoreLF h (FC2 h hp) Dt J L ls j R F fs fp ra tp G0 ↔ CxCore2L h hp Dt J L ls j R F fs fp ra tp G0 :=
  ⟨fun x => { x with }, fun x => { x with }⟩

/-- **`AbG2L` is `AbGLF` at the `Accepted2` family.** -/
theorem abGLF_iff2 (hp : Scc.Lower.Accepted2 p = true) {Dt : State → Prop} {J : InvS}
    {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat} (s : State) (c : Ctl)
    (fs' : List TermRun.Frame) : AbGLF h (FC2 h hp) Dt J L ls s c fs' ↔ AbG2L h hp Dt J L ls s c fs' := by
  constructor
  · rintro ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, hc, hx⟩
    exact ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, (cxCoreLF_iff2 h hp).1 hc, hx⟩
  · rintro ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, hc, hx⟩
    exact ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, (cxCoreLF_iff2 h hp).2 hc, hx⟩

/-- **`CxG2ML` is `CxGMLF` at the `Accepted2` family.** -/
theorem cxGMLF_iff2 (hp : Scc.Lower.Accepted2 p = true) {Dt : State → Prop} {J : InvS}
    {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat} {j : Nat} {R : Region}
    {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop}
    {Ab : FragS isa} :
    CxGMLF h (FC2 h hp) Dt J L ls j R F fs fp ra tp G0 Ab ↔ CxG2ML h hp Dt J L ls j R F fs fp ra tp G0 Ab :=
  ⟨fun x => ⟨(cxCoreLF_iff2 h hp).1 x.1, fun s c fs' hA => x.2 s c fs' ((abGLF_iff2 h hp s c fs').2 hA)⟩,
    fun x => ⟨(cxCoreLF_iff2 h hp).2 x.1, fun s c fs' hA => x.2 s c fs' ((abGLF_iff2 h hp s c fs').1 hA)⟩⟩

/-- **`CxG2L` is `CxGLF` at the `Accepted2` family.** -/
theorem cxGLF_iff2 (hp : Scc.Lower.Accepted2 p = true) {Dt : State → Prop} {J : InvS}
    {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat} {j : Nat} {R : Region}
    {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop}
    {Ab : FragS isa} :
    CxGLF h (FC2 h hp) Dt J L ls j R F fs fp ra tp G0 Ab ↔ CxG2L h hp Dt J L ls j R F fs fp ra tp G0 Ab :=
  ⟨fun x => ⟨(cxGMLF_iff2 h hp).1 x.1, x.2⟩, fun x => ⟨(cxGMLF_iff2 h hp).2 x.1, x.2⟩⟩

/-- **`CxG2L` is `CxGLF` at the `Accepted2` family**, as an equation of
the context families. -/
theorem cxGLF_eq2 (hp : Scc.Lower.Accepted2 p = true) {Dt : State → Prop} {J : InvS}
    {L : WeakMem.AllocLabel → Option Nat} {ls : WeakMem.AllocLabel → Nat} :
    CxGLF h (FC2 h hp) Dt J L ls = CxG2L h hp Dt J L ls := by
  funext j R F fs fp ra tp G0 Ab
  exact propext (cxGLF_iff2 h hp)

end G1FamL

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.cxCoreLF_iff2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.cxCoreLF_iff2

/-- info: 'Spike.Lib.LowerX64.abGLF_iff2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.abGLF_iff2

/-- info: 'Spike.Lib.LowerX64.cxGMLF_iff2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.cxGMLF_iff2

/-- info: 'Spike.Lib.LowerX64.cxGLF_iff2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.cxGLF_iff2

/-- info: 'Spike.Lib.LowerX64.cxGLF_eq2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.cxGLF_eq2
