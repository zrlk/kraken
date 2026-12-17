/-
**The base contexts of tail blocks, closed under tail calls** (x86-64):
`CxCore2` (`Spike/Lib/LowerX64/G1FnSpec.lean`) at the code facts of tail
blocks (`FnCode3`), and its step along a tail call: a tail call pops the
caller's frame, so the callee runs at the caller's context (region, frame
condition, frames, saved pair, thread pointer, ghosts); its room and limit
rows follow from the stack need table's tail edge (`TailRoom`).

- `CxCore3`: `CxCore2`'s fields at the code facts `FC`;
- `CxCore3.tail`: a tail call keeps it, for a callee without buffer
  allocations whose row needs at most the caller's.
-/
import Spike.Lib.LowerX64.CxLBP
import Spike.Lib.LowerX64.Stk2
import Spike.Lib.LowerX64.Closed2At
import Spike.Lib.LowerX64.UserTgt
import Spike.Lib.LowerX64.CalleeRoom
import Spike.Lib.LowerX64.LimRoom
import Spike.Lib.LowerX64.LimOk0
import Spike.Lib.LowerX64.MainNeed
import Spike.Lib.LowerX64.PrintCallInstAI
import Spike.Lib.LowerX64.Start2W2
import Spike.Lib.LowerX64.G1FnSpec
import Spike.Lib.LowerX64.TailRoom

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

section G1Tail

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

/-- **A base context's facts at a tail block `j`** (`CxCore2` at the code
facts `FC` of the tail blocks, `FnCode3`, in place of the placement check's
choice on an `Accepted2` program): the same fields. -/
structure CxCore3 {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) (Dt : State → Prop) (J : InvS) (j : Nat) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop) :
    Prop where
  hR : R.OK
  hR8 : R.base.toNat % 8 = 0
  hal : R.base.toNat % 16 = 0
  hl : R.lo % 8 = 0
  hh : R.hi % 8 = 0
  hhi : 16 ≤ R.hi
  hFS : FStable R F
  hFO : ∀ m, F m → StackOff (rS0 (Ly)) R m
  hrs : ∀ d (hd : (compiled2 p)[j]? = some d) r k, rsOf (FC j d hd).fr r = some k → R.Off k
  hfp : ∀ s : State, F s.st.1 → ∃ B, FramesPlacedInI (Ly).Λ (fun _ => none) s fs B
  hes : ∀ m, F m → ∀ f ∈ fs, EnvSmall f.env
  hfs : HasNewBuf2 p j → fs ≠ []
  hrd : ∀ w', ((MSS J) fs).rd w' → IsNum w'
  hwn : ∀ m, F m → Spike.Lib.DmemPriv.WordsNone (Ly).Λ m.dmem
  hG0F : ∀ c0, G0 c0 → FrOk2 c0 fs
  hG0 : ∀ c c', G0 c → FrameRunM p (c, fs) (c', fs) → G0 c'
  hK : ((MSS J) fs).K = some Scc.Sem.X64.abi
  hAW : ∀ d (hd : (compiled2 p)[j]? = some d), HasNewBuf2 p j →
    AllocW2At p (fun _ => none) (fun _ => 0) (FC j d hd).lcx (FC j d hd).fr (Cd ra) ((FC j d hd).Bl ra)
      (fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.X64.PhRec.μ (Ly)) p IsNum (Spike.Lib.X64.PhRec.GOf Ly M0)
        (Spike.Lib.X64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.X64.PhRec.Tk (Ly)) (arOf (Ly).Λ)
        (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) Dt (Spike.Lib.X64.WriteAb.Ab (Ly).lab) lbl lsize s c fs)
      (KT) (Ly).exe (Ly).endPc R F ((MSS J) fs) fp ra tp G0 (imms2Me Λ p) (TailAt2 p j) (RetLk d.retTy)
  room : ∀ d, (compiled2 p)[j]? = some d →
    NeedRoomX (OUT).place.need (Scc.Lower.Names.user d.name) 256 (R.lo - 8)
  lim : ∀ m, F m → ∀ d, (compiled2 p)[j]? = some d →
    LimRoomX (OUT).place.need (Scc.Lower.Names.user d.name) (((MSS J) []).G ⟨limA tp, 8⟩) (R.base.toNat + 8)
  htp : tp = TP0
  hun : ∀ m, F m → Mem.loadInt m.dmem (limA tp) 8 = none

/-- **A tail call keeps the base context** (the frame is popped, the
callee's entry `%rsp` the caller's): from the caller's `CxCore3` at block
`j`, the callee's block `j'` with no buffer allocation (`hnb`), its row of
the stack need table needing at most the caller's (`hedge`, `needOk1`'s
tail edge, `needOk1_tail`), its room covering its frame and saved `%rbp`
(`hown`): `CxCore3` at `j'` at the same context. -/
theorem CxCore3.tail {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d}
    {Dt : State → Prop} {J : InvS} {j : Nat} {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} (hc : CxCore3 h FC Dt J j R F fs fp ra tp G0)
    {d : Decl} (hd : (compiled2 p)[j]? = some d) {j' : Nat} (hnb : ¬ HasNewBuf2 p j')
    (hedge : ∀ dg, (compiled2 p)[j']? = some dg → ∃ ag fg ng,
      Scc.Cert.NeedX64.row? (OUT).place.need (Scc.Lower.Names.user dg.name) = some (ag, fg, ng) ∧
      ∀ af ff nf, Scc.Cert.NeedX64.row? (OUT).place.need (Scc.Lower.Names.user d.name) = some (af, ff, nf) →
        ng ≤ nf)
    (hown : ∀ dg (hdg : (compiled2 p)[j']? = some dg) (s : Nat) (lo : Int),
      NeedRoomX (OUT).place.need (Scc.Lower.Names.user dg.name) s lo →
        lo ≤ -(((FC j' dg hdg).fr.size : Int) + 8 + s)) :
    CxCore3 h FC Dt J j' R F fs fp ra tp G0 := by
  have hroom : ∀ dg, (compiled2 p)[j']? = some dg →
      NeedRoomX (OUT).place.need (Scc.Lower.Names.user dg.name) 256 (R.lo - 8) := fun dg hdg => by
    obtain ⟨ag, fg, ng, hr, hle⟩ := hedge dg hdg
    exact (hc.room d hd).tail hr hle
  refine
    { hR := hc.hR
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

end G1Tail

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.CxCore3.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.CxCore3.tail
