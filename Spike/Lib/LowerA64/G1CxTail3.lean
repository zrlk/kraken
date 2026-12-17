/-
**The base contexts of tail blocks, closed under tail calls** (AArch64):
`CxCore2` (`Spike/Lib/LowerA64/G1FnSpec.lean`) at the code facts of tail
blocks (`FnCode3`), and its step along a tail call: a tail call pops the
caller's frame, so the callee runs at the caller's context (region, frame
condition, frames, saved pair, thread pointer, ghosts); its room and limit
rows follow from the stack need table's tail edge (`TailRoom`).

- `CxCore3`: `CxCore2`'s fields at the code facts `FC`;
- `CxCore3.tail`: a tail call keeps it, for a callee without buffer
  allocations whose row needs at most the caller's.
-/
import Spike.Lib.LowerA64.CxLBP
import Spike.Lib.LowerA64.Stk2
import Spike.Lib.LowerA64.Closed2AtA
import Spike.Lib.LowerA64.UserTgt
import Spike.Lib.LowerA64.CalleeRoom
import Spike.Lib.LowerA64.LimRoom
import Spike.Lib.LowerA64.PrintCallInstAI
import Spike.Lib.LowerA64.Start2W2
import Spike.Lib.LowerA64.G1FnSpec
import Spike.Lib.LowerA64.TailRoom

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
open Spike.Lib.A64.Flow.NewBuf (nbX)
open Spike.Lib.A64.Rt (rS0 arOf)
open Spike.Lib.LowerNode (FrOk2 ZBad compiled2 TailAt2 imms2Me IsNum)
open Spike.Lib.AllocReach (IN)

section G1Tail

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
/-- The canonical load's memory of the output. -/
local notation "M0" => Spike.Lib.A64.PhRec.m0Of (Ly).Λ OP (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).secs

set_option hygiene false in
/-- `W2At` at `Closed2AtA`'s instance. -/
local notation "W2S" J:max => W2At h (imms2Me Λ p) p IsNum (rS0 (Ly)) J Dt (fun _ => 0)

set_option hygiene false in
/-- `MSAt` at `Closed2AtA`'s instance (the nodes' abort `ab2`). -/
local notation "MSS" J:max => MSAt h (imms2Me Λ p) p IsNum J (ab2 p (Ly).lab) (fun _ => 0)

set_option hygiene false in
/-- The take's outside moves. -/
local notation "KT" => Spike.Lib.A64.Flow.Ret0.TakeK ((Ly).lab Spike.Lib.A64.Flow.Ret0.StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- The first TCB. -/
local notation "TP0" => UInt64.ofBitVec (pinA (Ly).lab + 0#64 + 8#64)

/-- **A base context's facts at a tail block `j`** (`CxCore2` at the code
facts `FC` of the tail blocks, `FnCode3`, in place of the placement check's
choice on an `Accepted2` program): the same fields. -/
structure CxCore3 {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List Directive → Prop}
    (FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d) (Dt : State → Prop) (J : InvS) (j : Nat) (R : Region)
    (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop) :
    Prop where
  hR : R.OK
  hal : R.base.toNat % 16 = 0
  hl : R.lo % 8 = 0
  hh : R.hi % 8 = 0
  hhi : 0 ≤ R.hi
  hFS : FStable R F
  hFO : ∀ m, F m → StackOff (rS0 (Ly)) R m
  hrs : ∀ d (hd : (compiled2 p)[j]? = some d) r k, rsOf (FC j d hd).cx r = some k → R.Off k
  hfp : ∀ s : State, F s.st.1 → ∃ B, FramesPlacedInI (Ly).Λ (fun _ => none) s fs B
  hes : ∀ m, F m → ∀ f ∈ fs, EnvSmall f.env
  hfs : HasNewBuf2 p j → fs ≠ []
  hrd : ∀ w', ((MSS J) fs).rd w' → IsNum w'
  hwn : ∀ m, F m → Spike.Lib.DmemPriv.WordsNone (Ly).Λ m.dmem
  hG0F : ∀ c0, G0 c0 → FrOk2 c0 fs
  hG0 : ∀ c c', G0 c → FrameRunM p (c, fs) (c', fs) → G0 c'
  hK : ((MSS J) fs).K = some Scc.Sem.A64.abi
  hAW : ∀ d (hd : (compiled2 p)[j]? = some d), HasNewBuf2 p j →
    AllocW2At p (fun _ => none) (fun _ => 0) (FC j d hd).lcx (FC j d hd).cx (Cd ra) ((FC j d hd).Bl ra)
      (fun lbl lsize s c => W2 (Ly).Λ (Spike.Lib.A64.PhRec.μ (Ly)) p IsNum (Spike.Lib.A64.PhRec.GOf Ly M0)
        (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly)) (arOf (Ly).Λ)
        (IN (arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J) Dt (Spike.Lib.A64.WriteAb.Ab (Ly).lab) lbl lsize s c fs)
      (KT) (Ly).exe (Ly).endPc R F ((MSS J) fs) fp ra tp G0 (imms2Me Λ p) (TailAt2 p j) (RetLk d.retTy)
  room : ∀ d, (compiled2 p)[j]? = some d → NeedRoomA (OUT).place.need (Scc.Lower.Names.user d.name) 256 R.lo
  lim : ∀ m, F m → ∀ d, (compiled2 p)[j]? = some d →
    LimRoomA (OUT).place.need (Scc.Lower.Names.user d.name) (((MSS J) []).G ⟨limA tp, 8⟩) R.base.toNat
  htp : tp = TP0
  hun : ∀ m, F m → Mem.loadInt m.dmem (limA tp) 8 = none

/-- **A tail call keeps the base context** (the frame is popped, the
callee's entry `sp` the caller's): from the caller's `CxCore3` at block
`j`, the callee's block `j'` with no buffer allocation (`hnb`), its row of
the stack need table needing at most the caller's (`hedge`, `needOk1`'s
tail edge, `needOk1_tail`), its room covering its frame (`hown`): `CxCore3` at `j'` at the same context. -/
theorem CxCore3.tail {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List Directive → Prop}
    {FC : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc RaOk Cd (imms2Me Λ p) (TailAt2 p j) d}
    {Dt : State → Prop} {J : InvS} {j : Nat} {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} (hc : CxCore3 h FC Dt J j R F fs fp ra tp G0)
    {d : Decl} (hd : (compiled2 p)[j]? = some d) {j' : Nat} (hnb : ¬ HasNewBuf2 p j')
    (hedge : ∀ dg, (compiled2 p)[j']? = some dg → ∃ ag fg ng,
      Scc.Cert.NeedA64.row? (OUT).place.need (Scc.Lower.Names.user dg.name) = some (ag, fg, ng) ∧
      ∀ af ff nf, Scc.Cert.NeedA64.row? (OUT).place.need (Scc.Lower.Names.user d.name) = some (af, ff, nf) →
        ng ≤ nf)
    (hown : ∀ dg (hdg : (compiled2 p)[j']? = some dg) (s : Nat) (lo : Int),
      NeedRoomA (OUT).place.need (Scc.Lower.Names.user dg.name) s lo →
        lo ≤ -(((FC j' dg hdg).cx.frame : Int) + s)) :
    CxCore3 h FC Dt J j' R F fs fp ra tp G0 := by
  have hroom : ∀ dg, (compiled2 p)[j']? = some dg →
      NeedRoomA (OUT).place.need (Scc.Lower.Names.user dg.name) 256 R.lo := fun dg hdg => by
    obtain ⟨ag, fg, ng, hr, hle⟩ := hedge dg hdg
    exact (hc.room d hd).tail hr hle
  refine
    { hR := hc.hR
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
  obtain ⟨hk8, hk1, hk2, -⟩ := rsOf_cell (FC j' dg hdg).hf hk
  have := hown dg hdg 256 R.lo (hroom dg hdg)
  have := hc.hhi
  simp only [Region.Off]
  omega

end G1Tail

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.CxCore3.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.CxCore3.tail
