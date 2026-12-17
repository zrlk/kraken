/-
**The suspended frames along a tail call** (A64): a tail call runs the
callee at the caller's context, so the stack records (`StkOk`,
`Spike/Lib/LowerA64/Stk2.lean`) at the caller's key are records at the
callee's key: a record reads its key only through the region, frame
condition, saved pair, thread pointer and ghosts (all unchanged), and the
running block's `int` result (`StkLink`), which a tail call keeps.

- `StkOkB.retargetA`: records at one key are records at another that every
  record and the bottom accept;
- `StkOk.tail`, `CxOkS.tail`: at the key with another block `j'` returning
  `int`, the bottom's keys closed under the change.
-/
import Spike.Lib.LowerA64.Stk2

namespace Spike.Lib

/-- **Records at one key are records at another** that the top record and
the bottom accept. -/
theorem StkOkB.retargetA {α β : Type} {P : β → α → TermRun.Frame → List TermRun.Frame → Prop} {up : α → β}
    {Bot : β → List TermRun.Frame → Prop} {k k' : β}
    (hP : ∀ a f fs, P k a f fs → P k' a f fs) (hB : ∀ fs, Bot k fs → Bot k' fs) :
    ∀ {st : List α} {fs : List TermRun.Frame}, StkOkB P up Bot k st fs → StkOkB P up Bot k' st fs
  | [], _, h => hB _ h
  | _ :: _, _ :: _, h => ⟨hP _ _ _ h.1, h.2⟩
  | _ :: _, [], h => h.elim

end Spike.Lib

namespace Spike.Lib.LowerA64

open CoreLang CoreTerm
open Kraken Kraken.AArch64.Parser Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Spike.Lib Spike.Lib.LowerNode

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {exe : _root_.Executable} {prog : List Directive} {endPc : Int64}
  {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List Directive → Prop}
  {i : Expr → String → Nat → Option Nat} {T : Nat → Expr → Prop} {P : Prog}
  {hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode2 exe prog endPc RaOk Cd i (T j) d}
  {CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isaLSE2 → Prop} {Bot : StkKey → List TermRun.Frame → Prop}

/-- **The stack records at a tail callee's key**: the caller's key with the
block `j'` (an `int`-returning block of `P`), the bottom's keys closed
under the change. -/
theorem StkOk.tail {j j' : Nat} {R : Region} {F : MachineData → Prop} {fp ra : BitVec 64} {tp : UInt64}
    {G0 : Ctl → Prop} {st : List StkFr} {fs : List TermRun.Frame}
    (h : StkOk (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot ⟨j, R, F, fp, ra, tp, G0⟩ st fs)
    (hj' : ∃ dg, P[j']? = some dg ∧ dg.retTy = .int)
    (hB : ∀ fs, Bot ⟨j, R, F, fp, ra, tp, G0⟩ fs → Bot ⟨j', R, F, fp, ra, tp, G0⟩ fs) :
    StkOk (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot ⟨j', R, F, fp, ra, tp, G0⟩ st fs :=
  StkOkB.retargetA (fun _ _ _ ha => by
    obtain ⟨d, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hL⟩ := ha
    obtain ⟨l1, l2, l3, l4, -, l6⟩ := hL
    exact ⟨d, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, l1, l2, l3, l4, hj', l6⟩) hB h

/-- **A context with its suspended frames at a tail callee**: `CxOkS` at
`j` gives it at `j'` from the callee's context (`hcx`, at the same data),
an `int`-returning callee and the bottom's keys closed under the change. -/
theorem CxOkS.tail {j j' : Nat} {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isaLSE2}
    (h : CxOkS (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot j R F fs fp ra tp G0 Ab)
    (hcx : CxOk j' R F fs fp ra tp G0 Ab) (hj' : ∃ dg, P[j']? = some dg ∧ dg.retTy = .int)
    (hB : ∀ fs, Bot ⟨j, R, F, fp, ra, tp, G0⟩ fs → Bot ⟨j', R, F, fp, ra, tp, G0⟩ fs) :
    CxOkS (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot j' R F fs fp ra tp G0 Ab := by
  obtain ⟨-, st, hst⟩ := h
  exact ⟨hcx, st, StkOk.tail hst hj' hB⟩

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.CxOkS.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.CxOkS.tail
