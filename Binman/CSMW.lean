import Binman.CS
import Binman.MW

/-!
# Compare-and-swap with several tracing workers

The extension of `Binman/CS.lean` lifted to the system with `nw` tracing workers
(`StepMW`): a successful word compare-and-swap is the base store on the base state (a plain
step, `StepMW.base`), and a failed one or a reference compare changes nothing. So every run
of `StepMWC` is a run of `StepMW` (`ReachMWC.toMW`) and the workers' results carry over.
-/

namespace Binman

open Classical

noncomputable section

variable (C : Cfg) (D : Design) (nw : Nat)

/-- The steps of the worker system with the compare-and-swap steps. -/
inductive StepMWC : SW → Lbl → SW → Prop
  | mw {S : SW} {l : Lbl} {S' : SW} : StepMW C D nw S l S' → StepMWC S l S'
  /-- the word compare-and-swap succeeds, on the base state -/
  | ok (S : SW) (t : Nat) (h : Bool) (i f k j a e o : Nat) :
      S.s.ctxOK C t h → ¬ S.s.deep t i → ¬ S.s.deep t j → ¬ S.s.deep t k →
      S.s.slot t i = .ptr a e o → f < C.nf → (S.s.fld a f).word = (S.s.slot t k).word →
      StepMWC S { mu := fun y => y = a }
        { S with s := { S.s with fld := upd S.s.fld a (upd (S.s.fld a) f (S.s.slot t j)) } }
  /-- a step of the extension that changes nothing (a failed word compare, a reference compare) -/
  | same {S : SW} {l : Lbl} : StepC C D S.s l S.s → StepMWC S l S

inductive ReachMWC : SW → Prop
  | init : ReachMWC initMW
  | step {S S' : SW} {l : Lbl} : ReachMWC S → StepMWC C D nw S l S' → ReachMWC S'

variable {C D nw}

/-- A successful word compare-and-swap is a plain base step of the worker system. -/
theorem StepMWC.ok_mw {S : SW} {t : Nat} {h : Bool} {i f j a e o : Nat}
    (hc : S.s.ctxOK C t h) (hi : ¬ S.s.deep t i) (hj : ¬ S.s.deep t j)
    (hs : S.s.slot t i = .ptr a e o) (hf : f < C.nf) :
    StepMW C D nw S { mu := fun y => y = a }
      { S with s := { S.s with fld := upd S.s.fld a (upd (S.s.fld a) f (S.s.slot t j)) } } :=
  StepMW.base S _ _ S.cb (Step.st S.s t h i f j a e o hc hi hj hs hf)
    ⟨rfl, rfl, rfl, fun h => absurd (h.1.symm.trans h.2) (by decide), rfl, fun h => ⟨h, fun _ hx => hx⟩⟩ rfl

/-- Every run of the worker system with the compare-and-swap steps is a run of the worker
system. -/
theorem ReachMWC.toMW {S : SW} (h : ReachMWC C D nw S) : ReachMW C D nw S := by
  induction h with
  | init => exact .init
  | step _ hst ih =>
    cases hst with
    | mw hs => exact .step ih hs
    | ok t h i f k j a e o hc hi hj _ hs hf _ => exact .step ih (StepMWC.ok_mw hc hi hj hs hf)
    | same _ => exact ih

end

end Binman
