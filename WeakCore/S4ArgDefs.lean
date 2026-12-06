import WeakCore.S4SlP
/-! The two-pass call-site rule's argument pass: every declaration of a program with `RestrictedProg` passes
`loopArgBad`, the second conjunct of `loopCallsOK`. -/

namespace TermSound
open CoreLang CoreTerm

/-- the argument pass of every declaration. -/
theorem RestrictedProg.arg {p : Prog} (h : RestrictedProg p) :
    ∀ d ∈ p, loopArgBad p d.name d.allNames [] [] d.body = none := fun d hd => by
  have := (h.2 d hd).2; simp only [loopCallsOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at this; exact this.2

end TermSound
