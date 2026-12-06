import WeakCore.S4ArgDefs
/-! The split of the restricted rules: `restrictedDeclOK` is the core rules the handler theorems use
(`restrictedCoreDeclOK`) and the lower rules (`restrictedLowerDeclOK`); `RestrictedProg.core`. -/

namespace TermSound
open CoreLang CoreTerm

/-- The base layer's per-declaration rule gives the core one. -/
theorem restrictedDeclOK_core {p : Prog} {d : Decl} (h : restrictedDeclOK p d = true) :
    restrictedCoreDeclOK p d = true := by
  simp only [restrictedDeclOK, Bool.and_eq_true] at h; exact h.1

/-- The full premise gives the core premise. Both sides read the same `loopCallsOK`. -/
theorem RestrictedProg.core {p : Prog} (h : RestrictedProg p) : RestrictedCoreProg p :=
  ⟨h.1, fun d hd => ⟨restrictedDeclOK_core (h.2 d hd).1, (h.2 d hd).2⟩⟩

end TermSound

#print axioms TermSound.restrictedDeclOK_core
#print axioms TermSound.RestrictedProg.core
