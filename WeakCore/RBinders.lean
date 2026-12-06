import WeakCore.S4Fuel
/-! The `checkBinders … isOk` conjunct of `restrictedCoreDeclOK` is implied by the checker: `checkDecl` runs
`checkBinders` on `declCx d` before anything else that can succeed (CoreTerm `checkDecl_eq`), so an accepted program
never fails it. -/
namespace S4Fuel
open CoreLang CoreTerm CoreTyping

/-- An accepted declaration passes `checkBinders` from its declared context. -/
theorem binders_ok_of_checkDecl {p : Prog} {d : Decl} (h : checkDecl p d = .ok ()) :
    (checkBinders p (declCx d) d.body).isOk = true := by
  rw [checkDecl_eq] at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp only [bind_ok_iff] at h
      obtain ⟨u, h1, -⟩ := h
      unfold declCx; rw [h1]; rfl

/-- **The table conjunct is not a new premise**: every declaration of an accepted program passes it. -/
theorem binders_ok_of_checkProg {p : Prog} (h : checkProg p = .ok ()) {d : Decl} (hd : d ∈ p) :
    (checkBinders p (declCx d) d.body).isOk = true :=
  binders_ok_of_checkDecl (forM_ok _ p (checkProg_forM h) d hd)

end S4Fuel

#print axioms S4Fuel.binders_ok_of_checkProg
