import WeakCore.TermGuardG

/-! # TermGuardGA: the window-or-(A)-at-a-static-unit guard is a guard

`winOrA P`: the window `WinG`, or window (A) at a unit of the cell's type selected by a static
predicate `P` (the guard `TermGuardA.WinGA` is `winOrA AffAt`, by unfolding).  `guardOK_winOrA`: it satisfies
`GuardOK` for every `P`.  This module declares its constants in namespace `TermGuardG` (not `TermGuardGA`).
-/

namespace TermGuardG
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- The window, or (A) at a unit selected by a static predicate of the cell type and offset. -/
abbrev winOrA (P : Ty → Nat → Prop) : Guard :=
  fun E s l cl o tw => TermOverCr.WinG E s l o tw ∨ (P cl.ty o ∧ WinAU s l o tw)

/-- **The window-or-(A) guard is a guard.** -/
theorem guardOK_winOrA (P : Ty → Nat → Prop) : GuardOK (winOrA P) where
  back := fun {_ _ _ _ _ cl _ _} hpre hsub hcoh hfp h => h.imp (guardOK_winG.back (cl := cl) hpre hsub hcoh hfp)
    fun h => ⟨h.1, winAU_back hpre hsub hcoh h.2⟩
  win := fun h => h.elim (fun h => h.1) fun h => h.2
  cut := fun h => h

end TermGuardG

#print axioms TermGuardG.guardOK_winOrA
