import WeakCore.TermGuardGA
import WeakCore.TermGuardAWb
import WeakCore.TermOwnCMain
import WeakCore.TermOverCrA3

/-! # TermGuardAOK: the guard `WinGA` is a guard

`TermGuardA.WinGA` is `TermGuardG.winOrA TermGuardA.AffAt` by unfolding (`WinA s ⟨l, o⟩ tw` is `WinAU s l o tw`),
so `guardOK_winOrA` gives `GuardOK WinGA`; the own covers then hold at `WinGA`.
-/

namespace TermGuardA
open CoreLang CoreTerm TermRun TermSound

/-- **`WinGA` is a guard.** -/
theorem guardOK_WinGA : TermGuardG.GuardOK WinGA := TermGuardG.guardOK_winOrA AffAt

variable {Sp : TermRun.Cfg → TermRun.Cfg → Prop}

/-- The own cover at the `KindA` steps, at guard `WinGA`. -/
theorem ownA_WinGA {p : Prog} {k : Promises.Knobs} {arch : WeakMem.Arch} {Init : TermSound.Res}
    {MintOK : TermSound.Res → Prop} {c0 : TermRun.Cfg} :
    TermOverCrBII.OpenOverCrOwnKG p k arch Sp Init MintOK c0 WinGA TermOverCrBII.KindA :=
  TermOverCrA3.openOverCrOwnAG_of guardOK_WinGA

/-- The own cover at the `KindC` steps, at guard `WinGA`. -/
theorem ownC_WinGA {p : Prog} {k : Promises.Knobs} {arch : WeakMem.Arch} {Init : TermSound.Res}
    {MintOK : TermSound.Res → Prop} {c0 : TermRun.Cfg} (hsc : TermInterf.StepScopeF p k arch Sp Init MintOK c0) :
    TermOverCrBII.OpenOverCrOwnKG p k arch Sp Init MintOK c0 WinGA TermOverCrBII.KindC :=
  TermOwnCMain.ownC_of_provG guardOK_WinGA hsc

/-- The own cover at every step kind, at guard `WinGA`. -/
theorem own_WinGA {p : Prog} {k : Promises.Knobs} {arch : WeakMem.Arch} {Init : TermSound.Res}
    {MintOK : TermSound.Res → Prop} {c0 : TermRun.Cfg} (hsc : TermInterf.StepScopeF p k arch Sp Init MintOK c0) :
    TermOverCrBII.OpenOverCrOwnKG p k arch Sp Init MintOK c0 WinGA (fun _ _ _ => True) :=
  TermOverCrBII.openOverCrOwnKG_of ownA_WinGA (ownC_WinGA hsc)

end TermGuardA

#print axioms TermGuardA.guardOK_WinGA
#print axioms TermGuardA.ownA_WinGA
#print axioms TermGuardA.ownC_WinGA
#print axioms TermGuardA.own_WinGA
