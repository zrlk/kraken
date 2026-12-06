import WeakCore.TermOverCrProm
import WeakCore.TermGuardAWb
import WeakCore.TermKPinA
import WeakCore.TermCohNPCore
/-! The promise-step guard property at `TermGuardA.WinGA` (TermGuardADefs):
`WinGA` is `TermOverCrProm.gaShape` at `AffAt cl.ty` (window (A) `WinA s ⟨l, o⟩` is `WinAU s l o`),
so the generic covers `overCr_prom_otherG` / `overCr_prom_selfG` / `openOverCrProm_holdsG` apply at `WinGA`. -/
namespace TermGuardA

/-- `WinGA` is the `gaShape` guard at `AffAt`. -/
theorem ga_eq_gaShape : WinGA = TermOverCrProm.gaShape (fun cl o => AffAt cl.ty o) := rfl

/-- **`WinGA` is a promise-step guard.** -/
theorem promGuardOK_GA : TermOverCrProm.PromGuardOK WinGA :=
  TermOverCrProm.promGuardOK_gaShape (fun cl o => AffAt cl.ty o)

/-- **The cover after a promise step, at `WinGA`** (`OpenOverCrPromG` at `WinGA`). -/
theorem openOverCrProm_holdsGA {p : CoreTerm.Prog} {k : Promises.Knobs} {arch : WeakMem.Arch}
    {Sp : TermRun.Cfg → TermRun.Cfg → Prop} {Init : TermSound.Res} {MintOK : TermSound.Res → Prop} {c0 : TermRun.Cfg}
    {plantOf : TermRun.Cfg → TermCut.GEnv → Nat → WeakMem.Address → WeakMem.Val → WeakMem.Ts → WeakMem.AllocLabel → Option WeakMem.Ts}
    {plantN : TermRun.Cfg → TermCut.GEnv → Nat → WeakMem.Address → WeakMem.Val → WeakMem.Ts → WeakMem.AllocLabel → Nat} :
    TermOverCrProm.OpenOverCrPromG p k arch Sp Init MintOK c0 WinGA plantOf plantN :=
  TermOverCrProm.openOverCrProm_holdsG promGuardOK_GA

/-- At `WinGA`, `OverCrGG` is `OverCrGA` (same body). -/
theorem overCrGG_GA {Eg : TermCut.GEnv} {c : TermRun.Cfg} {cv : Nat → WeakMem.Ts → TermSound.Res} :
    TermGuardG.OverCrGG WinGA Eg c cv ↔ OverCrGA Eg c cv := Iff.rfl

end TermGuardA

#print axioms TermGuardA.promGuardOK_GA
#print axioms TermGuardA.openOverCrProm_holdsGA
#print axioms TermGuardA.overCrGG_GA
