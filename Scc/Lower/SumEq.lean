import Scc.Lower.Sum
import WeakCore.TermRun

/-!
# The sum lowering's arm functions are WeakCore's

`Scc.Lower.Sum` restates WeakCore's `TermRun.armsOf`, `sumHead`, `armK`, `isPtrish` and
`zeroIdx .niche` so that the lowering does not import `TermRun`; these theorems tie the copies
to WeakCore's, so a change there breaks the build.
-/

open CoreLang

namespace Scc.Lower.SumEq

theorem armsOf_eq : ∀ t : Ty, Sum.armsOf t = TermRun.armsOf t := by
  intro t
  induction t with
  | sum a b iha ihb => simp only [Sum.armsOf, TermRun.armsOf, iha, ihb]
  | mu t ih => simpa only [Sum.armsOf, TermRun.armsOf] using ih
  | tex _ t ih => simpa only [Sum.armsOf, TermRun.armsOf] using ih
  | iall t ih => simpa only [Sum.armsOf, TermRun.armsOf] using ih
  | iex t ih => simpa only [Sum.armsOf, TermRun.armsOf] using ih
  | refine t _ ih => simpa only [Sum.armsOf, TermRun.armsOf] using ih
  | _ => rfl

theorem sumHead_eq : ∀ t : Ty, Sum.sumHead t = TermRun.sumHead t := by
  intro t
  induction t with
  | mu t ih => simpa only [Sum.sumHead, TermRun.sumHead] using ih
  | tex _ t ih => simpa only [Sum.sumHead, TermRun.sumHead] using ih
  | iall t ih => simpa only [Sum.sumHead, TermRun.sumHead] using ih
  | iex t ih => simpa only [Sum.sumHead, TermRun.sumHead] using ih
  | refine t _ ih => simpa only [Sum.sumHead, TermRun.sumHead] using ih
  | _ => rfl

/-- The kinds correspond one for one. -/
def kindOf : Sum.Kind → TermRun.ArmK
  | .ptr => .ptr | .opt => .opt | .nil => .nil | .wide => .wide

theorem armK_eq (t : Ty) : kindOf (Sum.armK t) = TermRun.armK t := by
  simp only [Sum.armK, TermRun.armK]
  split <;> (try split) <;> (try split) <;> rfl

theorem isPtrish_eq (t : Ty) : Sum.isPtrish t = TermRun.isPtrish t := by
  simp only [Sum.isPtrish, TermRun.isPtrish, ← armK_eq]
  cases Sum.armK t <;> rfl

theorem zeroArm_eq (t : Ty) : Sum.zeroArm t = TermRun.zeroIdx .niche (TermRun.armsOf t) := by
  simp only [Sum.zeroArm, TermRun.zeroIdx, armsOf_eq]

end Scc.Lower.SumEq
