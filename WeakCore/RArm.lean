import WeakCore.RCoarse
import WeakCore.KindSound

/-! The no-allocation arm rule, the type level.  A value of a closed type `t` is built by an allocation exactly
when `isBoxed t` (TermRun `injM`): `t` has a sum head and tier `boxed`.  The static check `armOK` on a checker type
`U` (head neither a sum nor a type variable, or tier not boxed) implies `isBoxed (close σs U) = false` for EVERY
instance `σs`; a type-variable head always has tier `boxed`, so it is refused. -/
namespace RSkel
open CoreLang CoreTerm TermRun TermSound RCoarse




theorem entriesOK_mem {tbl : List (String × Ty)} {x : String} {U : Ty} (h : entriesOK tbl x = true)
    (hm : (x, U) ∈ tbl) : armOK U = true := by
  have := List.all_eq_true.1 h _ hm
  simpa using this

/-- Substitution keeps a head that is neither a sum nor a type variable. -/
theorem sumHead_subst_of_headSV (σs : List Ty) : ∀ (t : Ty) (c d : Nat), headSV t = false →
    sumHead (substTs σs c d t) = false := by
  intro t
  induction t with
  | refine t ψ ih => intro c d h; exact ih c d h
  | iall t ih => intro c d h; exact ih c (d + 1) h
  | iex t ih => intro c d h; exact ih c (d + 1) h
  | mu t ih => intro c d h; exact ih (c + 1) d h
  | tex κ t ih => intro c d h; exact ih (c + 1) d h
  | sum a b _ _ => intro c d h; simp [headSV] at h
  | tvar k => intro c d h; simp [headSV] at h
  | _ => intro c d _; rfl

/-- An arm set whose largest width is unknown has a wide arm. -/
theorem wide_of_maxW_none : ∀ (t : Ty) (ρ : Ctx), (info ρ t).arms.maxW = none → 1 ≤ (info ρ t).arms.wide := by
  intro t
  induction t with
  | sum a b iha ihb =>
      intro ρ h
      have e : (info ρ (.sum a b)).arms = (info ρ a).arms.combine (info ρ b).arms := by
        simp only [info]; split <;> (try split) <;> rfl
      rw [e] at h ⊢
      simp only [Arms.combine] at h ⊢
      cases ha : (info ρ a).arms.maxW with
      | none => have := iha ρ ha; omega
      | some x =>
          cases hb : (info ρ b).arms.maxW with
          | none => have := ihb ρ hb; omega
          | some y => rw [ha, hb] at h; simp at h
  | mu t ih => intro ρ h; exact ih _ h
  | tex κ t ih => intro ρ h; exact ih _ h
  | iall t ih => intro ρ h; exact ih _ h
  | iex t ih => intro ρ h; exact ih _ h
  | refine t ψ ih => intro ρ h; exact ih _ h
  | void => intro ρ h; simp [info, Arms.empty] at h
  | ptr μ t _ => intro ρ h; simp [info, Arms.ptrArm] at h
  | ptrOpt μ t _ => intro ρ h; simp [info, Arms.optArm] at h
  | loc μ t _ => intro ρ h; simp [info, Arms.optArm] at h
  | _ =>
      intro ρ h
      simp only [info, Info.leaf, Arms.leaf] at h ⊢
      split at h <;> simp_all

/-- A tier that is not `boxed` has a known largest width. -/
theorem maxW_of_tier {t : Ty} (h : t.tier ≠ .boxed) : ((info Ty.top t).arms.maxW).isSome = true := by
  cases hm : (info Ty.top t).arms.maxW with
  | some _ => rfl
  | none =>
      have hw := wide_of_maxW_none t Ty.top hm
      exfalso; apply h
      unfold Ty.tier Arms.tier
      rw [hm]
      have : ¬((info Ty.top t).arms.wide = 0 ∧ (info Ty.top t).arms.slots ≤ tagSlots) := fun h2 => by omega
      simp [this]

/-- **Instantiation keeps a non-boxed tier.** -/
theorem tier_close {t : Ty} (σs : List Ty) (h : t.tier ≠ .boxed) : (close σs t).tier = t.tier := by
  have e := (KindSound.info_subst σs t 0 0).2 (maxW_of_tier h)
  unfold Ty.tier close
  rw [e]

/-- **The arm rule is instance-proof**: no instance of an `armOK` type is boxed. -/
theorem armOK_close {U : Ty} (σs : List Ty) (h : armOK U = true) : isBoxed (close σs U) = false := by
  unfold armOK at h
  unfold isBoxed
  cases hh : headSV U with
  | false => simp [close, sumHead_subst_of_headSV σs U 0 0 hh]
  | true =>
      rw [hh] at h
      have ht : U.tier ≠ .boxed := by simpa using h
      rw [tier_close σs ht]
      simp [ht]

/-- A run-time type that agrees with an `armOK` checker type up to `cs` is not boxed. -/
theorem notBoxed_of_cs {rt U : Ty} {σs : List Ty} (hU : armOK U = true) (h : cs rt = cs (close σs U)) :
    isBoxed rt = false := by
  have h1 := armOK_close σs hU
  unfold isBoxed at h1 ⊢
  rw [sumHead_of_cs h, tier_of_cs h]; exact h1

end RSkel

#print axioms RSkel.armOK_close
#print axioms RSkel.notBoxed_of_cs
