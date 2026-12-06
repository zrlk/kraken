import WeakCore.TermStartW
import WeakCore.TermSpawnEntry
/-! # TermStartLEntry: two-variable entry frames

The binding start's wrapper begins with two variables, the start argument `a` and the line component `ln`
(`TermStartL.bcxL`). `TermSpawn.finv_entry` and `TermStartW.heldOK_entry` are stated for the one-variable env
`[("a", t, ws)]`; these are their two-variable twins, with the same proofs over a two-name lookup.
-/

namespace TermStartLEntry
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)
open TermSpawnSim

/-- The two-variable entry context's lookup: `a` and `ln`, and nothing else. -/
theorem find2 {t u : Ty} {x : String} {e : String × Ty × Bool}
    (h : ([("a", t, true), ("ln", u, true)] : List (String × Ty × Bool)).find? (·.1 == x) = some e) :
    (x = "a" ∧ e = ("a", t, true)) ∨ (x = "ln" ∧ e = ("ln", u, true)) := by
  by_cases ha : "a" = x
  · subst ha; simp at h; exact .inl ⟨rfl, h.symm⟩
  · have ha' : ("a" == x) = false := by simpa using ha
    by_cases hl : "ln" = x
    · subst hl; simp [List.find?, ha'] at h; exact .inr ⟨rfl, h.symm⟩
    · have hl' : ("ln" == x) = false := by simpa using hl
      simp [List.find?, ha', hl'] at h

/-- **A two-variable entry frame** `a : t := ws`, `ln : u := vs` at any cut, holding nothing
(`TermSpawn.finv_entry` with a second variable). -/
theorem finv_entry2 {Eg : GEnv} {i : Nat} {S : AllocLabel → Prop} {th : TTh} {t u r : Ty} {ws vs : List Word}
    {K : TEnv → List Word → Prop} (hK : ∀ E ws, K E ws)
    (henv : th.env = [("a", t, ws), ("ln", u, vs)]) (hσ : th.σs = [])
    (hv : VRR (fun _ => 0) (Cut Eg i S) t (shp t) ws .zero) (hlay : Lay [] t t ws)
    (hv' : VRR (fun _ => 0) (Cut Eg i S) u (shp u) vs .zero) (hlay' : Lay [] u u vs) :
    FInv (fun _ => 0) (Cut Eg i S) th.σs K { vars := [("a", t, true), ("ln", u, true)], ret := r } th.env := by
  have hRL : RLink (Cut Eg i S) := RLink_of (Coh_CE (Cut Eg i S)) (CohR_CE (Cut Eg i S))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k t' h; simp at h
  · intro x e hx
    rcases find2 hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨t, ws, by rw [henv]; simp [lookupE], VRR_VR t hRL hv, by rw [hσ]; exact hlay⟩
    · exact ⟨u, vs, by rw [henv]; simp [lookupE], VRR_VR u hRL hv', by rw [hσ]; exact hlay'⟩
  · intro _ _ _ _ _; exact hK _ _
  · refine ⟨fun k _ hk => by rw [hσ] at hk; exact absurd hk (Nat.not_lt_zero _), fun k σ h => by rw [hσ] at h; simp at h,
      fun k _ hk => by rw [hσ] at hk; exact absurd hk (Nat.not_lt_zero _)⟩
  · simp
  · refine ⟨fun k h => by simp [KEnv.ask] at h, fun k h => by simp [KEnv.ask] at h, fun σ h => by rw [hσ] at h; simp at h⟩
  · intro k; exact ⟨rfl, rfl, rfl⟩
  · intro k h; simp [KEnv.ask] at h
  · intro k h; simp [KEnv.ask] at h
  · intro k h; simp [KEnv.ask] at h
  · intro k h; simp [KEnv.ask] at h

/-- **The holdings clause of a two-variable entry frame**, holding nothing (`TermStartW.heldOK_entry` with a
second variable). -/
theorem heldOK_entry2 {η : TEnv} {t u r : Ty} {env : Env} {ws vs : List Word}
    (henv : env = [("a", t, ws), ("ln", u, vs)])
    (hv : VRR (fun _ => 0) η t (shp t) ws .zero) (hv' : VRR (fun _ => 0) η u (shp u) vs .zero) :
    HeldOK (fun _ => 0) η { vars := [("a", t, true), ("ln", u, true)], ret := r } env .zero := by
  refine ⟨by simp, by simp, fun y h => by simp at h, fun _ => .zero, fun x e hx _ => ?_, ?_⟩
  · rcases find2 hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨t, ws, by rw [henv]; simp [lookupE], hv⟩
    · exact ⟨u, vs, by rw [henv]; simp [lookupE], hv'⟩
  · simp only [TermSound.Holds, List.filter, Bool.true_or, List.map, Res.sum_cons, Res.sum_nil, Res.add_zero]
    exact Res.le_refl _

end TermStartLEntry
#print axioms TermStartLEntry.find2
#print axioms TermStartLEntry.finv_entry2
#print axioms TermStartLEntry.heldOK_entry2
