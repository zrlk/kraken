/-
**The call ranks along a tail call** (`Accepted3a`'s `rankOk3`): a tail
callee's rank is at most the caller's.

- `le_foldl_max`, `mem_le_foldl_max`: the running maximum;
- `tailCalls_of_tailOf`: a tail call at a point of a `body3` body is one of
  the body's tail callees;
- `lookup_map_name`: a block's entry in a table keyed by distinct names;
- `rank_tail`: from `rankOk3`, a tail callee's rank is at most the caller's.
-/
import Scc.Lower.Spec3
import Spike.Lib.Src.CallOrder2

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Scc.Lower (Cx3 body3 tailCalls plainCalls rankIn rankStep ranks rankOk3)

theorem le_foldl_max {α : Type} (f : α → Nat) : ∀ (l : List α) (b : Nat), b ≤ l.foldl (fun a g => max a (f g)) b
  | [], _ => Nat.le_refl _
  | x :: l, b => Nat.le_trans (Nat.le_max_left b (f x)) (le_foldl_max f l _)

theorem mem_le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (b : Nat) {x : α}, x ∈ l → f x ≤ l.foldl (fun a g => max a (f g)) b
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: l, b, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right b (f x)) (le_foldl_max f l _)
    · exact mem_le_foldl_max f l _ h

/-- **A tail call at a point of a `body3` body is one of its tail callees.** -/
theorem tailCalls_of_tailOf {cx : Cx3} {g : String} {is : List String} {a : At} {ts : List Ty} :
    ∀ {e : Expr}, TailOf (.tail g is a ts) e →
      ∀ {cs bufs : List (String × Nat)} {scope : List String}, body3 cx cs bufs scope e = true → g ∈ tailCalls e := by
  intro e h
  induction h with
  | refl => intro _ _ _ _; simp [tailCalls]
  | let_ x op _ ih =>
    intro cs bufs scope hb
    show g ∈ tailCalls _
    cases op with
    | newBuf n τ =>
      simp only [body3, Bool.and_eq_true] at hb
      have h2 := hb.2
      split at h2
      · simp only [Bool.and_eq_true] at h2; exact ih h2.2
      · cases h2
    | xchgAt b i v =>
      cases b <;> cases i <;> simp only [body3, Bool.and_eq_true, Bool.false_eq_true] at hb
      exact ih hb.2
    | call g' is' a' ts' =>
      simp only [body3, Bool.and_eq_true] at hb
      exact ih hb.2
    | _ =>
      first
        | (simp only [body3, Bool.and_eq_true] at hb; exact ih hb.2)
        | (simp [body3] at hb)
  | split a x y _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih hb.2
  | unpack a i x _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih hb.2
  | yes a b no _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    simp only [tailCalls, List.mem_append]
    exact .inl (ih hb.1.2)
  | no a b yes _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    simp only [tailCalls, List.mem_append]
    exact .inr (ih hb.2)
  | _ => intro cs bufs scope hb; simp [body3] at hb

/-- **A block's entry in a table keyed by distinct names.** -/
theorem lookup_map_name {v : Decl → Nat} :
    ∀ {p : Prog}, (p.map (·.name)).Nodup → ∀ {d : Decl}, d ∈ p →
      (p.map fun d => (d.name, v d)).lookup d.name = some (v d)
  | [], _, _, h => absurd h List.not_mem_nil
  | d' :: p, hn, d, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · have hne : d.name ≠ d'.name := fun he => hn.1 (List.mem_map.2 ⟨d, h, he⟩)
      have : (d.name == d'.name) = false := by simpa using hne
      simp only [List.map_cons, List.lookup, this]
      exact lookup_map_name hn.2 h

/-- **A tail callee's rank is at most the caller's** (`rankOk3`: the ranks
are a solution of `rankStep`). -/
theorem rank_tail {p : Prog} (hr : rankOk3 p = true) (hn : (p.map (·.name)).Nodup) {d : Decl} (hd : d ∈ p)
    {g : String} (hg : g ∈ tailCalls d.body) : rankIn (ranks p) g ≤ rankIn (ranks p) d.name := by
  have he : rankStep p (ranks p) = ranks p := by simpa [rankOk3] using hr
  have hl := lookup_map_name (v := fun d => max ((plainCalls d.body).foldl (fun a g => max a (rankIn (ranks p) g + 1)) 0)
    ((tailCalls d.body).foldl (fun a g => max a (rankIn (ranks p) g)) 0)) hn hd
  have : rankIn (ranks p) d.name = max ((plainCalls d.body).foldl (fun a g => max a (rankIn (ranks p) g + 1)) 0)
      ((tailCalls d.body).foldl (fun a g => max a (rankIn (ranks p) g)) 0) := by
    have h2 : rankIn (rankStep p (ranks p)) d.name = max ((plainCalls d.body).foldl
        (fun a g => max a (rankIn (ranks p) g + 1)) 0)
        ((tailCalls d.body).foldl (fun a g => max a (rankIn (ranks p) g)) 0) := by
      show ((rankStep p (ranks p)).lookup d.name).getD 0 = _
      unfold rankStep
      rw [hl]
      rfl
    rw [he] at h2
    exact h2
  rw [this]
  exact Nat.le_trans (mem_le_foldl_max (fun g => rankIn (ranks p) g) _ 0 hg) (Nat.le_max_right _ _)

end Spike.Lib.LowerNode
