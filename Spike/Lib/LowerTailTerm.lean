/-
**A tail call in the closed form** (generic over the ISA): a tail call of
`g` at a `TailOf` a term is a `tail` terminator to `Names.user g` among the
terminators of the term's closed form (`lowerC2`).

- `allTerms`: a closed form's terminators (its open block's and every later
  block's);
- `lowerC2_let_subT`: a `let`'s body's closed form's terminators are the
  `let`'s;
- `tail_mem_lowerC2`: a tail call at a `TailOf` is a terminator of the
  closed form.
-/
import Spike.Lib.LowerShapeC2
import Spike.Lib.Src.CallOrder2

namespace Spike.Lib.LowerShape

open CoreLang CoreTerm
open Spike.Lib.LowerNode (TailOf)

/-- **A closed form's terminators**: its open block's and every later block's. -/
def allTerms (r : Res2) : List Scc.IR.Term := r.term :: r.blocks.map (·.term)

/-- **A `let`'s body's closed form inside the `let`'s**: every terminator of
the body's closed form (at some environment, counter and label counter) is
one of the `let`'s. -/
theorem lowerC2_let_subT {cx : Scc.Lower.Ctx} {env : Scc.Lower.Env} {n : Nat} {l : Scc.IR.Label} {k : Nat}
    {y : String} {op : Op} {e : Expr} {r : Res2} (hr : lowerC2 cx env n l k (.let_ y op e) = some r) :
    ∃ env' n' k' r', lowerC2 cx env' n' l k' e = some r' ∧
      ∀ t ∈ allTerms r', t ∈ allTerms r := by
  cases op
  all_goals first
    | (obtain ⟨t, ws, sc, hq, r', -, -, he, rfl⟩ := lowerC2_pure_inv rfl hr
       exact ⟨_, _, _, r', he, fun t ht => ht⟩)
    | (simp [lowerC2, pureOp] at hr; done)
    | skip
  · obtain ⟨_, _, _, _, r', -, -, he, rfl⟩ := lowerC2_add_inv hr
    exact ⟨_, _, _, r', he, fun t ht => ht⟩
  · obtain ⟨_, _, _, _, r', -, -, he, rfl⟩ := lowerC2_sub_inv hr
    exact ⟨_, _, _, r', he, fun t ht => ht⟩
  · obtain ⟨_, _, _, _, _, _, _, r', -, -, -, -, -, he, rfl⟩ := lowerC2_newBuf_inv hr
    exact ⟨_, _, _, r', he, fun t ht => ht⟩
  · rcases lowerC2_call_inv hr with
      ⟨_, _, _, r', -, -, -, -, he, rfl⟩ | ⟨_, _, _, _, _, _, _, r', -, -, -, -, he, rfl⟩
    · exact ⟨_, _, _, r', he, fun t ht => ht⟩
    · exact ⟨_, _, _, r', he, fun t ht => ht⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r', -, -, -, -, -, -, -, -, he, rfl⟩ :=
      lowerC2_xchg_inv hr
    exact ⟨_, _, _, r', he, fun t ht => ht⟩

/-- **A tail call at a `TailOf` a term is in its closed form**: a tail call
of `g` at a `TailOf` `e` is a `tail` terminator to `Names.user g` among the
terminators of `e`'s closed form. -/
theorem tail_mem_lowerC2 {cx : Scc.Lower.Ctx} {g : String} {is : List String} {a : At} {ts : List Ty}
    {e : Expr} (ht : TailOf (.tail g is a ts) e) :
    ∀ {env : Scc.Lower.Env} {n : Nat} {l : Scc.IR.Label} {k : Nat} {r : Res2},
      lowerC2 cx env n l k e = some r → ∃ ws, Scc.IR.Term.tail (Scc.Lower.Names.user g) ws ∈ allTerms r := by
  induction ht with
  | refl =>
    intro env n l k r hr
    obtain ⟨-, t, ws, -, -, rfl⟩ := lowerC2_tail_inv hr
    exact ⟨ws, by simp [allTerms]⟩
  | let_ y op _ ih =>
    intro env n l k r hr
    obtain ⟨_, _, _, r', he, hsub⟩ := lowerC2_let_subT hr
    obtain ⟨ws, hm⟩ := ih he
    exact ⟨ws, hsub _ hm⟩
  | split a' y z _ ih =>
    intro env n l k r hr
    obtain ⟨_, _, _, _, _, -, -, -, he⟩ := lowerC2_split_inv hr
    exact ih he
  | unpack a' i y _ ih =>
    intro env n l k r hr
    obtain ⟨_, _, -, he⟩ := lowerC2_unpack_inv hr
    exact ih he
  | unpackT a' α y _ ih =>
    intro env n l k r hr
    simp [lowerC2] at hr
  | yes a' b no _ ih =>
    intro env n l k r hr
    obtain ⟨_, _, _, _, ry, rn, -, -, hy, -, rfl⟩ := lowerC2_ifeq_inv hr
    obtain ⟨ws, hm⟩ := ih hy
    refine ⟨ws, ?_⟩
    simp only [allTerms, List.mem_cons, List.map_append, List.map_cons, List.mem_append, List.mem_map] at hm ⊢
    rcases hm with hm | ⟨b, hb, hm⟩
    · exact .inr (.inl (.inl hm))
    · exact .inr (.inl (.inr ⟨b, hb, hm⟩))
  | no a' b yes _ ih =>
    intro env n l k r hr
    obtain ⟨_, _, _, _, ry, rn, -, -, -, hn, rfl⟩ := lowerC2_ifeq_inv hr
    obtain ⟨ws, hm⟩ := ih hn
    refine ⟨ws, ?_⟩
    simp only [allTerms, List.mem_cons, List.map_append, List.map_cons, List.mem_append, List.mem_map] at hm ⊢
    rcases hm with hm | ⟨b, hb, hm⟩
    · exact .inr (.inr (.inl hm))
    · exact .inr (.inr (.inr ⟨b, hb, hm⟩))
  | lt => intro env n l k r hr; simp [lowerC2] at hr
  | ge => intro env n l k r hr; simp [lowerC2] at hr
  | null => intro env n l k r hr; simp [lowerC2] at hr
  | nonnull => intro env n l k r hr; simp [lowerC2] at hr
  | casOk => intro env n l k r hr; simp [lowerC2] at hr
  | casFail => intro env n l k r hr; simp [lowerC2] at hr
  | caseL => intro env n l k r hr; simp [lowerC2] at hr
  | caseR => intro env n l k r hr; simp [lowerC2] at hr

end Spike.Lib.LowerShape

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerShape.tail_mem_lowerC2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerShape.tail_mem_lowerC2
