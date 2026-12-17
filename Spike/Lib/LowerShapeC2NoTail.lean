/-
**A lowered body without tail calls has no tail terminator**: `lowerC2`
emits the terminator `tail` only at a source tail call, a point of the body
(`TailOf`). So an `Accepted2` body (which has none) lowers to blocks none
of which ends in a tail call.

- `NoTailR`: no terminator of the closed form a tail call;
- `lowerC2_noTail`: `NoTailR` when no point of the body is a tail call.
-/
import Spike.Lib.LowerShapeC2Shape
import Spike.Lib.Src.CallOrder2

namespace Spike.Lib.LowerShape

open CoreLang CoreTerm
open Scc.IR
open Scc.Lower
open Spike.Lib.LowerNode (TailOf)

/-- **No terminator of the closed form is a tail call**: the open block's
nor any later block's. -/
def NoTailR (r : Res2) : Prop :=
  (∀ g ws, r.term ≠ .tail g ws) ∧ ∀ b ∈ r.blocks, ∀ g ws, b.term ≠ .tail g ws

/-- **`lowerC2` emits a tail terminator only at a source tail call**: with
no tail call at any point of `e` (`TailOf`), no terminator of the closed
form is one. -/
theorem lowerC2_noTail (cx : Scc.Lower.Ctx) :
    ∀ (e : Expr) (env : Env) (n : Nat) (l : Label) (k : Nat) (r : Res2),
      lowerC2 cx env n l k e = some r → (∀ f is a ts, ¬ TailOf (.tail f is a ts) e) → NoTailR r := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro env n l k r hr hnt
    have hnt' : ∀ f is a ts, ¬ TailOf (.tail f is a ts) e := fun f is a ts h => hnt f is a ts (.let_ x op h)
    cases op with
    | add a b =>
      obtain ⟨_, _, _, _, r', -, -, hr', rfl⟩ := lowerC2_add_inv hr
      exact ih _ _ _ _ r' hr' hnt'
    | sub a b =>
      obtain ⟨_, _, _, _, r', -, -, hr', rfl⟩ := lowerC2_sub_inv hr
      exact ih _ _ _ _ r' hr' hnt'
    | call g is a ts =>
      rcases lowerC2_call_inv hr with ⟨_, _, _, r', -, -, -, -, hr', rfl⟩ |
        ⟨_, _, _, _, _, _, _, r', -, -, -, -, hr', rfl⟩
      · exact ih _ _ _ _ r' hr' hnt'
      · exact ih _ _ _ _ r' hr' hnt'
    | newBuf c τ =>
      obtain ⟨_, _, _, _, _, _, _, r', -, -, -, -, -, hr', rfl⟩ := lowerC2_newBuf_inv hr
      exact ih _ _ _ _ r' hr' hnt'
    | xchgAt b i v =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r', -, -, -, -, -, -, -, -, hr', rfl⟩ :=
        lowerC2_xchg_inv hr
      exact ih _ _ _ _ r' hr' hnt'
    | _ =>
      first
      | (obtain ⟨_, _, _, _, r', -, -, hr', rfl⟩ := lowerC2_pure_inv rfl hr
         exact ih _ _ _ _ r' hr' hnt')
      | simp [lowerC2, pureOp] at hr
  | split a x y e ih =>
    intro env n l k r hr hnt
    obtain ⟨_, _, _, _, _, -, -, -, hr'⟩ := lowerC2_split_inv hr
    exact ih _ _ _ _ _ hr' fun f is a' ts h => hnt f is a' ts (.split a x y h)
  | unpack a i x e ih =>
    intro env n l k r hr hnt
    obtain ⟨_, _, -, hr'⟩ := lowerC2_unpack_inv hr
    exact ih _ _ _ _ _ hr' fun f is a' ts h => hnt f is a' ts (.unpack a i x h)
  | ifeq a b yes no ihy ihn =>
    intro env n l k r hr hnt
    obtain ⟨_, _, _, _, ry, rn, -, -, hy, hn, rfl⟩ := lowerC2_ifeq_inv hr
    have hy' := ihy _ _ _ _ _ hy fun f is a' ts h => hnt f is a' ts (.yes a b no h)
    have hn' := ihn _ _ _ _ _ hn fun f is a' ts h => hnt f is a' ts (.no a b yes h)
    refine ⟨fun g ws h => (by cases h), ?_⟩
    intro bl hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with (rfl | hb) | rfl | hb
    · exact hy'.1
    · exact hy'.2 bl hb
    · exact hn'.1
    · exact hn'.2 bl hb
  | ret a =>
    intro env n l k r hr hnt
    obtain ⟨_, _, -, rfl⟩ := lowerC2_ret_inv hr
    exact ⟨fun g ws h => (by cases h), by simp [NoTailR]⟩
  | tail f is a ts =>
    intro env n l k r hr hnt
    exact absurd (.refl _) (hnt f is a ts)
  | _ => intro env n l k r hr; simp [lowerC2] at hr

end Spike.Lib.LowerShape

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerShape.lowerC2_noTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerShape.lowerC2_noTail
