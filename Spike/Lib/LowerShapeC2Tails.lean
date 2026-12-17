/-
**`lowerC2`'s tail terminators are its source's tail calls**: every `tail`
terminator of the closed form of a term goes to `Names.user f` for a tail
call of `f` at a point of the term (`TailOf`), at every predicate `Q` of
the term's tail callees (`lowerC2_noTail`'s generalisation).

- `TailsR`: every tail terminator of a closed form goes to a user name of a
  callee with `Q`;
- `lowerC2_tails`.
-/
import Spike.Lib.LowerShapeC2NoTail

namespace Spike.Lib.LowerShape

open CoreLang CoreTerm
open Scc.IR
open Scc.Lower
open Spike.Lib.LowerNode (TailOf)

/-- **Every tail terminator of the closed form goes to a user name of a
callee with `Q`**: the open block's and every later block's. -/
def TailsR (Q : String → Prop) (r : Res2) : Prop :=
  (∀ g ws, r.term = .tail g ws → ∃ f, g = Names.user f ∧ Q f) ∧
    ∀ b ∈ r.blocks, ∀ g ws, b.term = .tail g ws → ∃ f, g = Names.user f ∧ Q f

/-- **`lowerC2`'s tail terminators go to its tail callees**: at every
predicate `Q` holding at every tail call at a point of `e`. -/
theorem lowerC2_tails (cx : Scc.Lower.Ctx) :
    ∀ (e : Expr) (env : Env) (n : Nat) (l : Label) (k : Nat) (r : Res2),
      lowerC2 cx env n l k e = some r → ∀ (Q : String → Prop), (∀ f is a ts, TailOf (.tail f is a ts) e → Q f) →
        TailsR Q r := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro env n l k r hr Q hnt
    have hnt' : ∀ f is a ts, TailOf (.tail f is a ts) e → Q f := fun f is a ts h => hnt f is a ts (.let_ x op h)
    cases op with
    | add a b =>
      obtain ⟨_, _, _, _, r', -, -, hr', rfl⟩ := lowerC2_add_inv hr
      exact ih _ _ _ _ r' hr' Q hnt'
    | sub a b =>
      obtain ⟨_, _, _, _, r', -, -, hr', rfl⟩ := lowerC2_sub_inv hr
      exact ih _ _ _ _ r' hr' Q hnt'
    | call g is a ts =>
      rcases lowerC2_call_inv hr with ⟨_, _, _, r', -, -, -, -, hr', rfl⟩ |
        ⟨_, _, _, _, _, _, _, r', -, -, -, -, hr', rfl⟩
      · exact ih _ _ _ _ r' hr' Q hnt'
      · exact ih _ _ _ _ r' hr' Q hnt'
    | newBuf c τ =>
      obtain ⟨_, _, _, _, _, _, _, r', -, -, -, -, -, hr', rfl⟩ := lowerC2_newBuf_inv hr
      exact ih _ _ _ _ r' hr' Q hnt'
    | xchgAt b i v =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r', -, -, -, -, -, -, -, -, hr', rfl⟩ :=
        lowerC2_xchg_inv hr
      exact ih _ _ _ _ r' hr' Q hnt'
    | _ =>
      first
      | (obtain ⟨_, _, _, _, r', -, -, hr', rfl⟩ := lowerC2_pure_inv rfl hr
         exact ih _ _ _ _ r' hr' Q hnt')
      | simp [lowerC2, pureOp] at hr
  | split a x y e ih =>
    intro env n l k r hr Q hnt
    obtain ⟨_, _, _, _, _, -, -, -, hr'⟩ := lowerC2_split_inv hr
    exact ih _ _ _ _ _ hr' Q fun f is a' ts h => hnt f is a' ts (.split a x y h)
  | unpack a i x e ih =>
    intro env n l k r hr Q hnt
    obtain ⟨_, _, -, hr'⟩ := lowerC2_unpack_inv hr
    exact ih _ _ _ _ _ hr' Q fun f is a' ts h => hnt f is a' ts (.unpack a i x h)
  | ifeq a b yes no ihy ihn =>
    intro env n l k r hr Q hnt
    obtain ⟨_, _, _, _, ry, rn, -, -, hy, hn, rfl⟩ := lowerC2_ifeq_inv hr
    have hy' := ihy _ _ _ _ _ hy Q fun f is a' ts h => hnt f is a' ts (.yes a b no h)
    have hn' := ihn _ _ _ _ _ hn Q fun f is a' ts h => hnt f is a' ts (.no a b yes h)
    refine ⟨fun g ws h => (by cases h), ?_⟩
    intro bl hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with (rfl | hb) | rfl | hb
    · exact hy'.1
    · exact hy'.2 bl hb
    · exact hn'.1
    · exact hn'.2 bl hb
  | ret a =>
    intro env n l k r hr Q hnt
    obtain ⟨_, _, -, rfl⟩ := lowerC2_ret_inv hr
    exact ⟨fun g ws h => (by cases h), by simp⟩
  | tail f is a ts =>
    intro env n l k r hr Q hnt
    obtain ⟨-, t, ws, -, -, rfl⟩ := lowerC2_tail_inv hr
    refine ⟨fun g ws' h => ?_, by simp⟩
    cases h
    exact ⟨f, rfl, hnt f is a ts (TailOf.refl _)⟩
  | _ => intro env n l k r hr; simp [lowerC2] at hr

end Spike.Lib.LowerShape

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerShape.lowerC2_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerShape.lowerC2_tails
