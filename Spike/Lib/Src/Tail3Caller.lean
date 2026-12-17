/-
**A tail call's caller in an `Accepted3a` program**: a compiled block
whose body tail-calls `g` is an ordinary block (`plain3`: `main` and the
setup block are `body2` bodies, which make no tail call), so it returns
`Int`; and `g`'s rank is at most its own (`rank_tail`).

- `retTy_of_tail3`: the caller returns `Int`;
- `tail3_caller`: at a tail call at a `TailOf` a compiled block's body, the
  rank and the return type;
- `plainCalls_of_tailOf`, `rank_plain`, `plain3_rank`: a plain callee's rank
  is below its caller's.
-/
import Spike.Lib.Src.Accepted3Of2
import Spike.Lib.Src.G1Facts3

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Scc.Lower

/-- **A compiled block with a tail call returns `Int`**: its `decl3` is
`plain3`'s (`main2`'s and `setup2`'s bodies are `body2`'s, with no tail
call, `body2_calls`). -/
theorem retTy_of_tail3 {p : Prog} (hp : Accepted3a p = true) {d : Decl} (hd : d ∈ compiled2 p) {g : String}
    (hg : g ∈ tailCalls d.body) : d.retTy = .int := by
  obtain ⟨hdp, hdc⟩ := List.mem_filter.1 hd
  have hdc' : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false := by simpa using hdc
  obtain ⟨-, hn, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨hne, hnl⟩ := Spike.Lib.LowerShape.ne_nl3 hp hdp hdc'
  obtain ⟨E, hE, -, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hn List.nodup_nil (by simp) d hdp
  have hx : (hasPrint p && d.name == "printL") = false := by
    cases hpr : hasPrint p <;> simp_all
  have h2 : ∀ {cx : Cx2} {cs bufs : List (String × Nat)} {scope : List String},
      body2 cx cs bufs scope d.body = true → False := fun h => by
    have := (body2_calls h).2
    rw [this] at hg
    cases hg
  unfold decl3 at hE
  simp only [hne, hx, Bool.false_eq_true, ↓reduceIte] at hE
  split at hE
  · simp only [main2, Bool.and_eq_true] at hE
    exact (h2 hE.2).elim
  · split at hE
    · split at hE
      · simp only [setup2, Bool.and_eq_true] at hE
        exact (h2 hE.2).elim
      · simp only [plain3, Bool.and_eq_true, beq_iff_eq] at hE
        exact hE.1.1.2
    · simp only [plain3, Bool.and_eq_true, beq_iff_eq] at hE
      exact hE.1.1.2

/-- **A tail call's caller**: at a tail call of `g` at a `TailOf` the body
of a compiled block `d`, `g`'s rank is at most `d`'s (`rank_tail`, `g`
among the body's tail callees, `tailCalls_of_tailOf`) and `d` returns
`Int` (`retTy_of_tail3`). -/
theorem tail3_caller {p : Prog} (hp : Accepted3a p = true) {d : Decl} (hd : d ∈ compiled2 p) {g : String}
    {is : List String} {a : At} {ts : List Ty} (ht : TailOf (.tail g is a ts) d.body) :
    rankIn (ranks p) g ≤ rankIn (ranks p) d.name ∧ d.retTy = .int := by
  obtain ⟨c, hb, -⟩ := body3_of_compiled3 hp hd
  have hg := tailCalls_of_tailOf ht hb
  obtain ⟨-, hn, -, -, -, -, -, -, -, hrk, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  exact ⟨rank_tail hrk hn (List.mem_filter.1 hd).1 hg, retTy_of_tail3 hp hd hg⟩

/-- **A call at a point of a `body3` body is one of its plain callees.** -/
theorem plainCalls_of_tailOf {cx : Cx3} {x g : String} {is : List String} {a : At} {ts : List Ty} {e' : Expr} :
    ∀ {e : Expr}, TailOf (.let_ x (.call g is a ts) e') e →
      ∀ {cs bufs : List (String × Nat)} {scope : List String}, body3 cx cs bufs scope e = true →
        g ∈ plainCalls e := by
  intro e h
  induction h with
  | refl => intro _ _ _ _; simp [plainCalls]
  | let_ y op _ ih =>
    intro cs bufs scope hb
    obtain ⟨_, _, _, hb'⟩ := body3_let_tail hb
    have := ih hb'
    cases op <;> simp [plainCalls, this]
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
    simp only [plainCalls, List.mem_append]
    exact .inl (ih hb.1.2)
  | no a b yes _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    simp only [plainCalls, List.mem_append]
    exact .inr (ih hb.2)
  | _ => intro cs bufs scope hb; simp [body3] at hb

/-- **A plain callee's rank is below its caller's** (`rankOk3`: the ranks
are a solution of `rankStep`). -/
theorem rank_plain {p : Prog} (hr : rankOk3 p = true) (hn : (p.map (·.name)).Nodup) {d : Decl} (hd : d ∈ p)
    {g : String} (hg : g ∈ plainCalls d.body) : rankIn (ranks p) g + 1 ≤ rankIn (ranks p) d.name := by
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
  exact Nat.le_trans (mem_le_foldl_max (fun g => rankIn (ranks p) g + 1) _ 0 hg) (Nat.le_max_left _ _)

/-- **A plain call's callee ranks below its caller**: at a call of `g` at a
`TailOf` the body of a compiled block `d` (`plainCalls_of_tailOf`,
`rank_plain`). -/
theorem plain3_rank {p : Prog} (hp : Accepted3a p = true) {d : Decl} (hd : d ∈ compiled2 p) {x g : String}
    {is : List String} {a : At} {ts : List Ty} {e' : Expr} (ht : TailOf (.let_ x (.call g is a ts) e') d.body) :
    rankIn (ranks p) g < rankIn (ranks p) d.name := by
  obtain ⟨c, hb, -⟩ := body3_of_compiled3 hp hd
  have hg := plainCalls_of_tailOf ht hb
  obtain ⟨-, hn, -, -, -, -, -, -, -, hrk, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  exact rank_plain hrk hn (List.mem_filter.1 hd).1 hg

end Spike.Lib.LowerNode

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerNode.retTy_of_tail3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.retTy_of_tail3

/-- info: 'Spike.Lib.LowerNode.tail3_caller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.tail3_caller

/-- info: 'Spike.Lib.LowerNode.plainCalls_of_tailOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.plainCalls_of_tailOf

/-- info: 'Spike.Lib.LowerNode.rank_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.rank_plain

/-- info: 'Spike.Lib.LowerNode.plain3_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.plain3_rank
