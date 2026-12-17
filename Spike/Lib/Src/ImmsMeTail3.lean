/-
**The theorem's immediates at a tail block's points** (`Accepted3a`): `imms2Me_tailAt2` for `Accepted3a` programs. A
point of a compiled block is a `body3` term whose tail callees are the
ordinary blocks (`plainNames`), and `main` is not one, so neither setup key
(both end in a tail call of `main`) is a point.
-/
import Spike.Lib.Src.ImmsMeTail
import Spike.Lib.LowerC3IR

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Scc.Lower (Cx3 body3 plainNames Accepted3a)

/-- **A `let`'s body is a `body3` term** when the `let` is. -/
theorem body3_let_tail {c : Cx3} {cs bufs : List (String × Nat)} {scope : List String} {x : String} {op : Op}
    {e : Expr} (h : body3 c cs bufs scope (.let_ x op e) = true) :
    ∃ cs' bufs' scope', body3 c cs' bufs' scope' e = true := by
  cases op
  all_goals first
    | (simp [body3] at h; done)
    | skip
  all_goals first
    | (simp only [body3, Bool.and_eq_true] at h; exact ⟨_, _, _, h.2⟩)
    | skip
  · rename_i n τ
    simp only [body3, Bool.and_eq_true] at h
    revert h; split
    · intro h; simp only [Bool.and_eq_true] at h; exact ⟨_, _, _, h.2.2⟩
    · simp
  · rename_i b i v
    revert h
    cases b <;> cases i <;> simp only [body3, Bool.and_eq_true, Bool.false_eq_true, false_implies]
    all_goals (intro h; exact ⟨_, _, _, h.2⟩)

/-- **A point of a `body3` body is a `body3` term.** -/
theorem body3_tail {c : Cx3} {t e : Expr} (ht : TailOf t e) :
    ∀ {cs bufs : List (String × Nat)} {scope : List String}, body3 c cs bufs scope e = true →
      ∃ cs' bufs' scope', body3 c cs' bufs' scope' t = true := by
  induction ht with
  | refl => intro cs bufs scope h; exact ⟨_, _, _, h⟩
  | let_ x op _ ih =>
    intro cs bufs scope h
    obtain ⟨_, _, _, h'⟩ := body3_let_tail h
    exact ih h'
  | split a x y _ ih =>
    intro cs bufs scope h; simp only [body3, Bool.and_eq_true] at h; exact ih h.2
  | unpack a i x _ ih =>
    intro cs bufs scope h; simp only [body3, Bool.and_eq_true] at h; exact ih h.2
  | yes a b no _ ih =>
    intro cs bufs scope h; simp only [body3, Bool.and_eq_true] at h; exact ih h.1.2
  | no a b yes _ ih =>
    intro cs bufs scope h; simp only [body3, Bool.and_eq_true] at h; exact ih h.2
  | _ => intro cs bufs scope h; simp [body3] at h

/-- `main` is not an ordinary block. -/
theorem main_not_plain {p : Prog} : "main" ∉ plainNames p := by
  intro h
  simp only [plainNames, List.mem_map, List.mem_filter] at h
  obtain ⟨x, ⟨-, hx⟩, hn⟩ := h
  simp [hn] at hx

/-- **No point of a compiled block of an `Accepted3a` program is a setup
key.** -/
theorem tailAt2_ne_setup3 {p : Prog} (hacc : Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {t : Expr} (ht : TailAt2 p j t) :
    t ≠ Scc.Sem.SrcSem.setupTerm ∧ t ≠ setupK := by
  obtain ⟨hdp, hdc⟩ := List.mem_filter.1 (List.mem_of_getElem? hd)
  have hdc' : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false := by simpa using hdc
  obtain ⟨-, hn, hds, hsp, -⟩ := Spike.Lib.LowerShape.acc3_parts hacc
  obtain ⟨hne, hnl⟩ := Spike.Lib.LowerShape.ne_nl3 hacc hdp hdc'
  obtain ⟨E, hE, hEn, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hn List.nodup_nil (by simp) d hdp
  obtain ⟨c, hb, -, -, -, -, -, htl⟩ :=
    Spike.Lib.LowerShape.body_cx3 hE hEn hne hnl (Spike.Lib.LowerShape.setup_simple3 hds hsp)
  obtain ⟨_, _, _, hb'⟩ := body3_tail (ht d hd) hb
  have hk : ∀ {cs bufs : List (String × Nat)} {scope : List String}, body3 c cs bufs scope setupK = true → False := by
    intro cs bufs scope h
    simp only [setupK, body3, Bool.and_eq_true, htl, List.contains_iff_mem] at h
    exact main_not_plain h.2.1.1.1
  refine ⟨fun h => ?_, fun h => hk (h ▸ hb')⟩
  subst h
  obtain ⟨_, _, _, h2⟩ := body3_let_tail hb'
  exact hk h2

/-- **At a point of a compiled block of an `Accepted3a` program the
theorem's table is `imms2Of p`.** -/
theorem imms2Me_tailAt3 {Λ : Scc.Sem.Layout} {p : Prog} (hacc : Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {t : Expr} (ht : TailAt2 p j t) (x : String) (k : Nat) :
    imms2Me Λ p t x k = Scc.Lower.imms2Of p t x k :=
  imms2Me_of_ne fun _ h _ _ => h.elim (tailAt2_ne_setup3 hacc hd ht).1 (tailAt2_ne_setup3 hacc hd ht).2

/-- **A `body3` body at a context without allocations allocates no buffer**
at any of its points. -/
theorem body3_noNewBuf {c : Cx3} (hc : c.alloc = false) {x : String} {n : At} {τ : Ty} {e' e : Expr}
    (ht : TailOf (.let_ x (.newBuf n τ) e') e) {cs bufs : List (String × Nat)} {scope : List String}
    (hb : body3 c cs bufs scope e = true) : False := by
  obtain ⟨_, _, _, hb'⟩ := body3_tail ht hb
  simp [body3, hc] at hb'

end Spike.Lib.LowerNode
