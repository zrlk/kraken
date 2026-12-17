/-
**`main`'s output calls of an `Accepted3a` program** (ISA-neutral): `decl3`
checks `main` by `main2` at the extern flag `hasPrint p`, so without the
extern every call of `print` on `main`'s walk has no indices.

- `main_body2E3`: `main`'s body passes `body2` at the extern flag
  `hasPrint p` (`main_body2N3` with the flag kept);
- `heldLit_print3`: no output call with indices on `main`'s walk without the
  extern (the twin of `heldLit_print` at `main`);
- `rodata_noTail3`: no tail of the setup block's walk is a tail call.
-/
import Spike.Lib.Src.MainNoBuf3
import Spike.Lib.Src.CallOrder2

namespace Spike.Lib.LowerNode

set_option autoImplicit false

open CoreLang CoreTerm

/-- **`main`'s body passes `body2` at the extern flag `hasPrint p`**
(`decl3`'s `main2`, as in `main_body2N3`). -/
theorem main_body2E3 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) (hn : d.name = "main") :
    ∃ (E excl : List String) (cs bufs : List (String × Nat)) (scope : List String),
      Scc.Lower.body2 ⟨false, E, excl, Scc.Lower.hasPrint p⟩ cs bufs scope d.body = true := by
  have hdp := (List.mem_filter.1 (List.mem_of_getElem? hd)).1
  obtain ⟨-, hnd, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨E, hE, -, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hnd List.nodup_nil (by simp) d hdp
  have hpe : Scc.Lower.isPrintExt d = false := by simp [Scc.Lower.isPrintExt, hn]
  unfold Scc.Lower.decl3 at hE
  simp only [hpe, Bool.false_eq_true, ↓reduceIte, hn, beq_self_eq_true] at hE
  have hmp : ("main" == "printL") = false := by decide
  rw [hmp, if_neg (by simp)] at hE
  unfold Scc.Lower.main2 at hE
  simp only [Bool.and_eq_true] at hE
  exact ⟨_, _, _, _, _, hE.2⟩

/-- **No output call with indices on `main`'s walk without the extern**: at
a call of `print` at a `TailOf` the body of the compiled block `main` of an
`Accepted3a` program, `print` not among the frontend's externs, the call has
no indices (`main_body2E3`, the call's check by `body2_tail`). -/
theorem heldLit_print3 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) (hdn : d.name = "main") {x : String} {is : List String} {a : At}
    {ts : List Ty} {e' : Expr} (ht : TailOf (.let_ x (.call "print" is a ts) e') d.body)
    (hn : (Scc.Frontend.externs p).find? (·.1 == "print") = none) : is = [] := by
  obtain ⟨E, excl, cs, bufs, scope, hb⟩ := main_body2E3 hp hd hdn
  have hpr : Scc.Lower.hasPrint p = false := by
    cases hh : Scc.Lower.hasPrint p
    · rfl
    · have := externs_print hh
      rw [hn] at this; cases this
  rw [hpr] at hb
  obtain ⟨_, _, _, hb'⟩ := body2_tail ht hb
  simp only [Scc.Lower.body2, Bool.and_eq_true] at hb'
  have hc := hb'.1.1
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, Bool.and_eq_true] at hc
  simpa using hc.1.2


/-- **No tail of the setup block's walk is a tail call**: `decl3` checks
`rodata` by `setup2` when the program has a setup block, so its body passes
`body2` (`body2_tail`). -/
theorem rodata_noTail3 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) (hn : d.name = "rodata") {ty : Ty}
    (hty : Scc.Lower.setupOf p = some ty) :
    ∀ f is a ts, ¬ TailAt2 p j (.tail f is a ts) := by
  intro f is a ts ht
  have hdp := (List.mem_filter.1 (List.mem_of_getElem? hd)).1
  obtain ⟨-, hnd, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨E, hE, -, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hnd List.nodup_nil (by simp) d hdp
  have hpe : Scc.Lower.isPrintExt d = false := by simp [Scc.Lower.isPrintExt, hn]
  unfold Scc.Lower.decl3 at hE
  simp only [hpe, Bool.false_eq_true, ↓reduceIte, hn, hty] at hE
  have hmp : ("rodata" == "printL") = false := by decide
  have hmm : ("rodata" == "main") = false := by decide
  rw [hmp, hmm] at hE
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hE
  unfold Scc.Lower.setup2 at hE
  simp only [Bool.and_eq_true] at hE
  obtain ⟨_, _, _, hb'⟩ := body2_tail (ht d hd) hE.2
  simp [Scc.Lower.body2] at hb'

end Spike.Lib.LowerNode

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerNode.main_body2E3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.main_body2E3

/-- info: 'Spike.Lib.LowerNode.heldLit_print3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.heldLit_print3

/-- info: 'Spike.Lib.LowerNode.rodata_noTail3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.rodata_noTail3
