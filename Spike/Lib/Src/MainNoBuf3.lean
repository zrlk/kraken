/-
**`main` of an `Accepted3a` program** (ISA-neutral): `decl3` checks `main`
by `main2`, as `decl2` does, so its body passes `body2` at a context without
allocations. No tail of its walk allocates a buffer or is a tail call.

- `main_body2N3`: `main`'s body passes `body2` at a context without
  allocations (the twin of `main_body2N`);
- `main_noNewBufT3`: no tail of `main`'s walk is a buffer allocation;
- `main_noTail3`: no tail of `main`'s walk is a tail call.
-/
import Spike.Lib.Src.Tail3Caller
import Spike.Lib.Src.MainNoBuf2

namespace Spike.Lib.LowerNode

set_option autoImplicit false

open CoreLang CoreTerm

/-- **`main`'s body passes `body2` without allocations** (`decl3`'s
`main2`): the `j`th compiled block named `main` of an `Accepted3a`
program. -/
theorem main_body2N3 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) (hn : d.name = "main") :
    ∃ (E excl : List String) (ext : Bool) (cs bufs : List (String × Nat)) (scope : List String),
      Scc.Lower.body2 ⟨false, E, excl, ext⟩ cs bufs scope d.body = true := by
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
  exact ⟨_, _, _, _, _, _, hE.2⟩

/-- **No tail of `main`'s walk allocates a buffer** (`main_body2N3`, the
tail's check by `body2_tail`). -/
theorem main_noNewBufT3 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) (hn : d.name = "main") :
    ∀ x cn τ e, ¬ TailAt2 p j (.let_ x (.newBuf cn τ) e) := by
  intro y cn τ e ht
  obtain ⟨_, _, _, _, _, _, hb⟩ := main_body2N3 hp hd hn
  obtain ⟨_, _, _, hb'⟩ := body2_tail (ht d hd) hb
  simp [Scc.Lower.body2] at hb'

/-- **No tail of `main`'s walk is a tail call** (`main_body2N3`, the
tail's check by `body2_tail`). -/
theorem main_noTail3 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) (hn : d.name = "main") :
    ∀ f is a ts, ¬ TailAt2 p j (.tail f is a ts) := by
  intro f is a ts ht
  obtain ⟨_, _, _, _, _, _, hb⟩ := main_body2N3 hp hd hn
  obtain ⟨_, _, _, hb'⟩ := body2_tail (ht d hd) hb
  simp [Scc.Lower.body2] at hb'

end Spike.Lib.LowerNode

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerNode.main_body2N3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.main_body2N3

/-- info: 'Spike.Lib.LowerNode.main_noNewBufT3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.main_noNewBufT3

/-- info: 'Spike.Lib.LowerNode.main_noTail3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.main_noTail3
