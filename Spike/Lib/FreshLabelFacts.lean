import WeakCore.TermRun

/-!
**Facts about WeakCore's allocation labels**

`TermRun.freshLabel base n i k` is thread `i`'s `k`-th allocation label
above `base`: `base + (2 ^ i * (2 * k + 1) - 1)`, whatever `n` (WeakCore's
retired stripe width) is. Spike's proofs go through the lemmas here, which
delegate to WeakCore's own label lemmas (`TermRun.freshLabel_zero_next`,
`TermRun.le_freshLabel`, `TermRun.freshLabel_lt`, `TermRun.freshLabel_inj2`),
so that no proof in Spike unfolds the formula.

The statements are those of the earlier formula (`base + i + n * k`), which
needed a nonzero stripe for some of them: that side condition is still an
explicit hypothesis (`_hn`), unused.

- `freshLabel_zero_zero`: thread 0's first label is the base;
- `freshLabel_ge`: thread `i`'s `k`-th label is at least `base + k`;
- `freshLabel_mono_k`, `freshLabel_lt_succ`, `freshLabel_strictMono_k`:
  one thread's labels increase with its count;
- `freshLabel_inj_k`, `freshLabel_eq_iff_k`: one thread's labels are
  pairwise distinct.
-/

namespace Spike.Lib.FreshLabelFacts

open TermRun (freshLabel)

/-- **Thread 0's first label is the base** (`TermRun.freshLabel_zero_next` at count 0). -/
theorem freshLabel_zero_zero (b n : Nat) : freshLabel b n 0 0 = b :=
  (TermRun.freshLabel_zero_next b n 0).trans (Nat.add_zero b)

/-- **Thread `i`'s `k`-th label is at least `b + k`** (`TermRun.le_freshLabel`). -/
theorem freshLabel_ge {b n : Nat} (_hn : 1 ≤ n) (i k : Nat) : b + k ≤ freshLabel b n i k :=
  TermRun.le_freshLabel b n i k

/-- **One thread's labels are monotone in its count** (`TermRun.freshLabel_lt`). -/
theorem freshLabel_mono_k (b n i : Nat) {k k' : Nat} (hk : k ≤ k') :
    freshLabel b n i k ≤ freshLabel b n i k' := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (TermRun.freshLabel_lt hk)

/-- **One thread's labels strictly increase with its count** (`TermRun.freshLabel_lt`). -/
theorem freshLabel_strictMono_k {b n : Nat} (_hn : 0 < n) (i : Nat) {k k' : Nat} (hk : k < k') :
    freshLabel b n i k < freshLabel b n i k' :=
  TermRun.freshLabel_lt hk

/-- **A thread's next label is above its current one.** -/
theorem freshLabel_lt_succ {b n : Nat} (hn : 0 < n) (i k : Nat) :
    freshLabel b n i k < freshLabel b n i (k + 1) :=
  freshLabel_strictMono_k hn i (Nat.lt_succ_self k)

/-- **One thread's labels are pairwise distinct** (`TermRun.freshLabel_inj2` at `i = i'`). -/
theorem freshLabel_inj_k {b n i k k' : Nat} (_hn : 0 < n) (h : freshLabel b n i k = freshLabel b n i k') :
    k = k' :=
  (TermRun.freshLabel_inj2 h).2

/-- `freshLabel_inj_k` as an equivalence (for `simp` on concrete counts). -/
theorem freshLabel_eq_iff_k {b n i k k' : Nat} (hn : 0 < n) :
    freshLabel b n i k = freshLabel b n i k' ↔ k = k' :=
  ⟨freshLabel_inj_k hn, fun h => h ▸ rfl⟩

/-! ## Tests -/

/-- info: 'Spike.Lib.FreshLabelFacts.freshLabel_inj_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms freshLabel_inj_k

example : freshLabel 0 1 0 2 = freshLabel 0 1 0 1 ↔ 2 = 1 := freshLabel_eq_iff_k (by decide)

end Spike.Lib.FreshLabelFacts
