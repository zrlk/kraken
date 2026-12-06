import WeakCore.TermPoolStaging
/-! the pin conjunct, list form, as a NEW c1 conjunct
(PoolTag / OverCrL / PoolCovUL bodies untouched). -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermPool
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- (β) At an own frontier cell of `j` (published or not), at a non-word unit `o` of an affine piece,
whose lowest own promise `tw` is overtaken with window (A) but not (B): one pool list `Gs` at `pl j`
(per-holder sums ≤ pl) has an item covering `o` with its K bit (so its word at `o` is pinned at
`PredAt tw`). -/
def PinPool (Eg : GEnv) (c : Cfg) (pl : Nat → Ts → Res) : Prop :=
  ∀ j thj (S : AllocLabel → Prop), c.ths[j]? = some thj → ∀ l cl, (Cut Eg j S).sto l = some cl →
    cl.owner = some j → Eg.pfr l ≠ none →
    ∃ Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
      (∀ t, Res.sum ((Gs.filter fun x => decide (x.1 = t)).map (·.2.2.2.2.1)) ≤ pl j t) ∧
      (∀ x ∈ Gs, TermOverCr.CrItemQ (Cut Eg j S) (stOf c.mem c.pairs thj) (pl j) l cl x) ∧
      ∀ o tw q U, TermPiece.Piece cl.ty q U → Ty.affine U = true → q ≤ o →
        ¬ WordUnit (Cut Eg j S) ⟨l, o⟩ →
        TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
        (∀ t m, c.mem[t]? = some m → m.loc = ⟨l, o⟩ → t ≤ tw → t ∈ thj.promises ∨
            t ≤ (stOf c.mem c.pairs thj).vs.coh m.loc) →
        ¬ (∀ t m, t ∈ FpAt (Cut Eg j S) ⟨l, 0⟩ → c.mem[t]? = some m → m.loc = ⟨l, o⟩ → tw < t) →
        TermPlant.OverT (Cut Eg j S) (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
        ∃ x ∈ Gs, ∃ usS ii, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS ii (o - x.2.1) ∧
          x.2.2.2.2.2 ii = true

/-- Initially (no promises) it holds with empty lists. -/
theorem pinPool_noProm {Eg : GEnv} {c : Cfg} {pl : Nat → Ts → Res}
    (h : ∀ (j : Nat) (thj : TTh), c.ths[j]? = some thj → thj.promises = []) : PinPool Eg c pl := by
  intro j thj S hj l cl _ _ _
  refine ⟨[], fun t => ?_, fun x hx => absurd hx List.not_mem_nil, ?_⟩
  · simp only [List.filter_nil, List.map_nil, Res.sum]; exact Res.zero_le _
  · intro o tw q U _ _ _ _ hlo
    have := hlo.1
    simp only [stOf, h j thj hj] at this
    exact absurd this List.not_mem_nil

end TermGuardA
