import WeakCore.TermKPinA
import WeakCore.TermCohNPCore
/-! the `gd_itemA` K-pin side conditions at the overtake site
(namespace TermGuardA).  Own promises are skipped off visible word units and predicted units; the
owner's coherence message is no outstanding promise by `OwnCohNoPromAny`; every message above `tw'` is
skipped when the unit is not yet overtaken (`¬ OverT`, the pre-store state). -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermPool
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- Own promises are skipped at a unit that is neither a visible word unit nor predicted. -/
theorem own_promAt {E : TEnv} {s : St} {a : Address} (hv : ¬ VisU E a) (hq : ¬ PredU E a)
    {t : Ts} (ht : t ∈ s.promises) : t ∈ PromAt E s a := by
  rw [PromAt_nword hv hq]; exact List.mem_append_left _ ht

/-- Not overtaken above `tw`: every message above `tw` at `a` is skipped. -/
theorem above_of_notOverT {E : TEnv} {s : St} {a : Address} {tw : Ts}
    (h : ¬ TermPlant.OverT E s a tw) {t : Ts} {m : Msg} (ht : tw < t) (hm : s.mem[t]? = some m)
    (hl : m.loc = a) : t ∈ PromAt E s a := by
  cases hd : decide (t ∈ PromAt E s a)
  · exact absurd ⟨t, m, ht, hm, hl, of_decide_eq_false hd⟩ h
  · exact of_decide_eq_true hd

/-- **The `gd_itemA` K-unit bundle** at an own frontier non-word, non-predicted affine unit of
thread `j`, from `OwnCohNoPromAny`, (A) and the unit not yet being overtaken above `tw'`. -/
theorem hK_bundle {Eg : GEnv} {c : Cfg} {j : Nat} {thj : TTh} {Sj : AllocLabel → Prop}
    {l : AllocLabel} {cl : Cell} {a : Nat} {tw' : Ts} {L : Bool}
    (hco : OwnCohNoPromAny Eg c) (hj : c.ths[j]? = some thj) (hc : (Cut Eg j Sj).sto l = some cl)
    (ho : cl.owner = some j) (hpf : Eg.pfr l ≠ none) (hnw : ¬ WordUnit (Cut Eg j Sj) ⟨l, a⟩)
    (haf : AffAt cl.ty a) (hv : ¬ VisU (Cut Eg j Sj) ⟨l, a⟩) (hq : ¬ PredU (Cut Eg j Sj) ⟨l, a⟩)
    (hL : L = true) (hA : WinA (stOf c.mem c.pairs thj) ⟨l, a⟩ tw')
    (hov : ¬ TermPlant.OverT (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, a⟩ tw') :
    L = true ∧ WinA (stOf c.mem c.pairs thj) ⟨l, a⟩ tw' ∧
      (∀ m0, c.mem[thj.vs.coh ⟨l, a⟩]? = some m0 → m0.loc = ⟨l, a⟩ →
        thj.vs.coh ⟨l, a⟩ ∉ allProms c) ∧
      (∀ t m, t ∈ thj.promises → c.mem[t]? = some m → m.loc = ⟨l, a⟩ →
        t ∈ PromAt (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, a⟩) ∧
      (∀ t m, tw' < t → c.mem[t]? = some m → m.loc = ⟨l, a⟩ →
        t ∈ PromAt (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, a⟩) :=
  ⟨hL, hA, fun m0 h0 hl0 => hco j thj Sj l cl a m0 hj hc ho hpf hnw haf h0 hl0,
    fun _ _ ht _ _ => own_promAt (s := stOf c.mem c.pairs thj) hv hq ht,
    fun t m ht hm hl => above_of_notOverT (s := stOf c.mem c.pairs thj) hov ht hm hl⟩

end TermGuardA
#print axioms TermGuardA.own_promAt
#print axioms TermGuardA.above_of_notOverT
#print axioms TermGuardA.hK_bundle
