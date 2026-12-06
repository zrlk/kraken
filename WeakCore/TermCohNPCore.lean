import WeakCore.TermPoolStaging
import WeakCore.TermGuardADefs
/-! side condition: `OwnCohNoPromAny` — at an affine
non-word unit of an own frontier cell, the owner's coherence message is no outstanding promise of any
thread. Address-level step cores (init, promise step, stepper, idle threads) and the read contradiction. -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermPool
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

def OwnCohNoPromAny (Eg : GEnv) (c : Cfg) : Prop :=
  ∀ j thj (S : AllocLabel → Prop) l cl o m, c.ths[j]? = some thj → (Cut Eg j S).sto l = some cl →
    cl.owner = some j → Eg.pfr l ≠ none → ¬ WordUnit (Cut Eg j S) ⟨l, o⟩ → AffAt cl.ty o →
    c.mem[thj.vs.coh ⟨l, o⟩]? = some m → m.loc = ⟨l, o⟩ → thj.vs.coh ⟨l, o⟩ ∉ allProms c

/-- Init: no promises. -/
theorem cohNP_init {Eg : GEnv} {c : Cfg} (h : TermMain.AllNoProm c) : OwnCohNoPromAny Eg c := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht
  obtain ⟨k, thk, hk, ht⟩ := TermStepper.mem_allProms.1 ht
  rw [h k thk hk] at ht; cases ht

/-- **The read contradiction**: a non-affine piece covering an `AffAt` unit (ReadClsFE's conclusion)
is impossible (pieces are disjoint, `Piece_disj`). -/
theorem affAt_read {T : Ty} {o : Nat} (hA : AffAt T o)
    (hR : ∃ q U us, TermPiece.Piece T q U ∧ accs U = some us ∧ q ≤ o ∧ o < q + nWords us ∧
      Ty.affine U = false) : False := by
  obtain ⟨q, U, us, hP, hu, h1, h2, ha⟩ := hA
  obtain ⟨q', U', us', hP', hu', h1', h2', ha'⟩ := hR
  rcases TermPiece.Piece_disj hP hP' hu hu' with ⟨rfl, rfl⟩ | h | h
  · rw [ha] at ha'; cases ha'
  · omega
  · omega

/-- Promise step: the new promise is the old memory size, above every coherence message. -/
theorem cohNP_promise_core {c : Cfg} {j : Nat} {th : TTh} {a : Address} {v : WeakMem.Val} {w : Ts}
    (hj : c.ths[j]? = some th) {t : Ts} {m : Msg} (hm : c.mem[t]? = some m) (hpre : t ∉ allProms c) :
    t ∉ allProms (promise c j a v w) := by
  intro h
  rcases (TermStepper.allProms_promise hj).1 h with h | h
  · exact hpre h
  · subst h; exact absurd (TermLiveProps.lt_of_get hm) (Nat.lt_irrefl _)

/-- Idle thread `k ≠ i` across a step of `i` whose promises only shrink: its coherence is unchanged and
the promise set only shrinks. -/
theorem cohNP_idle_core {c c' : Cfg} {i : Nat} {th' : TTh} {th : TTh} (hth : c.ths[i]? = some th)
    (hth' : c'.ths[i]? = some th') (ho : ∀ j, j ≠ i → c'.ths[j]? = c.ths[j]?)
    (hsub : ∀ t, t ∈ th'.promises → t ∈ th.promises) {t : Ts} (hpre : t ∉ allProms c) : t ∉ allProms c' := by
  intro h
  rcases (TermStepper.mem_allProms_upd hth' ho).1 h with h | ⟨k, thk, -, hk, ht⟩
  · exact hpre (TermStepper.mem_allProms.2 ⟨i, th, hth, hsub t h⟩)
  · exact hpre (TermStepper.mem_allProms.2 ⟨k, thk, hk, ht⟩)

/-- **The stepper**: its post coherence message at `b` is no promise after the step. Cases: unchanged
(pre `OwnCohNoPromAny`); a new message (above every promise); an old own promise (not own after, `PromAbove`;
not foreign, `PromsDisj`); an old non-own message (a read, excluded by `hread`, i.e. ReadClsFE +
`affAt_read`). -/
theorem cohNP_stepper_core {c c' : Cfg} {i : Nat} {th th' : TTh} (hth : c.ths[i]? = some th)
    (hth' : c'.ths[i]? = some th') (ho : ∀ j, j ≠ i → c'.ths[j]? = c.ths[j]?)
    (hlt : AllPromLt c) (hdisj : PromsDisj c)
    (hPA : ∀ t, t ∈ th'.promises → ∀ m, c'.mem[t]? = some m → th'.vs.coh m.loc < t)
    {b : Address} {m' : Msg} (hm' : c'.mem[th'.vs.coh b]? = some m') (hl' : m'.loc = b)
    (hmono : th.vs.coh b ≤ th'.vs.coh b)
    (hpre : th.vs.coh b = th'.vs.coh b → th.vs.coh b ∉ allProms c)
    (hread : th.vs.coh b < th'.vs.coh b → th'.vs.coh b < c.mem.size → th'.vs.coh b ∉ th.promises → False) :
    th'.vs.coh b ∉ allProms c' := by
  intro h
  rcases (TermStepper.mem_allProms_upd hth' ho).1 h with h | ⟨k, thk, hki, hk, ht⟩
  · have := hPA _ h m' hm'
    rw [hl'] at this
    exact Nat.lt_irrefl _ this
  · have hin : th'.vs.coh b ∈ allProms c := TermStepper.mem_allProms.2 ⟨k, thk, hk, ht⟩
    rcases Nat.lt_or_eq_of_le hmono with hlt2 | heq
    · have hsz := hlt k thk _ hk ht
      cases hd : decide (th'.vs.coh b ∈ th.promises) with
      | true => exact hdisj i k th thk _ (Ne.symm hki) hth hk (of_decide_eq_true hd) ht
      | false => exact hread hlt2 hsz (of_decide_eq_false hd)
    · exact hpre heq (by rw [heq]; exact hin)

end TermGuardA

#print axioms TermGuardA.cohNP_init
#print axioms TermGuardA.affAt_read
#print axioms TermGuardA.cohNP_promise_core
#print axioms TermGuardA.cohNP_idle_core
#print axioms TermGuardA.cohNP_stepper_core
