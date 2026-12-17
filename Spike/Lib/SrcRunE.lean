import Spike.Lib.SegS
import Spike.Lib.Consumer1

/-!
**Source runs that may reach `main`'s exit** (ISA-free): `ERun P p s s'`, a run of `source P p` from
`s` to `s'` whose events, after `main`'s exit at `s` (`mainExit s`, empty unless `main` has returned),
are `main`'s exit at `s'`. A run that neither starts nor ends at `main`'s return has no event; one that
ends there has `main`'s exit; one from there is empty (no thread steps once `main` has returned). The
consumers that let the source run ahead of the target by `main`'s exit (`Spike/Lib/StepSimP.lean`)
take a row's source side as an `ERun` instead of a run with no event.

- `ERun`, `ERun.refl`, `ERun.trans`, `ERun.of_nil`;
- `FrameRun.erun`: a frame run of thread 0 (no type variables, no promises) from a reachable
  configuration, from any pair (`main`'s return included);
- `ERun.nil_of`: an `ERun` landing off `main`'s return from a configuration off it has no event;
- `frun_oneE`: `FrameRun.erun` for the one source thread (`s.ths = #[th0]`);
- `ERun.step`: one step of thread 0 with no event before `main` returns, landing anywhere.
-/

namespace Spike.Lib

open CoreLang CoreTerm
open Scc.Sem (SrcSem)
open Scc.Sem.SrcSem (mainExit)
open Spike.Lib.Consumer1 (set_one)

variable {P : SrcSem.SrcParams} {p : Prog}

/-- **A source run reaching at most `main`'s exit**: its events after `main`'s exit at `s` are `main`'s
exit at `s'`. -/
def ERun (P : SrcSem.SrcParams) (p : Prog) (s s' : TermRun.Cfg) : Prop :=
  ∃ tr, (SrcSem.source P p).Run s tr s' ∧ mainExit s ++ tr = mainExit s'

theorem ERun.refl (s : TermRun.Cfg) : ERun P p s s := ⟨[], .refl _, by simp⟩

theorem ERun.trans {s s₁ s₂ : TermRun.Cfg} (h₁ : ERun P p s s₁) (h₂ : ERun P p s₁ s₂) : ERun P p s s₂ := by
  obtain ⟨tr₁, hr₁, he₁⟩ := h₁
  obtain ⟨tr₂, hr₂, he₂⟩ := h₂
  exact ⟨tr₁ ++ tr₂, Scc.Sem.LRun.trans hr₁ hr₂, by rw [← List.append_assoc, he₁, he₂]⟩

/-- A run with no event keeping `main`'s exit is an `ERun`. -/
theorem ERun.of_nil {s s' : TermRun.Cfg} (h : (SrcSem.source P p).Run s [] s') (he : mainExit s = mainExit s') :
    ERun P p s s' :=
  ⟨[], h, by rw [List.append_nil, he]⟩

/-- **An `ERun` between configurations off `main`'s return has no event.** -/
theorem ERun.nil_of {s s' : TermRun.Cfg} (h : ERun P p s s') (he : mainExit s = []) (he' : mainExit s' = []) :
    (SrcSem.source P p).Run s [] s' := by
  obtain ⟨tr, hr, hx⟩ := h
  rw [he, he', List.nil_append] at hx
  exact hx ▸ hr

theorem set_self {s : TermRun.Cfg} {th : TermRun.TTh} (hi : s.ths[0]? = some th) : s.ths.set! 0 th = s.ths := by
  obtain ⟨hlt, hx⟩ := Array.getElem?_eq_some_iff.mp hi
  subst hx
  simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hlt]

/-- **A frame run of thread 0 from a reachable configuration is an `ERun`**, from any pair: from
`main`'s return it is empty, from elsewhere `FrameRun.run_source`. -/
theorem FrameRun.erun (hP : HookOK P p) {q q' : Ctl × List TermRun.Frame} (h : FrameRun p q q')
    {s : TermRun.Cfg} {th : TermRun.TTh} (hi : s.ths[0]? = some th) (ht : th.term = q.1.term)
    (he : th.env = q.1.env) (hσ : th.σs = []) (hst : th.stack = q.2) (hp : th.promises = [])
    (hre : ∃ tr, (SrcSem.source P p).Reach tr s) :
    ERun P p s { s with ths := s.ths.set! 0 { th with term := q'.1.term, env := q'.1.env, stack := q'.2 } } := by
  by_cases hr : q.2 = [] → ∀ a, q.1.term ≠ .ret a
  · obtain ⟨tr, hre⟩ := hre
    refine ⟨_, h.run_source hP hi ht he hσ hst hp hr (hP.noExit hre), ?_⟩
    rw [mainExit_of_pair hi (fun h a e => hr (hst ▸ h) a (ht ▸ e)), List.nil_append]
  · have h0 : q.2 = [] ∧ ∃ a, q.1.term = .ret a := by
      refine ⟨Classical.byContradiction fun hn => hr fun h => absurd h hn, ?_⟩
      refine Classical.byContradiction fun hn => hr fun _ a ha => hn ⟨a, ha⟩
    rw [h.eq_of_stuck (.inr h0)]
    have : { th with term := q.1.term, env := q.1.env, stack := q.2 } = th := by rw [← ht, ← he, ← hst]
    rw [this, set_self hi]
    exact ERun.refl _

/-- **A frame run of the one source thread is an `ERun`** (`FrameRun.erun` at `s.ths = #[th0]`). -/
theorem frun_oneE (hP : HookOK P p) {q q' : Ctl × List TermRun.Frame} (h : FrameRun p q q')
    {s : TermRun.Cfg} {th0 : TermRun.TTh} (hs0 : s.ths = #[th0]) (ht : th0.term = q.1.term) (he : th0.env = q.1.env)
    (hσ : th0.σs = []) (hst : th0.stack = q.2) (hp : th0.promises = [])
    (hre : ∃ tr, (SrcSem.source P p).Reach tr s) :
    ERun P p s { s with ths := #[{ th0 with term := q'.1.term, env := q'.1.env, stack := q'.2 }] } := by
  have h0 : s.ths[0]? = some th0 := by rw [hs0]; rfl
  have := h.erun hP h0 ht he hσ hst hp hre
  rwa [set_one hs0] at this

/-- **One step of thread 0 with no event, before `main` returns**, is an `ERun` to wherever it lands
when `main`'s exit there is the step's trace correction: the source instance's step from `s` (where
`main` has not returned) to `s'` with the events `mainExit s'`. -/
theorem ERun.step {s s' : TermRun.Cfg} (h : (SrcSem.source P p).step 0 s (mainExit s') s')
    (he : mainExit s = []) : ERun P p s s' :=
  ⟨_, Scc.Sem.LRun.step (step := fun c es c' => ∃ i, (SrcSem.source P p).step i c es c') ⟨0, h⟩ (.refl s'),
    by rw [he, List.nil_append, List.append_nil]⟩

end Spike.Lib

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.FrameRun.erun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.FrameRun.erun

/-- info: 'Spike.Lib.ERun.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.ERun.trans

namespace Spike.Lib

open CoreLang CoreTerm
open Scc.Sem (SrcSem)
open Scc.Sem.SrcSem (mainExit)

variable {P : SrcSem.SrcParams} {p : Prog}

/-- **A reachable configuration's `ERun` lands in a reachable configuration.** -/
theorem ERun.reach {tr : List Scc.Sem.Ev} {s s' : TermRun.Cfg} (h : (SrcSem.source P p).Reach tr s)
    (hr : ERun P p s s') : (SrcSem.source P p).Reach (tr ++ Classical.choose hr) s' :=
  Spike.Lib.Consumer1.reach_run h (Classical.choose_spec hr).1

/-- `ERun.reach` with the trace forgotten. -/
theorem ERun.reach' {s s' : TermRun.Cfg} (h : ∃ tr, (SrcSem.source P p).Reach tr s) (hr : ERun P p s s') :
    ∃ tr, (SrcSem.source P p).Reach tr s' :=
  let ⟨_, h⟩ := h; ⟨_, ERun.reach h hr⟩

/-- **A thread step of thread 0 with no promise after it, before `main` returns**, is an `ERun` (its
event `main`'s exit after it, when the hook's event list has none). -/
theorem src_stepE_of_threadSteps (hP : HookOK P p) {c c' : TermRun.Cfg} {th' : TermRun.TTh}
    (hm : c' ∈ TermRun.threadSteps p P.k P.arch c 0) (h0 : c'.ths[0]? = some th') (hp : th'.promises = [])
    (hx : mainExit c = []) (hre : ∃ tr, (SrcSem.source P p).Reach tr c) : ERun P p c c' := by
  have hs : SrcSem.StepBy p P.k P.arch 0 c c' := .inl ⟨hm, ⟨_, .refl _, by simp [TermRun.noPromises, h0, hp]⟩⟩
  obtain ⟨tr, hre⟩ := hre
  exact ERun.step ⟨hx, .inl hs, (obs_exit (hP.noExit hre) (hP.trace_stepBy hs) hx).symm⟩ hx

end Spike.Lib
