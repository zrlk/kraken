import Binman.SimDP

/-!
# Evacuation assists as workers of (d+)

An evacuation assist is kernel code run by a thread at a safe point (at an allocation, on
behalf of the allocating thread) that copies objects of the evacuation set. In (d+) it is a
worker (`Cid.inr w`): workers are numbered by any `w : Nat` and carry no CPU, so any number of
assists is covered, and an assist that stops at a step boundary and resumes on another CPU is
the same worker (the thread's migration `mg` is a base step that keeps every copy in flight,
`StepP.mg`).

`StepAs` is (d+) with two more steps for assists:

* `wdrop w`: an assist abandons its copy in flight (a RESTART that discards the copy without
  running the install). The buffer stays free and the header is not touched.
* `wmv w w'`: an assist's copy in flight is handed to an idle worker identity (the assist
  resumes under another identity, for example in another thread's assist after a RESTART).

**Theorem (`ReachAs.sim`).** Every reachable state of `StepAs`, with its copies in flight dropped,
is a reachable state of the base model, and the copies in flight satisfy `JP`. So T1 to T6 hold.

What the runtime must keep (GUARDS PD3'): a copy in flight held by a stopped assist is still a
worker copy in flight for PD3. The copy phase ends (`rd`, guard of `StepP.base`) only when no
worker, assists included, holds a copy in flight; a RESTART either resolves the install (`ins`),
drops the copy (`wdrop`), or keeps it counted. Dropping PD3 for an assist is the run
`CexPD.pd3_needed` (an ABA on the header across cycles).
-/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-- The steps of (d+) with assists that stop, drop their copy, or hand it over. -/
inductive StepAs (C : Cfg) (D : Design) : SP → Lbl → SP → Prop
  | p {S S' : SP} {l : Lbl} : StepP C D S l S' → StepAs C D S l S'
  /-- an assist abandons its copy in flight -/
  | wdrop (S : SP) (w : Nat) : StepAs C D S {} ⟨S.s, upd S.pd (.inr w) none⟩
  /-- an assist's copy in flight moves to an idle worker identity -/
  | wmv (S : SP) (w w' : Nat) : w ≠ w' → S.pd (.inr w') = none →
      StepAs C D S {} ⟨S.s, upd (upd S.pd (.inr w) none) (.inr w') (S.pd (.inr w))⟩

inductive ReachAs (C : Cfg) (D : Design) : SP → Prop
  | init : ReachAs C D ⟨init, fun _ => none⟩
  | step {S S' : SP} {l : Lbl} : ReachAs C D S → StepAs C D S l S' → ReachAs C D S'

/-- Every behaviour of (d+) is one with assists. -/
theorem ReachP.toAs {S : SP} (h : ReachP C D S) : ReachAs C D S := by
  induction h with
  | init => exact .init
  | step _ hst ih => exact .step ih (.p hst)

/-- Removing copies in flight keeps `JP`. -/
theorem JP.sub {S : SP} (J : JP C S) {pd' : Cid → Option Pend}
    (hs : ∀ k p, pd' k = some p → S.pd k = some p) : JP C (⟨S.s, pd'⟩ : SP) :=
  ⟨J.cop0, fun k p h => J.bfree k p (hs k p h),
   fun k p k' p' h h' hb => J.buniq k p k' p' (hs k p h) (hs k' p' h') hb,
   fun k p h => J.xlive k p (hs k p h), fun k p h => J.xun k p (hs k p h),
   fun k p h => J.phase k p (hs k p h), fun t p h => J.thr t p (hs _ p h),
   fun w p h => J.wrk w p (hs _ p h)⟩

theorem JP.drop {S : SP} (J : JP C S) (k : Cid) : JP C (⟨S.s, upd S.pd k none⟩ : SP) :=
  J.sub fun k' p h => by
    by_cases hk : k' = k
    · subst hk; simp at h
    · rwa [upd_ne _ _ hk] at h

theorem JP.mv {S : SP} (J : JP C S) {w w' : Nat} (hne : w ≠ w') (h0 : S.pd (.inr w') = none) :
    JP C (⟨S.s, upd (upd S.pd (.inr w) none) (.inr w') (S.pd (.inr w))⟩ : SP) := by
  have get : ∀ k p, upd (upd S.pd (.inr w) none) (.inr w') (S.pd (.inr w)) k = some p →
      (k = .inr w' ∧ S.pd (.inr w) = some p) ∨ (k ≠ .inr w' ∧ k ≠ .inr w ∧ S.pd k = some p) := by
    intro k p h
    by_cases h1 : k = .inr w'
    · subst h1; simp at h; exact .inl ⟨rfl, h⟩
    · rw [upd_ne _ _ h1] at h
      by_cases h2 : k = .inr w
      · subst h2; simp at h
      · rw [upd_ne _ _ h2] at h; exact .inr ⟨h1, h2, h⟩
  have orig : ∀ k p, upd (upd S.pd (.inr w) none) (.inr w') (S.pd (.inr w)) k = some p →
      ∃ k0, S.pd k0 = some p := fun k p h => by
    rcases get k p h with ⟨_, h⟩ | ⟨_, _, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  refine ⟨J.cop0, fun k p h => ?_, fun k1 p1 k2 p2 h1 h2 hb => ?_, fun k p h => ?_,
    fun k p h => ?_, fun k p h => ?_, fun t p h => ?_, fun v p h => ?_⟩
  · obtain ⟨k0, h⟩ := orig k p h; exact J.bfree k0 p h
  · rcases get k1 p1 h1 with ⟨e1, h1⟩ | ⟨n1, m1, h1⟩ <;>
      rcases get k2 p2 h2 with ⟨e2, h2⟩ | ⟨n2, m2, h2⟩
    · rw [e1, e2]
    · exact absurd (J.buniq _ _ _ _ h1 h2 hb) m2
    · exact absurd (J.buniq _ _ _ _ h2 h1 hb.symm) m1
    · exact J.buniq _ _ _ _ h1 h2 hb
  · obtain ⟨k0, h⟩ := orig k p h; exact J.xlive k0 p h
  · obtain ⟨k0, h⟩ := orig k p h; exact J.xun k0 p h
  · obtain ⟨k0, h⟩ := orig k p h; exact J.phase k0 p h
  · rcases get (.inl t) p h with ⟨e, _⟩ | ⟨_, _, h⟩
    · cases e
    · exact J.thr t p h
  · rcases get (.inr v) p h with ⟨_, h⟩ | ⟨_, _, h⟩
    · exact J.wrk w p h
    · exact J.wrk v p h

/-- One step of (d+) keeps the simulation (the step case of `ReachP.sim`). -/
theorem StepP.sim (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : SP} {l : Lbl}
    (hR : Reach C D S.s) (J : JP C S) (hst : StepP C D S l S') : Reach C D S'.s ∧ JP C S' := by
  cases hst with
  | base h hco hfr hpc hrd _ => exact ⟨.step hR h, JP.base hf4 hf5 hR J h hco hfr hpc hrd⟩
  | tcp t a f j sr x e o b hp hk hcp hev hm hu hfb =>
    exact ⟨hR, JP.cp hf4 hf5 hR J (.inl t) x b hk hcp hev hm hu hfb
      (fun t' he => by cases he; exact ⟨a, f, j, sr, e, o, hp⟩)⟩
  | wcp w x b hk hcp hev hm hu hfb =>
    exact ⟨hR, JP.cp hf4 hf5 hR J (.inr w) x b hk hcp hev hm hu hfb (fun t he => by cases he)⟩
  | ins k p hk =>
    refine ⟨?_, JP.ins J k p hk⟩
    split
    · rename_i hu
      obtain ⟨hcp, hev, hm, hsn⟩ := J.xun k p hk hu
      obtain ⟨hl, he, ht⟩ := J.bfree k p hk
      rw [hsn]
      exact reach_insP hR hcp hev hm hu (J.cop0 _) ⟨hl, he⟩ ht
    · exact hR

/-- **Simulation**: every reachable state of (d+) with assists, with its copies in flight
dropped, is a reachable state of the base model, and the copies in flight satisfy `JP`. -/
theorem ReachAs.sim (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (h : ReachAs C D S) :
    Reach C D S.s ∧ JP C S := by
  induction h with
  | init => exact ⟨.init, JP.init⟩
  | step hA hst ih =>
    obtain ⟨hR, J⟩ := ih
    cases hst with
    | p hp => exact hp.sim hf4 hf5 hR J
    | wdrop w => exact ⟨hR, J.drop _⟩
    | wmv w w' hne h0 => exact ⟨hR, J.mv hne h0⟩

/-- An assist's thread migrates to another CPU (the base step `mg`) with every copy in flight
kept: under `JP` the base step is a step of (d+). -/
theorem StepP.mg {S : SP} (J : JP C S) {t c : Nat} (hok : S.s.ctxOK C t false) (hc : c < C.nc)
    (hs : S.s.seen t = S.s.cseen c)
    (hi : ∀ u, u < C.nt → S.s.cpu u = c → S.s.pc u false = .idle ∧ S.s.pc u true = .idle) :
    StepP C D S {} ⟨{ S.s with cpu := upd S.s.cpu t c }, S.pd⟩ :=
  .base (Step.mg S.s t c hok hc hs hi) rfl (fun k p h => (J.bfree k p h).1)
    (fun _ _ _ => rfl) (fun hc h => absurd hc h) (fun _ a hu hp => by simp [hu] at hp)

theorem ReachAs.reach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (h : ReachAs C D S) :
    Reach C D S.s := (h.sim hf4 hf5).1

end Binman
