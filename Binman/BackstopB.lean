import Binman.Backstop
import Binman.CopyEnds
import Binman.HandshakeB

/-!
# The backstop, part (b): after any step a choose follows whose H1 came later

In a run fair to the collector (`BFair`: marking `MFair`, the handshakes `HFair`, the copy phase
`CFair`, and the three phase steps H1, choose and H3), under the bounded handshake rule `FPrio`
(P21), the scheduling rule `Abandon` (P22), finite frontiers `DFin` (A14), atomic scans
(`fs = false`), room for copies (`Room`, R2's obligation) and finitely many objects to copy at
every copy phase (`CopyFin`), every phase ends, so from any step `n` the collector runs an H1 at
some step `h ≥ n` and then a choose at some step `m > h` (`choose_follows`).

**Wake or abort (`wake_or_abort`).** Along a run with the ghost of `Backstop` (the objects
reachable since the last H1), that choose is a point where every address is either available
for allocation (a stalled allocation can be served: wake) or lies in a region of the new
evacuation set, in a young region, or in a region holding an object reachable at some state
since the cycle's H1, which came at or after `n` (`abort_justified`: an abort is justified).
The model has no stall state: "wake" is stated as "the address is available right after
the choose".
-/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-- Outside the copy phase no copy is in flight. -/
theorem rd_cop {s s' : St} {l : Lbl} (E : EpInv C s) (hst : Step C D s l s') (h : s.cp = .copy)
    (h' : s'.cp ≠ .copy) (x : Nat) : s'.cop x = none := by
  have hr0 : s.rstage = 0 := Classical.byContradiction fun h0 => by
    have := E.stage h0; rw [h] at this; exact absurd this (by decide)
  cases hst
  case rd _ _ hco => exact hco x
  all_goals exfalso; apply h'
  all_goals first
    | (exact h)
    | (rw [ldSt_cp]; exact h)
    | (rw [scC_cp]; exact h)
    | (simp only [ckSt_cp]; exact h)
    | (simp only [ackSt_cp]; exact h)
    | (simp only [trSt]; split <;> exact h)
    | (split <;> first | exact h | (simp only [ckSt_cp, ackSt_cp]; exact h))
    | (simp only [alSt, spSt]; split <;> exact h)
    | (simp_all; done)

/-- No copy in flight outside the copy phase, preserved by a step (the step form of
`cop_none`). -/
theorem cop_none_step {s s' : St} {l : Lbl} (E : EpInv C s)
    (ih : s.cp ≠ .copy → ∀ x, s.cop x = none) (hst : Step C D s l s') :
    s'.cp ≠ .copy → ∀ x, s'.cop x = none := by
  intro h x
  by_cases hc : s.cp = .copy
  · exact rd_cop E hst hc h x
  · by_cases he : s'.cop x = s.cop x
    · rw [he]; exact ih hc x
    · rcases step_cop hst he with ⟨_, hc', _⟩ | ⟨h0, _⟩
      · exact absurd hc' hc
      · exact h0

theorem cop_none (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (hR : Reach C D s) :
    s.cp ≠ .copy → ∀ x, s.cop x = none := by
  induction hR with
  | init => intro _ x; rfl
  | @step s s' l hR hst ih => exact cop_none_step (Inv.ofReach hf4 hf5 hR).ep ih hst

/-- Only choose leaves `ended` for `chosen`. -/
theorem ch_of {s s' : St} {l : Lbl} (hst : Step C D s l s') (h : s.cp = .ended)
    (h1 : s'.cp = .chosen) : ∃ E, s' = chSt C s E := by
  have h2 : s.cp ≠ .chosen := by rw [h]; decide
  cases hst
  case ch E _ _ _ => exact ⟨E, rfl⟩
  all_goals exfalso
  all_goals first
    | (exact h2 h1)
    | (simp at h1; done)
    | (rw [ldSt_cp] at h1; exact h2 h1)
    | (rw [scC_cp] at h1; exact h2 h1)
    | (simp only [ckSt_cp] at h1; exact h2 h1)
    | (simp only [ackSt_cp] at h1; exact h2 h1)
    | (simp only [trSt] at h1; split at h1 <;> exact h2 h1)
    | (split at h1 <;> first | exact h2 h1 | (simp only [ckSt_cp, ackSt_cp] at h1; exact h2 h1))
    | (simp only [alSt, spSt] at h1; split at h1 <;> exact h2 h1)

/-- The phase after `done` is `h1wait`; after `ended`, `chosen`; after `chosen`, `h3wait`. -/
theorem next_cp {s s' : St} {l : Lbl} (E : EpInv C s) (hst : Step C D s l s') :
    (s.cp = .done → s'.cp = .done ∨ s'.cp = .h1wait) ∧
    (s.cp = .ended → s'.cp = .ended ∨ s'.cp = .chosen) ∧
    (s.cp = .chosen → s'.cp = .chosen ∨ s'.cp = .h3wait) := by
  rcases step_cp hst with h' | ⟨h', h''⟩ | ⟨_, h''⟩ | ⟨h', h2, _⟩ | ⟨h', h''⟩ | ⟨h', h''⟩ |
      ⟨_, h''⟩ | ⟨_, h'', _⟩
  · refine ⟨fun h => .inl (h'.trans h), fun h => .inl (h'.trans h), fun h => .inl (h'.trans h)⟩
  · refine ⟨fun _ => .inr h', fun h => ?_, fun h => ?_⟩ <;> (rw [h] at h''; cases h'')
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (rw [h] at h''; cases h'')
  · have hs := E.stage (by omega)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (rw [h] at hs; cases hs)
  · refine ⟨fun h => ?_, fun _ => .inr h', fun h => ?_⟩ <;> (rw [h] at h''; cases h'')
  · refine ⟨fun h => ?_, fun h => ?_, fun _ => .inr h'⟩ <;> (rw [h] at h''; cases h'')
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (rw [h] at h''; cases h'')
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (rw [h] at h''; cases h'')

/-- Weak fairness, on effects, of everything a cycle needs. `ch` is implied by weak fairness of
choose (enabled at `ended` with an empty evacuation set); `h3` and `h1` are the guards of H3
and H1. -/
structure BFair (C : Cfg) (D : Design) (ρ : Nat → St) : Prop where
  m : MFair C D ρ
  h : HFair C D ρ
  c : CFair C D ρ
  ch : WFair (fun n => (ρ n).cp = .ended) (fun n => (ρ (n + 1)).cp = .chosen)
  h3 : WFair (fun n => (ρ n).cp = .chosen ∧ (ρ n).hsDone C) (fun n => (ρ (n + 1)).cp = .h3wait)
  h1 : WFair (fun n => (ρ n).cp = .done ∧ (ρ n).hsDone C ∧ ∀ x, (ρ n).cop x = none)
    (fun n => (ρ (n + 1)).cp = .h1wait)

/-- Every copy phase starts with finitely many objects to copy and copies in flight. -/
def CopyFin (C : Cfg) (ρ : Nat → St) : Prop :=
  ∀ n, (ρ n).cp = .copy → ∃ K, ∀ x, K ≤ x → ¬ ToCopy C (ρ n) x ∧ (ρ n).cop x = none

/-- The hypotheses of the cycle argument. -/
structure BCtx (C : Cfg) (D : Design) (ρ : Nat → St) : Prop where
  f4 : D.f4 = true
  f5 : D.f5 = true
  fs : D.fs = false
  nc : 0 < C.nc
  run : Run C D ρ
  fair : BFair C D ρ
  prio : FPrio C ρ
  ab : Abandon C ρ
  dfin : DFin ρ
  room : Room C ρ
  cfin : CopyFin C ρ

/-- The state facts the cycle argument uses: those of the handshakes (`JH`),
of the copy phase (`JC`), and no copy in flight outside the copy phase. -/
structure JB (C : Cfg) (s : St) : Prop where
  h : JH C s
  c : JC C s
  copn : s.cp ≠ .copy → ∀ x, s.cop x = none

theorem JB.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {s : St}
    (h : Reach C D s) : JB C s :=
  ⟨JH.ofReach hf4 hf5 hnc h, JC.ofReach hf4 hf5 h, cop_none hf4 hf5 h⟩

/-- `JB` (with `TInv`) is preserved by every base step. -/
theorem JB.step (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl} (J : JB C s)
    (T : TInv C s) (hst : Step C D s l s') : JB C s' ∧ TInv C s' :=
  have I' := Inv.step hf4 hf5 J.h.inv J.h.scan T hst
  have S' := ScanInv.step J.h.inv.ep J.h.inv.r J.h.scan hst
  ⟨⟨⟨I', S', CpuOK.step J.h.inv.ep J.h.cpu hst⟩, ⟨I', S', young_ev_step J.c.yev hst⟩,
    cop_none_step J.h.inv.ep J.copn hst⟩, TInv.step T hst⟩

/-- `JB` carries over to a state that differs only in fields it does not read besides `Inv` and
`ScanInv` (the worker steps' frame). -/
theorem JB.frame {s s' : St} (J : JB C s) (I' : Inv C s') (S' : ScanInv C s')
    (hpk : s'.parked = s.parked) (hse : s'.seen = s.seen) (hcs : s'.cseen = s.cseen)
    (hcpu : s'.cpu = s.cpu) (hev : s'.ev = s.ev) (hy : s'.young = s.young) (hcop : s'.cop = s.cop)
    (hcp : s'.cp = s.cp) : JB C s' :=
  ⟨⟨I', S', fun t ht hp => by
      rw [hpk] at hp; rw [hse, hcs, hcpu]; exact J.h.cpu t ht hp⟩,
   ⟨I', S', fun r he hyr => by rw [hev] at he; rw [hy] at hyr; exact J.c.yev r he hyr⟩,
   fun h x => by rw [hcp] at h; rw [hcop]; exact J.copn h x⟩

/-- The hypotheses of the cycle argument over a run on which `JB` holds, whose steps outside
tracing are base steps, and whose tracing phase is left only for `ended` and is left (`tre`):
the form an extension's runs can satisfy (for the worker system, `tre` comes from
`mark_endsMW` and `stp` from `StepMW.base_off_trace`). -/
structure BCtxJ (C : Cfg) (D : Design) (ρ : Nat → St) : Prop where
  f4 : D.f4 = true
  f5 : D.f5 = true
  nc : 0 < C.nc
  jb : ∀ m, JB C (ρ m)
  stp : ∀ m, (ρ m).cp ≠ .trace → ∃ l, Step C D (ρ m) l (ρ (m + 1))
  trn : ∀ m, (ρ m).cp = .trace → (ρ (m + 1)).cp = .trace ∨ (ρ (m + 1)).cp = .ended
  tre : ∀ n, (ρ n).cp = .trace → ∃ k, n ≤ k ∧ (ρ k).cp = .ended
  hf : HFair C D ρ
  cf : CFair C D ρ
  ch : WFair (fun n => (ρ n).cp = .ended) (fun n => (ρ (n + 1)).cp = .chosen)
  h3 : WFair (fun n => (ρ n).cp = .chosen ∧ (ρ n).hsDone C) (fun n => (ρ (n + 1)).cp = .h3wait)
  h1 : WFair (fun n => (ρ n).cp = .done ∧ (ρ n).hsDone C ∧ ∀ x, (ρ n).cop x = none)
    (fun n => (ρ (n + 1)).cp = .h1wait)
  prio : FPrio C ρ
  dfin : DFin ρ
  room : Room C ρ
  cfin : CopyFin C ρ

namespace BCtxJ

variable {ρ : Nat → St} (K : BCtxJ C D ρ)
include K

theorem ep (m : Nat) : EpInv C (ρ m) := (K.jb m).h.inv.ep

theorem nxt (m : Nat) :
    ((ρ m).cp = .done → (ρ (m + 1)).cp = .done ∨ (ρ (m + 1)).cp = .h1wait) ∧
    ((ρ m).cp = .ended → (ρ (m + 1)).cp = .ended ∨ (ρ (m + 1)).cp = .chosen) ∧
    ((ρ m).cp = .chosen → (ρ (m + 1)).cp = .chosen ∨ (ρ (m + 1)).cp = .h3wait) := by
  by_cases ht : (ρ m).cp = .trace
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (rw [ht] at h; cases h)
  · obtain ⟨_, hs⟩ := K.stp m ht; exact next_cp (K.ep m) hs

/-- From `done`, an H1 follows. -/
theorem done_next {n : Nat} (h : (ρ n).cp = .done) :
    ∃ k, n ≤ k ∧ (ρ k).cp = .done ∧ (ρ (k + 1)).cp = .h1wait := by
  refine Classical.byContradiction fun hn => ?_
  have hd : ∀ k, n ≤ k → (ρ k).cp = .done := fwd_ind h fun k hk h0 =>
    ((K.nxt k).1 h0).resolve_right fun h' => hn ⟨k, hk, h0, h'⟩
  obtain ⟨k, hk, hk2⟩ := wf_ev K.h1 (T := n) fun m hm =>
    ⟨hd m hm, (K.ep m).hs (by simp [hd m hm]),
      (K.jb m).copn (by rw [hd m hm]; decide)⟩
  rw [hd (k + 1) (by omega)] at hk2; cases hk2

/-- From `ended`, a choose follows. -/
theorem ended_next {n : Nat} (h : (ρ n).cp = .ended) :
    ∃ k, n ≤ k ∧ (∀ j, n ≤ j → j ≤ k → (ρ j).cp = .ended) ∧
      ∃ E, ρ (k + 1) = chSt C (ρ k) E := by
  -- the first step from `n` on that leaves `ended`
  have key : ∀ k, n ≤ k → (∀ j, n ≤ j → j ≤ k → (ρ j).cp = .ended) ∨
      ∃ k', n ≤ k' ∧ k' < k ∧ (∀ j, n ≤ j → j ≤ k' → (ρ j).cp = .ended) ∧
        ∃ E, ρ (k' + 1) = chSt C (ρ k') E := by
    refine fwd_ind (.inl fun j h1 h2 => by rw [show j = n by omega]; exact h) fun k hk ih => ?_
    rcases ih with ha | ⟨k', h1, h2, h3, h4⟩
    · rcases (K.nxt k).2.1 (ha k hk (Nat.le_refl _)) with h' | h'
      · refine .inl fun j h1 h2 => ?_
        by_cases hj : j = k + 1
        · rw [hj]; exact h'
        · exact ha j h1 (by omega)
      · obtain ⟨_, hs⟩ := K.stp k (by rw [ha k hk (Nat.le_refl _)]; decide)
        exact .inr ⟨k, hk, by omega, ha, ch_of hs (ha k hk (Nat.le_refl _)) h'⟩
    · exact .inr ⟨k', h1, by omega, h3, h4⟩
  refine Classical.byContradiction fun hn => ?_
  have hd : ∀ k, n ≤ k → (ρ k).cp = .ended := fun k hk => by
    rcases key k hk with ha | ⟨k', h1, _, h3, h4⟩
    · exact ha k hk (Nat.le_refl _)
    · exact absurd ⟨k', h1, h3, h4⟩ hn
  obtain ⟨k, hk, hk2⟩ := wf_ev K.ch (T := n) hd
  rw [hd (k + 1) (by omega)] at hk2; cases hk2

/-- From `chosen`, H3 follows. -/
theorem chosen_next {n : Nat} (h : (ρ n).cp = .chosen) : ∃ k, n ≤ k ∧ (ρ k).cp = .h3wait := by
  refine Classical.byContradiction fun hn => ?_
  have hd : ∀ k, n ≤ k → (ρ k).cp = .chosen := fwd_ind h fun k hk h0 =>
    ((K.nxt k).2.2 h0).resolve_right fun h' => hn ⟨k + 1, by omega, h'⟩
  obtain ⟨k, hk, hk2⟩ := wf_ev K.h3 (T := n) fun m hm =>
    ⟨hd m hm, (K.ep m).hs (by simp [hd m hm])⟩
  rw [hd (k + 1) (by omega)] at hk2; cases hk2

theorem copy_done {n : Nat} (h : (ρ n).cp = .copy) : ∃ k, n ≤ k ∧ (ρ k).cp = .done :=
  let ⟨_, hK⟩ := K.cfin n h
  copy_endsJ (fun m => (K.jb m).c) (fun m _ hc => K.stp m hc) K.cf K.room h hK

theorem h3_done {n : Nat} (h : (ρ n).cp = .h3wait) : ∃ k, n ≤ k ∧ (ρ k).cp = .done := by
  obtain ⟨k, hk, h'⟩ := hs3F_endsJ K.f4 K.f5 K.nc (fun m => (K.jb m).h) (fun m _ hc => K.stp m hc)
    K.hf K.prio K.dfin h
  obtain ⟨k', hk', h''⟩ := K.copy_done h'
  exact ⟨k', by omega, h''⟩

theorem ended_done {n : Nat} (h : (ρ n).cp = .ended) : ∃ k, n ≤ k ∧ (ρ k).cp = .done := by
  obtain ⟨k, hk, _, E, hE⟩ := K.ended_next h
  obtain ⟨k', hk', h'⟩ := K.chosen_next (n := k + 1) (by rw [hE]; rfl)
  obtain ⟨k'', hk'', h''⟩ := K.h3_done h'
  exact ⟨k'', by omega, h''⟩

theorem trace_ended {n : Nat} (h : (ρ n).cp = .trace) : ∃ k, n ≤ k ∧ (ρ k).cp = .ended :=
  K.tre n h

theorem h1_ended {n : Nat} (h : (ρ n).cp = .h1wait) : ∃ k, n ≤ k ∧ (ρ k).cp = .ended := by
  obtain ⟨k, hk, h'⟩ := hsF_endsJ K.f4 K.f5 K.nc (fun m => (K.jb m).h) (fun m _ hc => K.stp m hc)
    K.hf K.prio K.dfin h
  obtain ⟨k', hk', h''⟩ := K.trace_ended h'
  exact ⟨k', by omega, h''⟩

/-- From `h1wait`, the first `ended`: in between only `h1wait` and `trace`. -/
theorem h1_first_ended {n : Nat} (h : (ρ n).cp = .h1wait) :
    ∃ e, n ≤ e ∧ (ρ e).cp = .ended ∧ ∀ j, n ≤ j → j < e → inWin (ρ j) := by
  obtain ⟨e0, he0, hE0⟩ := K.h1_ended h
  have key : ∀ k, n ≤ k → (∀ j, n ≤ j → j ≤ k → (ρ j).cp = .h1wait ∨ (ρ j).cp = .trace) ∨
      ∃ e, n ≤ e ∧ e ≤ k ∧ (ρ e).cp = .ended ∧
        ∀ j, n ≤ j → j < e → (ρ j).cp = .h1wait ∨ (ρ j).cp = .trace := by
    refine fwd_ind (.inl fun j h1 h2 => by rw [show j = n by omega]; exact .inl h) fun k hk ih => ?_
    rcases ih with ha | ⟨e, h1, h2, h3, h4⟩
    · have hn' : (ρ (k + 1)).cp = .h1wait ∨ (ρ (k + 1)).cp = .trace ∨
          (ρ (k + 1)).cp = .ended := by
        rcases ha k hk (Nat.le_refl _) with h' | h'
        · obtain ⟨_, hs⟩ := K.stp k (by rw [h']; decide)
          rcases (h1_cp (K.ep k) hs h').1 with h'' | h''
          · exact .inl h''
          · exact .inr (.inl h'')
        · rcases K.trn k h' with h'' | h''
          · exact .inr (.inl h'')
          · exact .inr (.inr h'')
      rcases hn' with h' | h' | h'
      · exact .inl fun j h1 h2 => by
          by_cases hj : j = k + 1
          · rw [hj]; exact .inl h'
          · exact ha j h1 (by omega)
      · exact .inl fun j h1 h2 => by
          by_cases hj : j = k + 1
          · rw [hj]; exact .inr h'
          · exact ha j h1 (by omega)
      · exact .inr ⟨k + 1, by omega, Nat.le_refl _, h', fun j h1 h2 => ha j h1 (by omega)⟩
    · exact .inr ⟨e, h1, by omega, h3, h4⟩
  rcases key e0 he0 with ha | ⟨e, h1, _, h3, h4⟩
  · rcases ha e0 he0 (Nat.le_refl _) with h' | h' <;> rw [hE0] at h' <;> cases h'
  · refine ⟨e, h1, h3, fun j hj1 hj2 => ?_⟩
    rcases h4 j hj1 hj2 with h' | h'
    · exact .inl h'
    · exact .inr (.inl h')

/-- From any step, the collector reaches `done`. -/
theorem to_done (n : Nat) : ∃ k, n ≤ k ∧ (ρ k).cp = .done := by
  cases hc : (ρ n).cp with
  | done => exact ⟨n, Nat.le_refl _, hc⟩
  | copy => exact K.copy_done hc
  | h3wait => exact K.h3_done hc
  | chosen =>
    obtain ⟨k, hk, h'⟩ := K.chosen_next hc
    obtain ⟨k', hk', h''⟩ := K.h3_done h'
    exact ⟨k', by omega, h''⟩
  | ended => exact K.ended_done hc
  | trace =>
    obtain ⟨k, hk, h'⟩ := K.trace_ended hc
    obtain ⟨k', hk', h''⟩ := K.ended_done h'
    exact ⟨k', by omega, h''⟩
  | h1wait =>
    obtain ⟨k, hk, h'⟩ := K.h1_ended hc
    obtain ⟨k', hk', h''⟩ := K.ended_done h'
    exact ⟨k', by omega, h''⟩

end BCtxJ

namespace BCtx

variable {ρ : Nat → St} (K : BCtx C D ρ)
include K

/-- A base run satisfies the hypotheses of `BCtxJ`. -/
theorem toJ : BCtxJ C D ρ :=
  ⟨K.f4, K.f5, K.nc, fun m => JB.ofReach K.f4 K.f5 K.nc (Run.reach K.run m), fun m _ => K.run.2 m,
   fun m h => let ⟨_, hs⟩ := K.run.2 m; (tr_cp hs h).1,
   fun _ h => mark_ends K.f4 K.f5 K.fs K.run K.fair.m K.ab K.dfin h,
   K.fair.h, K.fair.c, K.fair.ch, K.fair.h3, K.fair.h1, K.prio, K.dfin, K.room, K.cfin⟩

theorem ep (m : Nat) : EpInv C (ρ m) := K.toJ.ep m

/-- From `done`, an H1 follows. -/
theorem done_next {n : Nat} (h : (ρ n).cp = .done) :
    ∃ k, n ≤ k ∧ (ρ k).cp = .done ∧ (ρ (k + 1)).cp = .h1wait := K.toJ.done_next h

/-- From `ended`, a choose follows. -/
theorem ended_next {n : Nat} (h : (ρ n).cp = .ended) :
    ∃ k, n ≤ k ∧ (∀ j, n ≤ j → j ≤ k → (ρ j).cp = .ended) ∧
      ∃ E, ρ (k + 1) = chSt C (ρ k) E := K.toJ.ended_next h

/-- From `chosen`, H3 follows. -/
theorem chosen_next {n : Nat} (h : (ρ n).cp = .chosen) : ∃ k, n ≤ k ∧ (ρ k).cp = .h3wait :=
  K.toJ.chosen_next h

theorem copy_done {n : Nat} (h : (ρ n).cp = .copy) : ∃ k, n ≤ k ∧ (ρ k).cp = .done :=
  K.toJ.copy_done h

theorem h3_done {n : Nat} (h : (ρ n).cp = .h3wait) : ∃ k, n ≤ k ∧ (ρ k).cp = .done :=
  K.toJ.h3_done h

theorem ended_done {n : Nat} (h : (ρ n).cp = .ended) : ∃ k, n ≤ k ∧ (ρ k).cp = .done :=
  K.toJ.ended_done h

theorem trace_ended {n : Nat} (h : (ρ n).cp = .trace) : ∃ k, n ≤ k ∧ (ρ k).cp = .ended :=
  K.toJ.trace_ended h

theorem h1_ended {n : Nat} (h : (ρ n).cp = .h1wait) : ∃ k, n ≤ k ∧ (ρ k).cp = .ended :=
  K.toJ.h1_ended h

/-- From `h1wait`, the first `ended`: in between only `h1wait` and `trace`. -/
theorem h1_first_ended {n : Nat} (h : (ρ n).cp = .h1wait) :
    ∃ e, n ≤ e ∧ (ρ e).cp = .ended ∧ ∀ j, n ≤ j → j < e → inWin (ρ j) := K.toJ.h1_first_ended h

/-- From any step, the collector reaches `done`. -/
theorem to_done (n : Nat) : ∃ k, n ≤ k ∧ (ρ k).cp = .done := K.toJ.to_done n

end BCtx

/-- A step from the marking window is not H1. -/
theorem not_h1_of_win {s s' : St} {l : Lbl} (hw : inWin s) (hst : Step C D s l s') :
    ¬ isH1 s s' := by
  rintro ⟨h1, h2⟩
  rcases step_cp hst with h' | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
      ⟨h', _⟩
  · exact h2 (h'.symm.trans h1)
  · rcases hw with h | h | h | h <;> rw [h] at h' <;> cases h'
  all_goals (rw [h1] at h'; cases h')

/-- `choose_follows` under `BCtxJ`. **After any step a choose follows whose H1 came
later.** From any step `n`, an H1 at a step `h ≥ n`, and a choose at a step `m > h`, with the run
in the marking window from `h + 1` to `m` (so no other H1 in between). -/
theorem choose_followsJ {ρ : Nat → St} (K : BCtxJ C D ρ) (n : Nat) :
    ∃ h m, n ≤ h ∧ h < m ∧ isH1 (ρ h) (ρ (h + 1)) ∧ (ρ m).cp = .ended ∧
      (∀ j, h < j → j ≤ m → inWin (ρ j)) ∧ ∃ E, ρ (m + 1) = chSt C (ρ m) E := by
  obtain ⟨d, hd, hd'⟩ := K.to_done n
  obtain ⟨k, hk, hk1, hk2⟩ := K.done_next hd'
  obtain ⟨e, he, he', hw⟩ := K.h1_first_ended hk2
  obtain ⟨m, hm, hm1, hm2⟩ := K.ended_next he'
  refine ⟨k, m, by omega, by omega, ⟨hk2, by rw [hk1]; decide⟩, hm1 m hm (Nat.le_refl _),
    fun j hj1 hj2 => ?_, hm2⟩
  by_cases hje : j < e
  · exact hw j (by omega) hje
  · exact .inr (.inr (.inl (hm1 j (by omega) hj2)))

/-- **After any step a choose follows whose H1 came later.** (On a base run.) -/
theorem choose_follows {ρ : Nat → St} (K : BCtx C D ρ) (n : Nat) :
    ∃ h m, n ≤ h ∧ h < m ∧ isH1 (ρ h) (ρ (h + 1)) ∧ (ρ m).cp = .ended ∧
      (∀ j, h < j → j ≤ m → inWin (ρ j)) ∧ ∃ E, ρ (m + 1) = chSt C (ρ m) E :=
  choose_followsJ K.toJ n

theorem StepHB.base {S S' : SHB} {l : Lbl} (h : StepHB C D S l S') : Step C D S.s l S'.s := by
  cases h with
  | mk _ h => exact h

theorem StepHB.seen {S S' : SHB} {l : Lbl} (h : StepHB C D S l S') {a : Nat} (ha : S'.seen a) :
    (¬ isH1 S.s S'.s ∧ S.seen a) ∨ Rch C S'.s a := by
  cases h with
  | mk _ _ => exact ha

/-- `wake_or_abort` under `BCtxJ`, for any ghost `sn` that satisfies `HInvB` at every step and
grows as `StepHB`'s does (also the worker system's ghost, `wake_or_abortMW`). -/
theorem wake_or_abortJ {ρ : Nat → St} (K : BCtxJ C D ρ) (sn : Nat → Nat → Prop)
    (hH : ∀ k, HInvB C ⟨ρ k, sn k⟩)
    (hup : ∀ k a, sn (k + 1) a → (¬ isH1 (ρ k) (ρ (k + 1)) ∧ sn k a) ∨ Rch C (ρ (k + 1)) a) (n : Nat) :
    ∃ h m E, n ≤ h ∧ h < m ∧ isH1 (ρ h) (ρ (h + 1)) ∧ ρ (m + 1) = chSt C (ρ m) E ∧
      ∀ b, (ρ (m + 1)).avail C b ∨ E (C.reg b) ∨ (ρ m).young (C.reg b) ∨
        ∃ a, C.reg a = C.reg b ∧ ∃ j, h < j ∧ j ≤ m ∧ Rch C (ρ j) a := by
  obtain ⟨h, m, hh, hm, h1, hcp, _, E, hE⟩ := choose_followsJ K n
  -- `sn m` holds only objects reachable at a step in `(h, m]`
  have hseen : ∀ a, ∀ k, h < k → k ≤ m → sn k a → ∃ j, h < j ∧ j ≤ m ∧ Rch C (ρ j) a := by
    intro a k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk2 ha
      rcases hup k a ha with ⟨hn, ha'⟩ | ha'
      · by_cases hkh : k = h
        · subst hkh; exact absurd h1 hn
        · exact ih (by omega) (by omega) ha'
      · exact ⟨k + 1, hk1, hk2, ha'⟩
  refine ⟨h, m, E, hh, hm, h1, hE, fun b => ?_⟩
  by_cases hb : (ρ (m + 1)).avail C b
  · exact .inl hb
  · rw [hE] at hb
    rcases abort_justified_of (hH m) hcp hb with h' | h' | ⟨a, ha, hsa⟩
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr ⟨a, ha, hseen a m hm (Nat.le_refl _) hsa⟩))

/-- **Wake or abort.** Along a run with the ghost of `Backstop`, from any step `n`: there is a
choose at a step `m`, after an H1 at a step `h ≥ n`, right after which every address is available
for allocation, or lies in a region of the new evacuation set, in a young region, or in a region
holding an object reachable at some state after that H1 (at a step in `(h, m]`). -/
theorem wake_or_abort {σ : Nat → SHB} (h0 : ReachHB C D (σ 0))
    (hσ : ∀ k, ∃ l, StepHB C D (σ k) l (σ (k + 1))) (K : BCtx C D (fun k => (σ k).s)) (n : Nat) :
    ∃ h m E, n ≤ h ∧ h < m ∧ isH1 (σ h).s (σ (h + 1)).s ∧ (σ (m + 1)).s = chSt C (σ m).s E ∧
      ∀ b, (σ (m + 1)).s.avail C b ∨ E (C.reg b) ∨ (σ m).s.young (C.reg b) ∨
        ∃ a, C.reg a = C.reg b ∧ ∃ j, h < j ∧ j ≤ m ∧ Rch C (σ j).s a := by
  have hR : ∀ k, ReachHB C D (σ k) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => obtain ⟨_, hs⟩ := hσ k; exact .step ih hs
  exact wake_or_abortJ K.toJ (fun k => (σ k).seen) (fun k => HInvB.ofReach K.f4 K.f5 (hR k))
    (fun k _ ha => let ⟨_, hs⟩ := hσ k; hs.seen ha) n

end Binman
