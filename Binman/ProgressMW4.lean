import Binman.ProgressMW3

/-! # Progress with several tracing workers: the final round ends, marking ends

`rounds_false` as in `Binman/Progress.lean`, with the collector's and the workers' counters and
their values read at the round's start; every worker is idle once the queue is empty. Then
`mark_endsMW`: marking ends in every fair run of the system with any number of tracing workers
scanning field by field. With one worker it is the termination theorem for one field-by-field
scan, which `mark_ends` does not cover. -/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design} {nw : Nat}

namespace MWCtx

variable {ρ : Nat → SW} {n : Nat} (K : MWCtx C D nw ρ n)
include K

/-- Once nothing is pushed, no context is busy, nothing is grey, flipped or beyond a frontier,
and every worker is idle, the final round ends: a contradiction with tracing forever. -/
theorem rounds_false {T : Nat} (hT : n ≤ T)
    (Hc : ∀ m, T ≤ m → (ρ (m + 1)).s.cnt = (ρ m).s.cnt ∧ (ρ (m + 1)).s.ccnt = (ρ m).s.ccnt)
    (Hw : ∀ m, T ≤ m → (ρ (m + 1)).cb = (ρ m).cb ∧ (ρ (m + 1)).wc = (ρ m).wc)
    (Hi : ∀ m, T ≤ m → ∀ t h, t < C.nt → (ρ m).s.pc t h = .idle)
    (Hb : ∀ m, T ≤ m → ∀ c x, c < C.nc → ¬ (ρ m).s.buf c x)
    (Hq : ∀ m, T ≤ m → ∀ x, ¬ (ρ m).s.q x)
    (Hid : ∀ m, T ≤ m → ∀ w, w < nw → ((ρ m).ws w).sc = none)
    (Hu : ∀ m, T ≤ m → ∀ t, ¬ UF C (ρ m).s t)
    (Hd : ∀ m, T ≤ m → ∀ p, ¬ DS C (ρ m).s p) : False := by
  have rd : ∀ m, T ≤ m → ∀ t, t < C.nt → (ρ m).s.seen t = (ρ m).s.ep ∧ ∀ i, ¬ (ρ m).s.deep t i :=
    fun m hm t ht => ⟨by
      have h1 := (K.inv m).ep.seen_le t
      have h2 := Hu m hm t
      exact Classical.byContradiction fun h => h2 ⟨ht, by omega⟩,
      fun i hd => Hd m hm (t, i) ⟨ht, hd⟩⟩
  have rnd := fun m (hm : T ≤ m) => K.roundS (m := m) (by omega)
  have r0w := fun m => let ⟨_, hs⟩ := K.stp m; hs.r0w
  have ab : ∀ m, T ≤ m → (ρ m).s.rstage ≠ 0 → (ρ (m + 1)).s.rstage = 0 → RFailMW C nw (ρ m) := by
    intro m hm h0 h1
    rcases K.ab m h0 h1 with h | h
    · rw [K.tr (m + 1) (by omega)] at h; exact absurd h (by simp)
    · exact h
  -- the round's start values equal the counters, once a round has started after `T`
  let G := fun m => (ρ m).s.rstage ≠ 0 → (ρ m).s.r0 = (ρ m).s.cnt ∧ (ρ m).s.rc0 = (ρ m).s.ccnt ∧
    (ρ m).cb0 = (ρ m).cb ∧ (ρ m).wr0 = (ρ m).wc
  have gstep : ∀ m, T ≤ m → G m → G (m + 1) := by
    intro m hm hg h1
    rw [(Hc m hm).1, (Hc m hm).2, (Hw m hm).1, (Hw m hm).2]
    by_cases h0 : (ρ m).s.rstage = 0
    · rcases (rnd m hm).1 (by rw [h0]; exact h1) with ⟨_, _, hr, hc⟩ | ⟨h, _⟩ | h
      · rename_i h01
        obtain ⟨_, hs⟩ := K.stp m
        obtain ⟨a, b⟩ := hs.r0w' h0 h01
        exact ⟨hr, hc, a, b⟩
      · rw [h0] at h; exact absurd h (by simp)
      · exact absurd h h1
    · obtain ⟨a, b, _, _⟩ := (rnd m hm).2 h0
      rcases r0w m with ⟨c, d⟩ | ⟨h, _⟩
      · rw [a, b, c, d]; exact hg h0
      · exact absurd h h0
  have gall : ∀ m0, T ≤ m0 → G m0 → ∀ m, m0 ≤ m → G m := fun m0 hm0 hg m hm =>
    keep_all (S := fun m (_ : Unit) => G m) (fun m hm' _ h => gstep m (by omega) h) hm (x := ()) hg
  -- the wave completes at stage 2
  have racks : ∀ m, T ≤ m → (∀ k, m ≤ k → (ρ k).s.rstage = 2) →
      ∃ m', m ≤ m' ∧ ∀ k, m' ≤ k → ∀ t, t < C.nt → (ρ k).s.rack t := by
    intro m hm h2
    obtain ⟨T1, h1⟩ := ev_all (P := fun t k => (ρ k).s.rack t) C.nt (fun t ht => by
      obtain ⟨k, hk, hr⟩ := wf_ev (K.fair.rA5 t ht) (T := m)
        (fun k hk => ⟨h2 k hk, .inr ⟨Hi k (by omega) t false ht, Hi k (by omega) t true ht⟩⟩)
      exact ⟨k + 1, fun k' hk' => keep_all (S := fun k (_ : Unit) => (ρ k).s.rack t)
        (fun j hj _ h => ((rnd j (by omega)).2 (by rw [h2 j (by omega)]; simp)).2.2.2 t h) hk'
        (x := ()) hr⟩)
    exact ⟨max m T1, by omega, fun k hk t ht => h1 k (by omega) t ht⟩
  -- stage 2 with the start values equal to the counters: the round ends
  have st2 : ∀ m, T ≤ m → (ρ m).s.rstage = 2 → G m → False := by
    intro m hm h2 hg
    have stay : ∀ k, m ≤ k → (ρ k).s.rstage = 2 := by
      intro k hk
      induction k with
      | zero => have : m = 0 := by omega
                subst this; exact h2
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact h2
        · have h2k := ih (by omega)
          refine Classical.byContradiction fun hne => ?_
          rcases (rnd k (by omega)).1 (by rw [h2k]; exact hne) with
            ⟨h, _⟩ | ⟨h, _⟩ | h
          · rw [h2k] at h; exact absurd h (by simp)
          · rw [h2k] at h; exact absurd h (by simp)
          · have hf := ab k (by omega) (by rw [h2k]; simp) h
            obtain ⟨a, _, c, d⟩ := gall m hm hg k (by omega) (by rw [h2k]; simp)
            exact hf.2.2 ⟨fun c' _ => by rw [a], c.symm, fun w _ => by rw [d],
              Hid k (by omega)⟩
    obtain ⟨m', hm', hr⟩ := racks m hm stay
    obtain ⟨k, hk, he⟩ := wf_ev K.fair.rE5 (T := m') (fun k hk => by
      obtain ⟨a, _, c, d⟩ := gall m hm hg k (by omega) (by rw [stay k (by omega)]; simp)
      exact ⟨K.f5, stay k (by omega), hr k hk, fun c' _ => by rw [a], c.symm,
        fun w _ => by rw [d], Hid k (by omega)⟩)
    rw [K.tr (k + 1) (by omega)] at he; exact absurd he (by simp)
  -- stage 2 in general: the round is left
  have st2' : ∀ m, T ≤ m → (ρ m).s.rstage = 2 → ∃ k, m ≤ k ∧ (ρ k).s.rstage = 0 := by
    intro m hm h2
    refine Classical.byContradiction fun hn => ?_
    have stay : ∀ k, m ≤ k → (ρ k).s.rstage = 2 := by
      intro k hk
      induction k with
      | zero => have : m = 0 := by omega
                subst this; exact h2
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact h2
        · have h2k := ih (by omega)
          refine Classical.byContradiction fun hne => ?_
          rcases (rnd k (by omega)).1 (by rw [h2k]; exact hne) with
            ⟨h, _⟩ | ⟨h, _⟩ | h
          · rw [h2k] at h; exact absurd h (by simp)
          · rw [h2k] at h; exact absurd h (by simp)
          · exact hn ⟨k + 1, by omega, h⟩
    obtain ⟨m', hm', hr⟩ := racks m hm stay
    have fix : ∀ k, m' ≤ k → (ρ k).s.r0 = (ρ m').s.r0 ∧ (ρ k).s.cnt = (ρ m').s.cnt ∧
        (ρ k).cb0 = (ρ m').cb0 ∧ (ρ k).wr0 = (ρ m').wr0 ∧ (ρ k).cb = (ρ m').cb ∧
        (ρ k).wc = (ρ m').wc := by
      intro k hk
      induction k with
      | zero => have : m' = 0 := by omega
                subst this; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ k ih =>
        by_cases hmk : m' = k + 1
        · subst hmk; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨a, c, e, f, g, h⟩ := ih (by omega)
          obtain ⟨a', _, _, _⟩ := (rnd k (by omega)).2 (by rw [stay k (by omega)]; simp)
          rcases r0w k with ⟨e', f'⟩ | ⟨h0, _⟩
          · exact ⟨a'.trans a, ((Hc k (by omega)).1).trans c, e'.trans e, f'.trans f,
              ((Hw k (by omega)).1).trans g, ((Hw k (by omega)).2).trans h⟩
          · rw [stay k (by omega)] at h0; exact absurd h0 (by simp)
    by_cases he : (∀ c, c < C.nc → (ρ m').s.cnt c = (ρ m').s.r0 c) ∧ (ρ m').cb = (ρ m').cb0 ∧
        ∀ w, w < nw → (ρ m').wc w = (ρ m').wr0 w
    · obtain ⟨k, hk, hend⟩ := wf_ev K.fair.rE5 (T := m') (fun k hk => by
        obtain ⟨a, c, e, f, g, h⟩ := fix k hk
        exact ⟨K.f5, stay k (by omega), hr k hk, fun c' hc' => by rw [a, c]; exact he.1 c' hc',
          by rw [g, e]; exact he.2.1, fun w hw => by rw [h, f]; exact he.2.2 w hw,
          Hid k (by omega)⟩)
      rw [K.tr (k + 1) (by omega)] at hend; exact absurd hend (by simp)
    · obtain ⟨k, hk, h0⟩ := wf_ev K.fair.rX (T := m') (fun k hk => by
        obtain ⟨a, c, e, f, g, h⟩ := fix k hk
        refine ⟨stay k (by omega), hr k hk, fun ⟨h1, h2, h3, _⟩ => he ⟨fun c' hc' => ?_, ?_, ?_⟩⟩
        · have := h1 c' hc'; rw [a, c] at this; exact this
        · rw [g, e] at h2; exact h2
        · intro w hw; have := h3 w hw; rw [h, f] at this; exact this)
      rw [stay (k + 1) (by omega)] at h0; exact absurd h0 (by simp)
  -- stage 1: the round moves on
  have st1 : ∀ m, T ≤ m → (ρ m).s.rstage = 1 →
      ∃ k, m ≤ k ∧ (ρ k).s.rstage = 1 ∧ (ρ (k + 1)).s.rstage ≠ 1 := by
    intro m hm h1
    refine Classical.byContradiction fun hn => ?_
    have stay : ∀ k, m ≤ k → (ρ k).s.rstage = 1 := by
      intro k hk
      induction k with
      | zero => have : m = 0 := by omega
                subst this; exact h1
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact h1
        · have h1k := ih (by omega)
          exact Classical.byContradiction fun hne => hn ⟨k, by omega, h1k, hne⟩
    obtain ⟨T1, hb1⟩ := ev_all (P := fun c k => (ρ k).s.rbuf c) C.nc (fun c hc => by
      obtain ⟨k, hk, hr⟩ := wf_ev (K.fair.rB5 c hc) (T := m)
        (fun k hk => ⟨stay k hk, fun x => Hb k (by omega) c x hc⟩)
      exact ⟨k + 1, fun k' hk' => keep_all (S := fun k (_ : Unit) => (ρ k).s.rbuf c)
        (fun j hj _ h => ((rnd j (by omega)).2 (by rw [stay j (by omega)]; simp)).2.2.1 c h) hk'
        (x := ()) hr⟩)
    obtain ⟨k, hk, h2⟩ := wf_ev K.fair.rQ5 (T := max m T1) (fun k hk =>
      ⟨stay k (by omega), fun c hc => hb1 k (by omega) c hc, Hq k (by omega),
        fun t ht => rd k (by omega) t ht⟩)
    rw [stay (k + 1) (by omega)] at h2; exact absurd h2 (by simp)
  -- stage 0: a round starts
  have st0 : ∀ m, T ≤ m → (ρ m).s.rstage = 0 →
      ∃ k, m ≤ k ∧ (ρ k).s.rstage = 0 ∧ (ρ (k + 1)).s.rstage ≠ 0 := by
    intro m hm h0
    refine Classical.byContradiction fun hn => ?_
    have stay : ∀ k, m ≤ k → (ρ k).s.rstage = 0 := by
      intro k hk
      induction k with
      | zero => have : m = 0 := by omega
                subst this; exact h0
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact h0
        · have h0k := ih (by omega)
          exact Classical.byContradiction fun hne => hn ⟨k, by omega, h0k, hne⟩
    obtain ⟨k, hk, h1⟩ := wf_ev K.fair.rS (T := m) (fun k hk => ⟨K.tr k (by omega), stay k hk⟩)
    rw [stay (k + 1) (by omega)] at h1; exact absurd h1 (by simp)
  -- from stage 1 after a fresh start: stage 2 with matching start values
  have from1 : ∀ m, T ≤ m → (ρ m).s.rstage = 1 → G m → False := by
    intro m hm h1 hg
    obtain ⟨j, hj, hj1, hj2⟩ := st1 m hm h1
    rcases (rnd j (by omega)).1 (by rw [hj1]; exact hj2) with ⟨h, _⟩ | ⟨_, h⟩ | h
    · rw [hj1] at h; exact absurd h (by simp)
    · exact st2 (j + 1) (by omega) h (gall m hm hg (j + 1) (by omega))
    · have hf := ab j (by omega) (by rw [hj1]; simp) h
      have := hf.1; rw [hj1] at this; exact absurd this (by simp)
  -- a fresh round from stage 0
  have from0 : ∀ m, T ≤ m → (ρ m).s.rstage = 0 → False := by
    intro m hm h0
    obtain ⟨k, hk, hk0, hk1⟩ := st0 m hm h0
    exact from1 (k + 1) (by omega)
      (by
        rcases (rnd k (by omega)).1 (by rw [hk0]; exact hk1) with ⟨_, h1, _, _⟩ | ⟨h, _⟩ | h
        · exact h1
        · rw [hk0] at h; exact absurd h (by simp)
        · exact absurd h hk1)
      (gstep k (by omega) (fun h => absurd hk0 h))
  have hle := rstageMH_le K.f4 K.f5 K.fs (K.reach T)
  by_cases h0 : (ρ T).s.rstage = 0
  · exact from0 T (Nat.le_refl _) h0
  by_cases h2 : (ρ T).s.rstage = 2
  · obtain ⟨k, hk, hk0⟩ := st2' T (Nat.le_refl _) h2
    exact from0 k hk hk0
  have h1 : (ρ T).s.rstage = 1 := by omega
  obtain ⟨j, hj, hj1, hj2⟩ := st1 T (Nat.le_refl _) h1
  rcases (rnd j (by omega)).1 (by rw [hj1]; exact hj2) with ⟨h, _⟩ | ⟨_, h⟩ | h
  · rw [hj1] at h; exact absurd h (by simp)
  · obtain ⟨k, hk, hk0⟩ := st2' (j + 1) (by omega) h
    exact from0 k (by omega) hk0
  · exact from0 (j + 1) (by omega) h

end MWCtx

/-- **Marking ends with several tracing workers and hand-offs.** In an infinite run of the
system with any number of tracing workers, each scanning one field at a time, whose scans may be
handed from worker to worker, from a reachable state, weakly fair on effects (`MFairMW`), in
which the collector abandons a round only after it has failed (`AbandonMW`), every frontier
is finite (`DFin`) and, while tracing lasts, the scan of each object is handed off finitely
often (`HFinMH`), tracing reaches the end of marking. -/
theorem mark_endsMH (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {ρ : Nat → SW}
    (hr : RunMH C D nw ρ) (F : MFairMW C D nw ρ) (hA : AbandonMW C nw ρ)
    (hD : DFin (fun m => (ρ m).s)) {n : Nat} (hH : HFinMH nw ρ n) (h : (ρ n).s.cp = .trace) :
    ∃ m, n ≤ m ∧ (ρ m).s.cp = .ended := by
  refine Classical.byContradiction fun hn => ?_
  have htr : ∀ m, n ≤ m → (ρ m).s.cp = .trace := by
    intro m hm
    induction m with
    | zero => have : n = 0 := by omega
              subst this; exact h
    | succ m ih =>
      by_cases hk : n = m + 1
      · subst hk; exact h
      · obtain ⟨_, hs⟩ := hr.2 m
        rcases hs.cases' with hs | ⟨w, w', _, _, _, _, he⟩
        · obtain ⟨s0, s1, _, h1, _, _, _, ⟨k, rfl⟩, he, _⟩ :=
            hs.bstep hfs (InvMW.ofReachMH hf4 hf5 hfs (RunMH.reach hr m))
          have hc := (tr_cp h1 (ih (by omega))).1
          rw [he]
          rcases hc with h' | h'
          · exact h'
          · exact absurd ⟨m + 1, by omega, by rw [he]; exact h'⟩ hn
        · rw [he]; exact ih (by omega)
  have K : MWCtx C D nw ρ n := ⟨hf4, hf5, hfs, hr, hH, F, hA, hD, htr⟩
  obtain ⟨T, hT, hS⟩ := K.settled
  obtain ⟨T6, h6, hns⟩ := K.noslow_ev hT hS
  have hc := fun m (hm : T6 ≤ m) => K.cnt_fixed hT hS h6 hns hm
  have hw : ∀ m, T6 ≤ m → (ρ (m + 1)).cb = (ρ m).cb ∧ (ρ (m + 1)).wc = (ρ m).wc := fun m hm =>
    let ⟨_, hs⟩ := K.stp m; hs.ctr (hc m hm).2
  obtain ⟨T7, h7⟩ := ev_all (P := fun t m => ∀ h, (ρ m).s.pc t h = .idle) C.nt (fun t _ => by
    obtain ⟨A, hA1, hA⟩ := K.idle_ev (T6 := T6) (by omega) hns t false
    obtain ⟨B, hB1, hB⟩ := K.idle_ev (T6 := T6) (by omega) hns t true
    refine ⟨max A B, fun m hm h => ?_⟩
    cases h
    · exact hA m (by omega)
    · exact hB m (by omega))
  obtain ⟨T8, h8, hb⟩ := K.buf_ev (T6 := T6) (by omega) hc
  obtain ⟨T9, h9, hq⟩ := K.q_ev (T8 := T8) (by omega) (fun m hm => hc m (by omega)) hb
  exact K.rounds_false (T := max T7 T9) (by omega) (fun m hm => hc m (by omega))
    (fun m hm => hw m (by omega))
    (fun m hm t h ht => h7 m (by omega) t ht h) (fun m hm => hb m (by omega))
    (fun m hm => (hq m (by omega)).1) (fun m hm => (hq m (by omega)).2)
    (fun m hm => K.uf_empty hT hS (by omega))
    (fun m hm => K.ds_empty hT hS (by omega))

/-- **Marking ends with several tracing workers.** In an infinite run of the system with any
number of tracing workers, each scanning one field at a time, from a reachable state, weakly
fair on effects (`MFairMW`), in which the collector abandons a round only after it has failed
(`AbandonMW`, P22) and every frontier is finite (`DFin`, A14), tracing reaches the end of
marking. -/
theorem mark_endsMW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {ρ : Nat → SW}
    (hr : RunMW C D nw ρ) (F : MFairMW C D nw ρ) (hA : AbandonMW C nw ρ)
    (hD : DFin (fun m => (ρ m).s)) {n : Nat} (h : (ρ n).s.cp = .trace) :
    ∃ m, n ≤ m ∧ (ρ m).s.cp = .ended :=
  mark_endsMH hf4 hf5 hfs hr.toMH F hA hD (RunMW.hfin hf4 hf5 hfs hr n) h

end

end Binman
