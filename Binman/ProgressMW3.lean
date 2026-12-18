import Binman.ProgressMW2

/-! # Progress with several tracing workers: scans end, the queue empties

A worker's scan ends (`scan_ends`): its scanned fields only grow and there are finitely many,
each heal adds a field not scanned before, and an idle read or an end is weakly fair. Once
the counters stop and the buffers are empty, the queue only shrinks and settles; then no scan
stays open (it would end and dequeue its object), and an object left queued is claimed by an
idle worker (`q_ev`). -/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design} {nw : Nat}

/-! ## What a step does to one worker's scan -/

theorem StepMW.ws_ne {S S' : SW} {l : Lbl} (h : StepMW C D nw S l S') {w x : Nat} (hw : w < nw)
    (hsc : (S.ws w).sc = some x) :
    ((S'.ws w).sc = some x ∧ (∀ f, (S.ws w).sd f → (S'.ws w).sd f)) ∨
    ((S'.ws w).sc = none ∧ ¬ S'.s.q x) := by
  cases h with
  | base => exact .inl ⟨hsc, fun _ h => h⟩
  | wM w0 y _ _ _ _ hid _ =>
    have hne : w ≠ w0 := fun e => by subst e; rw [hsc] at hid; cases hid
    split
    · exact .inl ⟨hsc, fun _ h => h⟩
    · left; dsimp only; rw [upd_ne _ _ hne]; exact ⟨hsc, fun _ h => h⟩
  | wR w0 y f _ _ hs0 =>
    left; dsimp only
    by_cases he : w = w0
    · subst he; rw [upd_same]; rw [hsc] at hs0; cases hs0
      exact ⟨by simp [St.getW, SW.view, St.setW, hsc], fun _ h => by
        simpa [St.getW, SW.view, St.setW] using h⟩
    · rw [upd_ne _ _ he]; exact ⟨hsc, fun _ h => h⟩
  | wC w0 y f v _ _ hs0 _ =>
    left; dsimp only
    by_cases he : w = w0
    · subst he; rw [upd_same]
      refine ⟨by show (scC (S.view w) y f v).sc = some x; rw [scC_sc]; exact hsc, fun g hg => ?_⟩
      show (scC (S.view w) y f v).sd g
      unfold scC; split
      · show upd (S.view w).sd f True g
        by_cases hg' : g = f
        · subst hg'; simp
        · rw [upd_ne _ _ hg']; exact hg
      · show upd (S.view w).sd f True g
        by_cases hg' : g = f
        · subst hg'; simp
        · rw [upd_ne _ _ hg']; exact hg
    · rw [upd_ne _ _ he]; exact ⟨hsc, fun _ h => h⟩
  | wE w0 y _ _ hs0 =>
    dsimp only
    by_cases he : w = w0
    · subst he; right; rw [upd_same]; rw [hsc] at hs0; cases hs0
      exact ⟨rfl, by simp [upd_same]⟩
    · left; rw [upd_ne _ _ he]; exact ⟨hsc, fun _ h => h⟩
  | rSW => exact .inl ⟨hsc, fun _ h => h⟩
  | rE5W => exact .inl ⟨hsc, fun _ h => h⟩

theorem StepMW.ws_cr {S S' : SW} {l : Lbl} (h : StepMW C D nw S l S') (J : InvMW C nw S)
    {w x f : Nat} {v : Ref} (hw : w < nw) (hsc : (S.ws w).sc = some x)
    (hcr : (S.ws w).cr = some (f, v)) (hcr' : (S'.ws w).cr = none) :
    (S'.ws w).sd f ∧ ¬ (S.ws w).sd f ∧ f < C.nf := by
  have hok := ((J.view w hw).scan x hsc).2.2.2.2 f v hcr
  refine ⟨?_, hok.2.1, hok.1⟩
  cases h with
  | base => rw [hcr] at hcr'; cases hcr'
  | wM w0 y _ _ _ _ hid _ =>
    have hne : w ≠ w0 := fun e => by subst e; rw [hsc] at hid; cases hid
    split at hcr'
    · rw [hcr] at hcr'; cases hcr'
    · dsimp only at hcr'; rw [upd_ne _ _ hne] at hcr'; rw [hcr] at hcr'; cases hcr'
  | wR w0 y g _ _ hs0 _ _ hc0 =>
    dsimp only at hcr'
    by_cases he : w = w0
    · subst he; rw [hcr] at hc0; cases hc0
    · rw [upd_ne _ _ he] at hcr'; rw [hcr] at hcr'; cases hcr'
  | wC w0 y g u _ _ hs0 hc0 =>
    dsimp only at hcr' ⊢
    by_cases he : w = w0
    · subst he; rw [upd_same]
      rw [hcr] at hc0; cases hc0
      show (scC (S.view w) y f v).sd f
      unfold scC; split <;> simp
    · rw [upd_ne _ _ he] at hcr'; rw [hcr] at hcr'; cases hcr'
  | wE w0 y _ _ hs0 _ hc0 =>
    by_cases he : w = w0
    · subst he; rw [hcr] at hc0; cases hc0
    · dsimp only at hcr'; rw [upd_ne _ _ he] at hcr'; rw [hcr] at hcr'; cases hcr'
  | rSW => rw [hcr] at hcr'; cases hcr'
  | rE5W => rw [hcr] at hcr'; cases hcr'

/-- With the ghost total unchanged, no counter of the collector or a worker moved. -/
theorem StepMW.ctr {S S' : SW} {l : Lbl} (h : StepMW C D nw S l S')
    (hcc : S'.s.ccnt = S.s.ccnt) : S'.cb = S.cb ∧ S'.wc = S.wc := by
  cases h with
  | base l s' cb' _ _ he => exact ⟨by dsimp only at hcc ⊢; omega, rfl⟩
  | wM => split <;> exact ⟨rfl, rfl⟩
  | wR => exact ⟨rfl, rfl⟩
  | wC w x f v =>
    refine ⟨rfl, ?_⟩
    dsimp only at hcc ⊢
    have hcc' : (scC (S.view w) x f v).ccnt = S.s.ccnt := hcc
    rw [scC_ccnt] at hcc'
    by_cases hc : v.good S.s.ep = false ∧ S.s.fld x f = v
    · have hc' : v.good (S.view w).ep = false ∧ (S.view w).fld x f = v := hc
      simp only [hc', and_self, ↓reduceIte] at hcc'
      have : (S.view w).ccnt = S.s.ccnt := rfl
      omega
    · simp only [hc, ↓reduceIte]
  | wE => exact ⟨rfl, rfl⟩
  | rSW => exact ⟨rfl, rfl⟩
  | rE5W => exact ⟨rfl, rfl⟩

/-- The values read at the round's start change only at the round's start. -/
theorem StepMW.r0w {S S' : SW} {l : Lbl} (h : StepMW C D nw S l S') :
    (S'.cb0 = S.cb0 ∧ S'.wr0 = S.wr0) ∨ (S.s.rstage = 0 ∧ S'.cb0 = S.cb ∧ S'.wr0 = S.wc) := by
  cases h with
  | wM => split <;> exact .inl ⟨rfl, rfl⟩
  | rSW _ h0 => exact .inr ⟨h0, rfl, rfl⟩
  | _ => exact .inl ⟨rfl, rfl⟩

theorem scC_rstage (s : St) (x f : Nat) (v : Ref) : (scC s x f v).rstage = s.rstage := by
  unfold scC; split <;> rfl

/-- At the round's start the collector's and every worker's counter are read. -/
theorem StepMW.r0w' {S S' : SW} {l : Lbl} (h : StepMW C D nw S l S') (h0 : S.s.rstage = 0)
    (h1 : S'.s.rstage = 1) : S'.cb0 = S.cb ∧ S'.wr0 = S.wc := by
  cases h with
  | base _ _ _ _ hP _ => exact absurd ⟨h0, h1⟩ hP.nrs
  | wM => split at h1 <;> simp_all
  | wR => simp_all
  | wC w x f v =>
    exfalso; have : (scC (S.view w) x f v).rstage = 1 := h1
    rw [scC_rstage] at this; simp_all [SW.view, St.setW]
  | wE => simp_all
  | rSW => exact ⟨rfl, rfl⟩
  | rE5W _ h2 => simp_all

/-- A step of the worker system is never a hand-off of a scan. -/
theorem StepMW.not_hand {S S' : SW} {l : Lbl} (h : StepMW C D nw S l S') (J : InvMW C nw S)
    {x : Nat} : ¬ HandOf nw x S S' := by
  rintro ⟨w, w', hw, _, hne, _, hsc, rfl⟩
  have hq : S.s.q x := ((J.view w hw).scan x hsc).2.1
  rcases h.ws_ne hw hsc with ⟨h1, _⟩ | ⟨_, h2⟩
  · rw [hand_ws hne, if_neg hne, if_pos rfl] at h1; simp [WScan.idle] at h1
  · exact h2 hq

/-- What a step with hand-offs does to one worker's scan, if it does not hand that scan off. -/
theorem StepMH.ws_ne {S S' : SW} {l : Lbl} (h : StepMH C D nw S l S') {w x : Nat} (hw : w < nw)
    (hsc : (S.ws w).sc = some x) (hnh : ¬ HandOf nw x S S') :
    ((S'.ws w).sc = some x ∧ (∀ f, (S.ws w).sd f → (S'.ws w).sd f)) ∨
    ((S'.ws w).sc = none ∧ ¬ S'.s.q x) := by
  rcases h.cases' with h | ⟨w0, w1, hw0, hw1, hne, hid, rfl⟩
  · exact h.ws_ne hw hsc
  · left
    rw [hand_ws hne]
    by_cases e1 : w = w1
    · subst e1; rw [hsc] at hid; cases hid
    · rw [if_neg e1]
      by_cases e2 : w = w0
      · subst e2; exact absurd ⟨w, w1, hw0, hw1, hne, hid, hsc, rfl⟩ hnh
      · rw [if_neg e2]; exact ⟨hsc, fun _ h => h⟩

theorem StepMH.ws_cr {S S' : SW} {l : Lbl} (h : StepMH C D nw S l S') (J : InvMW C nw S)
    {w x f : Nat} {v : Ref} (hw : w < nw) (hsc : (S.ws w).sc = some x)
    (hcr : (S.ws w).cr = some (f, v)) (hcr' : (S'.ws w).cr = none)
    (hsc' : (S'.ws w).sc = some x) :
    (S'.ws w).sd f ∧ ¬ (S.ws w).sd f ∧ f < C.nf := by
  rcases h.cases' with h | ⟨w0, w1, _, _, hne, hid, rfl⟩
  · exact h.ws_cr J hw hsc hcr hcr'
  · exfalso
    rw [hand_ws hne] at hcr' hsc'
    by_cases e1 : w = w1
    · subst e1; rw [hsc] at hid; cases hid
    · rw [if_neg e1] at hcr' hsc'
      by_cases e2 : w = w0
      · rw [if_pos e2] at hsc'; simp [WScan.idle] at hsc'
      · rw [if_neg e2, hcr] at hcr'; cases hcr'

theorem StepMH.ctr {S S' : SW} {l : Lbl} (h : StepMH C D nw S l S')
    (hcc : S'.s.ccnt = S.s.ccnt) : S'.cb = S.cb ∧ S'.wc = S.wc := by
  rcases h.cases' with h | ⟨_, _, _, _, _, _, rfl⟩
  · exact h.ctr hcc
  · exact ⟨rfl, rfl⟩

theorem StepMH.r0w {S S' : SW} {l : Lbl} (h : StepMH C D nw S l S') :
    (S'.cb0 = S.cb0 ∧ S'.wr0 = S.wr0) ∨ (S.s.rstage = 0 ∧ S'.cb0 = S.cb ∧ S'.wr0 = S.wc) := by
  rcases h.cases' with h | ⟨_, _, _, _, _, _, rfl⟩
  · exact h.r0w
  · exact .inl ⟨rfl, rfl⟩

theorem StepMH.r0w' {S S' : SW} {l : Lbl} (h : StepMH C D nw S l S') (h0 : S.s.rstage = 0)
    (h1 : S'.s.rstage = 1) : S'.cb0 = S.cb ∧ S'.wr0 = S.wc := by
  rcases h.cases' with h | ⟨w, w', _, _, _, _, rfl⟩
  · exact h.r0w' h0 h1
  · exact absurd (show S.s.rstage = 1 from h1) (by omega)

theorem step_rstage_le {s s' : St} {l : Lbl} (hst : Step C D s l s') (h : s.rstage ≤ 2) :
    s'.rstage ≤ 2 := by
  cases hst <;> (try simp_all [ldSt, slSt, hlSt, alSt, trSt, pkPSt, wkSt, spSt, exSt, scC,
      healToBuf, healToQ, chSt]) <;> (try split) <;> (try simp_all) <;> (try exact h)

theorem rstageMH_le (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (h : ReachMH C D nw S) : S.s.rstage ≤ 2 := by
  induction h with
  | init => simp [initMW, Binman.init]
  | step hR hst ih =>
    rcases hst.cases' with hst | ⟨w, w', _, _, _, _, rfl⟩
    · obtain ⟨s0, s1, _, h1, _, _, _, ⟨k, rfl⟩, he, _⟩ :=
        hst.bstep hfs (InvMW.ofReachMH hf4 hf5 hfs hR)
      have h2 := step_rstage_le h1 ih; rw [he]; exact h2
    · exact ih

theorem rstageMW_le (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S : SW}
    (h : ReachMW C D nw S) : S.s.rstage ≤ 2 :=
  rstageMH_le hf4 hf5 hfs h.toMH

/-- A run of the worker system hands off no scan. -/
theorem RunMW.hfin (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {ρ : Nat → SW}
    (hr : RunMW C D nw ρ) (n : Nat) : HFinMH nw ρ n :=
  fun _ _ => ⟨0, fun m _ =>
    let ⟨_, h⟩ := hr.2 m; h.not_hand (InvMW.ofReach hf4 hf5 hfs (RunMW.reach hr m))⟩

namespace MWCtx

variable {ρ : Nat → SW} {n : Nat} (K : MWCtx C D nw ρ n)
include K

theorem ws_ne (m : Nat) {w x : Nat} (hw : w < nw) (hsc : ((ρ m).ws w).sc = some x)
    (hnh : ¬ HandOf nw x (ρ m) (ρ (m + 1))) :
    (((ρ (m + 1)).ws w).sc = some x ∧ (∀ f, ((ρ m).ws w).sd f → ((ρ (m + 1)).ws w).sd f)) ∨
    (((ρ (m + 1)).ws w).sc = none ∧ ¬ (ρ (m + 1)).s.q x) :=
  let ⟨_, h⟩ := K.stp m; h.ws_ne hw hsc hnh

/-- **A worker's scan ends**, if it is not handed off from `m` on. -/
theorem scan_ends {w x m : Nat} (hw : w < nw) (hsc : ((ρ m).ws w).sc = some x)
    (hnh : ∀ k, m ≤ k → ¬ HandOf nw x (ρ k) (ρ (k + 1))) :
    ∃ k, m ≤ k ∧ ((ρ k).ws w).sc ≠ some x := by
  refine Classical.byContradiction fun hn => ?_
  have hall : ∀ k, m ≤ k → ((ρ k).ws w).sc = some x := fun k hk =>
    Classical.byContradiction fun h => hn ⟨k, hk, h⟩
  have mono : ∀ k, m ≤ k → ∀ f, ((ρ k).ws w).sd f → ((ρ (k + 1)).ws w).sd f := by
    intro k hk f hf
    rcases K.ws_ne k hw (hall k hk) (hnh k hk) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h f hf
    · rw [hall (k + 1) (by omega)] at h; cases h
  obtain ⟨n0, hn0, hb0, hset⟩ := stab_from (S := fun k f => ¬ ((ρ k).ws w).sd f) (b := m)
    (fun k hk f h h' => h (mono k hk f h')) (List.range C.nf) m
  -- after `n0` no read is in flight
  have crn : ∀ k, n0 ≤ k → ((ρ k).ws w).cr = none := by
    intro k hk
    refine Classical.byContradiction fun hc => ?_
    obtain ⟨j, hj, hpj, hqj⟩ := wf_leave (P := fun k => ((ρ k).ws w).cr ≠ none)
      (fun hev T' => let ⟨k, hk, h⟩ := K.fair.wC w hw hev T'; ⟨k, hk, fun h' => h' h⟩) hc
    obtain ⟨⟨f, v⟩, hfv⟩ : ∃ p, ((ρ j).ws w).cr = some p := by
      cases h : ((ρ j).ws w).cr with
      | none => exact absurd h hpj
      | some p => exact ⟨p, rfl⟩
    have hq : ((ρ (j + 1)).ws w).cr = none := by
      simp only [ne_eq, not_not] at hqj; exact hqj
    obtain ⟨_, h⟩ := K.stp j
    obtain ⟨h1, h2, h3⟩ := h.ws_cr (K.J j) hw (hall j (by omega)) hfv hq (hall (j + 1) (by omega))
    have := (hset (j + 1) (by omega) f (List.mem_range.2 h3)).1
    have := (hset j (by omega) f (List.mem_range.2 h3)).1 h2
    exact ((hset (j + 1) (by omega) f (List.mem_range.2 h3)).2 this) h1
  by_cases hf : ∃ f, f < C.nf ∧ ¬ ((ρ n0).ws w).sd f
  · obtain ⟨f, hf1, hf2⟩ := hf
    obtain ⟨k, hk, hr⟩ := wf_ev (K.fair.wR w x hw) (T := n0) (fun k hk =>
      ⟨hall k (by omega), crn k hk, f, hf1, (hset k hk f (List.mem_range.2 hf1)).2 hf2⟩)
    exact hr (crn (k + 1) (by omega))
  · have hsd : ∀ k, n0 ≤ k → ∀ f, f < C.nf → ((ρ k).ws w).sd f := by
      intro k hk f hf1
      refine Classical.byContradiction fun h => hf ⟨f, hf1, ?_⟩
      exact (hset k hk f (List.mem_range.2 hf1)).1 h
    obtain ⟨k, hk, he⟩ := wf_ev (K.fair.wE w x hw) (T := n0) (fun k hk =>
      ⟨hall k (by omega), crn k hk, hsd k hk⟩)
    rw [hall (k + 1) (by omega)] at he; cases he

/-- **The queue empties**, once the counters stop and the buffers are empty; then every worker
is idle. -/
theorem q_ev {T8 : Nat} (h8 : n ≤ T8)
    (hc : ∀ m, T8 ≤ m → (ρ (m + 1)).s.cnt = (ρ m).s.cnt ∧ (ρ (m + 1)).s.ccnt = (ρ m).s.ccnt)
    (hb : ∀ m, T8 ≤ m → ∀ c x, c < C.nc → ¬ (ρ m).s.buf c x) :
    ∃ T9, T8 ≤ T9 ∧ ∀ m, T9 ≤ m → (∀ x, ¬ (ρ m).s.q x) ∧ ∀ w, w < nw → ((ρ m).ws w).sc = none := by
  have keep : ∀ m, T8 ≤ m → ∀ x, ¬ (ρ m).s.q x → ¬ (ρ (m + 1)).s.q x := by
    intro m hm x hn hq
    rcases K.qS (show n ≤ m by omega) hq hn with ⟨c, hcn, hbc⟩ | hcc
    · exact hb m hm c x hcn hbc
    · exact hcc (hc m hm).2
  have anti : ∀ m, T8 ≤ m → ∀ x, (ρ (m + 1)).s.q x → (ρ m).s.q x := fun m hm x h =>
    Classical.byContradiction fun hn => keep m hm x hn h
  obtain ⟨N, hN⟩ := liveMH_bnd K.f4 K.f5 K.fs (K.reach T8)
  have hqN : ∀ m, T8 ≤ m → ∀ x, (ρ m).s.q x → x < N := by
    intro m hm x hq
    have hqT := anti_from (S := fun m x => (ρ m).s.q x) (b := T8) anti (Nat.le_refl _) hm hq
    exact Classical.byContradiction fun hx =>
      hN x (by omega) ((K.inv T8).r.live x (Rch.ofEntry (.inl hqT)))
  obtain ⟨T9, hT9, hb9, hset⟩ := stab_from (S := fun m x => (ρ m).s.q x) (b := T8) anti
    (List.range N) T8
  have qeq : ∀ m, T9 ≤ m → ∀ x, ((ρ m).s.q x ↔ (ρ T9).s.q x) := by
    intro m hm x
    by_cases hx : x < N
    · exact hset m hm x (List.mem_range.2 hx)
    · exact ⟨fun h => absurd (hqN m (by omega) x h) hx, fun h => absurd (hqN T9 (by omega) x h) hx⟩
  -- only objects below `N` stay queued, and each is handed off finitely often
  obtain ⟨H, hH⟩ := ev_all (P := fun x m => ¬ HandOf nw x (ρ m) (ρ (m + 1))) N
    (fun x _ => K.hfin K.tr x)
  have idle : ∀ m, max T9 H ≤ m → ∀ w, w < nw → ((ρ m).ws w).sc = none := by
    intro m hm w hw
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨x, hx⟩ : ∃ x, ((ρ m).ws w).sc = some x := by
      cases h : ((ρ m).ws w).sc with
      | none => exact absurd h hne
      | some x => exact ⟨x, rfl⟩
    have hqm : (ρ m).s.q x := ((K.J m).view w hw |>.scan x hx).2.1
    have hxN := hqN m (by omega) x hqm
    obtain ⟨k, hk, hk'⟩ := K.scan_ends hw hx (fun k hk => hH k (by omega) x hxN)
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ := first_change (P := fun k => ((ρ k).ws w).sc = some x) hx hk' hk
    rcases K.ws_ne j hw hj3 (hH j (by omega) x hxN) with ⟨h, _⟩ | ⟨_, hq⟩
    · exact hj4 h
    · exact hq ((qeq (j + 1) (by omega) x).2 ((qeq m (by omega) x).1 hqm))
  refine ⟨max T9 H, by omega, fun m hm => ⟨fun x hx => ?_, idle m hm⟩⟩
  have hxT := (qeq m (by omega) x).1 hx
  obtain ⟨k, hk, hr⟩ := wf_ev (K.fair.wM x) (T := max T9 H) (fun k hk =>
    ⟨K.tr k (by omega), (qeq k (by omega) x).2 hxT, idle k hk⟩)
  rcases hr with hq | ⟨w, hw, hs⟩
  · exact hq ((qeq (k + 1) (by omega) x).2 hxT)
  · rw [idle (k + 1) (by omega) w hw] at hs; cases hs

end MWCtx

end

end Binman
