import Binman.VarDP

/-!
# Variant (d+): simulation into the base model, T1 to T6, the pin bound

Proved for designs with fixes F4 and F5.
-/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-- The collector's copy (the effect of the base step `cpy`). -/
def cpyS (s : St) (x b : Nat) : St :=
  { s with live := upd s.live b True, fld := upd s.fld b (s.fld x),
           oid := upd s.oid b (s.oid x), mark := upd s.mark b True,
           cop := upd s.cop x (some b) }

/-- The collector's copy followed by its winning install is the (d+) install. -/
theorem cpy_ins_eq {s : St} {x b : Nat} (hco : s.cop x = none) :
    ({ cpyS s x b with rs := upd (cpyS s x b).rs x (.moved b),
                       cop := upd (cpyS s x b).cop x none } : St) = insP s x b (s.fld x) := by
  have : upd (upd s.cop x (some b)) x none = s.cop := by
    funext y; by_cases hy : y = x
    · subst hy; simp [hco]
    · simp [upd, hy]
  simp only [cpyS, insP, this]

/-- A winning install is reachable in the base model: it is the collector's copy and install. -/
theorem reach_insP {s : St} {x b : Nat} (hR : Reach C D s) (hcp : s.cp = .copy)
    (hev : s.ev (C.reg x)) (hm : s.mark x) (hu : s.rs x = .untouched) (hco : s.cop x = none)
    (hav : s.avail C b) (ht : ∀ u, C.tid u ≠ b) : Reach C D (insP s x b (s.fld x)) := by
  have h1 : Step C D s { co := fun y => y = x } (cpyS s x b) :=
    Step.cpy (C := C) (D := D) s x b hcp hev hm hu hco hav ht
  have h2 := Step.ins (C := C) (D := D) (cpyS s x b) x b (by simp [cpyS])
  rw [ite_eq_left (show (cpyS s x b).rs x = .untouched from hu)] at h2
  rw [← cpy_ins_eq hco]
  exact .step (.step hR h1) h2

theorem JP.init : JP C (⟨init, fun _ => none⟩ : SP) := by
  constructor <;> simp [Binman.init]

/-- Preservation by a base step. -/
theorem JP.base (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} {l : Lbl} {s' : St}
    (hR : Reach C D S.s) (J : JP C S) (hst : Step C D S.s l s') (hco : s'.cop = S.s.cop)
    (hfr : ∀ k p, S.pd k = some p → ¬ s'.live p.b)
    (hpc : ∀ t p, S.pd (.inl t) = some p → s'.pc t false = S.s.pc t false)
    (hrd : S.s.cp = .copy → s'.cp ≠ .copy → ∀ w, S.pd (.inr w) = none) :
    JP C (⟨s', S.pd⟩ : SP) := by
  obtain ⟨E, I⟩ := Inv.ofReach hf4 hf5 hR
  -- a pending copy rules out choose
  have nend : ∀ k p, S.pd k = some p → S.s.cp ≠ .ended := fun k p h => (J.phase k p h).1
  have evs : ∀ k p, S.pd k = some p → s'.ev = S.s.ev := fun k p h =>
    (step_ev hst).resolve_right (nend k p h)
  constructor
  · intro x; rw [hco]; exact J.cop0 x
  · intro k p h
    obtain ⟨h1, h2, h3⟩ := J.bfree k p h
    exact ⟨hfr k p h, by rw [evs k p h]; exact h2, h3⟩
  · intro k p k' p' h h' hb; exact J.buniq k p k' p' h h' hb
  · intro k p h; exact step_live_keep hst hco (nend k p h) (J.xlive k p h)
  · intro k p h hu'
    have hu := (step_rs_untouched hst hu').resolve_right (nend k p h)
    obtain ⟨hcp, hev, hm, hsn⟩ := J.xun k p h hu
    refine ⟨?_, by rw [evs k p h]; exact hev, (step_mark hst hm).resolve_right (by rw [hcp]; simp),
      by rw [frozen hf4 hf5 hR hst hcp hev hm hu]; exact hsn⟩
    rcases step_cp hst with h' | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h2, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
        ⟨_, _, hrs, hx⟩
    · rw [h']; exact hcp
    all_goals first
      | (rw [hcp] at h'; cases h')
      | (have := E.stage (by omega); rw [hcp] at this; cases this)
      | exact absurd hu (hx p.x hev hm)
  · intro k p h
    obtain ⟨p1, p2, p3⟩ := J.phase k p h
    rcases step_cp hst with h' | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', h2, hra⟩ | ⟨h', h''⟩ | ⟨h', h''⟩ |
        ⟨h', _⟩ | ⟨h', _⟩
    · rw [h']; exact ⟨p1, p2, p3⟩
    · rw [h']; simp
    · rw [h']; simp
    · exfalso
      rcases hra with hf | hra
      · rw [hf5] at hf; cases hf
      · cases k with
        | inl t =>
          obtain ⟨⟨a, f, j, sr, e, o, hp⟩, hr⟩ := J.thr t p h
          have hrun := E.pend t false (by rw [hp]; simp)
          exact hr h2 (hra t hrun.1)
        | inr w =>
          have := E.stage (by omega); rw [J.wrk w p h] at this; cases this
    · exact absurd h'' p1
    · exact absurd h'' p2
    · rw [h']; simp
    · rw [h']; simp
  · intro t p h
    obtain ⟨⟨a, f, j, sr, e, o, hp⟩, hr⟩ := J.thr t p h
    refine ⟨⟨a, f, j, sr, e, o, by rw [hpc t p h]; exact hp⟩, fun h2 hrk => ?_⟩
    have hrun := E.pend t false (by rw [hp]; simp)
    rcases step_rack hst hrk with hk | hk | hk
    · rcases step_rstage2 hst h2 with h2' | h1'
      · exact hr h2' hk
      · exact (I.r1 h1').1 t hk
    · exact hrun.2.1 hk
    · rw [hp] at hk; cases hk.1
  · intro w p h
    have hc := J.wrk w p h
    apply Classical.byContradiction; intro hn
    have := hrd hc hn w; rw [h] at this; cases this

/-- Preservation by a copy start (thread or worker). -/
theorem JP.cp (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (hR : Reach C D S.s) (J : JP C S)
    (k : Cid) (x b : Nat) (hk : S.pd k = none) (hcp : S.s.cp = .copy) (hev : S.s.ev (C.reg x))
    (hm : S.s.mark x) (hu : S.s.rs x = .untouched) (hfb : S.fresh C b)
    (hth : ∀ t, k = .inl t → ∃ a f j sr e o, S.s.pc t false = .slow a f j sr (.ptr x e o)) :
    JP C (⟨S.s, upd S.pd k (some ⟨x, b, S.s.fld x⟩)⟩ : SP) := by
  obtain ⟨E, I⟩ := Inv.ofReach hf4 hf5 hR
  have hxl : S.s.live x := (I.markL x hm).resolve_right (fun h => h.2 hev)
  have hr0 : S.s.rstage = 0 := by
    apply Classical.byContradiction; intro h; have := E.stage h; rw [hcp] at this; cases this
  have get : ∀ k' p', upd S.pd k (some ⟨x, b, S.s.fld x⟩) k' = some p' →
      (k' = k ∧ p' = ⟨x, b, S.s.fld x⟩) ∨ (k' ≠ k ∧ S.pd k' = some p') := by
    intro k' p' h
    by_cases hk' : k' = k
    · subst hk'; simp at h; exact .inl ⟨rfl, h.symm⟩
    · rw [upd_ne _ _ hk'] at h; exact .inr ⟨hk', h⟩
  constructor
  · exact J.cop0
  · intro k' p' h
    rcases get k' p' h with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact ⟨hfb.1.1, hfb.1.2, hfb.2.1⟩
    · exact J.bfree k' p' h
  · intro k1 p1 k2 p2 h1 h2 hb
    rcases get k1 p1 h1 with ⟨e1, rfl⟩ | ⟨n1, h1⟩ <;> rcases get k2 p2 h2 with ⟨e2, rfl⟩ | ⟨n2, h2⟩
    · rw [e1, e2]
    · exact absurd ⟨k2, p2, h2, hb⟩ hfb.2.2
    · exact absurd ⟨k1, p1, h1, hb.symm⟩ hfb.2.2
    · exact J.buniq k1 p1 k2 p2 h1 h2 hb
  · intro k' p' h
    rcases get k' p' h with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact hxl
    · exact J.xlive k' p' h
  · intro k' p' h hu'
    rcases get k' p' h with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact ⟨hcp, hev, hm, rfl⟩
    · exact J.xun k' p' h hu'
  · intro k' p' h
    rcases get k' p' h with ⟨_, rfl⟩ | ⟨_, h⟩
    · rw [hcp]; simp
    · exact J.phase k' p' h
  · intro t p' h
    rcases get (.inl t) p' h with ⟨e, rfl⟩ | ⟨_, h⟩
    · exact ⟨hth t e.symm, fun h2 => absurd (hr0.symm.trans h2) (by decide)⟩
    · exact J.thr t p' h
  · intro w p' h
    rcases get (.inr w) p' h with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact hcp
    · exact J.wrk w p' h

/-- Preservation by an install. -/
theorem JP.ins {S : SP} (J : JP C S) (k : Cid) (p : Pend) (hk : S.pd k = some p) :
    JP C (if S.s.rs p.x = .untouched then (⟨insP S.s p.x p.b p.sn, upd S.pd k none⟩ : SP)
          else ⟨S.s, upd S.pd k none⟩) := by
  have get : ∀ k' p', upd S.pd k none k' = some p' → k' ≠ k ∧ S.pd k' = some p' := by
    intro k' p' h
    by_cases hk' : k' = k
    · subst hk'; simp at h
    · rw [upd_ne _ _ hk'] at h; exact ⟨hk', h⟩
  split
  · rename_i hu
    have hbne : ∀ k' p', k' ≠ k → S.pd k' = some p' → p'.b ≠ p.b := fun k' p' hn h hb =>
      hn (J.buniq k p k' p' hk h hb)
    have hbl : ¬ S.s.live p.b := (J.bfree k p hk).1
    constructor
    · exact J.cop0
    · intro k' p' h
      obtain ⟨hn, h⟩ := get k' p' h
      obtain ⟨h1, h2, h3⟩ := J.bfree k' p' h
      exact ⟨by simp [insP, upd, hbne k' p' hn h, h1], h2, h3⟩
    · intro k1 p1 k2 p2 h1 h2 hb
      exact J.buniq k1 p1 k2 p2 (get k1 p1 h1).2 (get k2 p2 h2).2 hb
    · intro k' p' h
      have := J.xlive k' p' (get k' p' h).2
      simp only [insP, upd]; split <;> simp_all
    · intro k' p' h hu'
      obtain ⟨hn, h⟩ := get k' p' h
      have hx : p'.x ≠ p.x := by
        intro he; simp [insP, he] at hu'
      have hu0 : S.s.rs p'.x = .untouched := by simpa [insP, upd_ne _ _ hx] using hu'
      obtain ⟨hcp, hev, hm, hsn⟩ := J.xun k' p' h hu0
      have hxb : p'.x ≠ p.b := fun he => hbl (he ▸ J.xlive k' p' h)
      refine ⟨hcp, hev, by simp [insP, upd, hm], ?_⟩
      simp only [insP, upd_ne _ _ hxb]; exact hsn
    · intro k' p' h; exact J.phase k' p' (get k' p' h).2
    · intro t p' h; exact J.thr t p' (get _ p' h).2
    · intro w p' h; exact J.wrk w p' (get _ p' h).2
  · constructor
    · exact J.cop0
    · intro k' p' h; exact J.bfree k' p' (get k' p' h).2
    · intro k1 p1 k2 p2 h1 h2 hb
      exact J.buniq k1 p1 k2 p2 (get k1 p1 h1).2 (get k2 p2 h2).2 hb
    · intro k' p' h; exact J.xlive k' p' (get k' p' h).2
    · intro k' p' h hu'; exact J.xun k' p' (get k' p' h).2 hu'
    · intro k' p' h; exact J.phase k' p' (get k' p' h).2
    · intro t p' h; exact J.thr t p' (get _ p' h).2
    · intro w p' h; exact J.wrk w p' (get _ p' h).2

/-- **Simulation**: every reachable state of (d+), with its copies in flight dropped, is a
reachable state of the base model, and the copies in flight satisfy `JP`. -/
theorem ReachP.sim (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (h : ReachP C D S) :
    Reach C D S.s ∧ JP C S := by
  induction h with
  | init => exact ⟨.init, JP.init⟩
  | step _ hst ih =>
    obtain ⟨hR, J⟩ := ih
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

theorem ReachP.reach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (h : ReachP C D S) :
    Reach C D S.s := (h.sim hf4 hf5).1

end Binman
