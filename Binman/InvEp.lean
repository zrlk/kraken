import Binman.Lemmas

/-! # Invariant group 1: epochs, stages, and who may be inside a load -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-- Epoch and stage bookkeeping. -/
structure EpInv (C : Cfg) (s : St) : Prop where
  seen_le : ∀ t, s.seen t ≤ s.ep
  cseen_le : ∀ c, s.cseen c ≤ s.ep
  seen_ge : ∀ t, t < C.nt → ¬ s.parked t → s.ep ≤ s.seen t + 1
  cseen_ge : ∀ c, c < C.nc → s.ep ≤ s.cseen c + 1
  parity : (s.cp = .h1wait ∨ s.cp = .trace ∨ s.cp = .ended ∨ s.cp = .chosen) ↔ isMark s.ep
  hs : (s.cp = .trace ∨ s.cp = .ended ∨ s.cp = .chosen ∨ s.cp = .copy ∨ s.cp = .done) →
    s.hsDone C
  flipped : (s.cp = .ended ∨ s.cp = .chosen) → ∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i
  st2 : s.rstage = 2 → ∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i
  stage : s.rstage ≠ 0 → s.cp = .trace
  pend : ∀ t h, s.pc t h ≠ .idle → s.runs C t

theorem EpInv.ofInit : EpInv C Binman.init := by
  constructor <;> simp [Binman.init, St.hsDone, isMark]

namespace EpInv

/-- Copy all fields when the step changes none of the fields the group reads. -/
macro "epcopy" I:ident : tactic =>
  `(tactic| exact ⟨(EpInv.seen_le $I :), (EpInv.cseen_le $I :), (EpInv.seen_ge $I :), (EpInv.cseen_ge $I :), (EpInv.parity $I :), (EpInv.hs $I :),
    (EpInv.flipped $I :), (EpInv.st2 $I :), (EpInv.stage $I :), (EpInv.pend $I :)⟩)

theorem spL {s : St} (I : EpInv C s) {t u c : Nat} {A : Nat → Prop} {arg : Nat → Nat}
    (hc : s.ctxOK C t false) (hpu : s.parked u) (hcn : c < C.nc) :
    EpInv C (spSt s t u c A arg) := by
  have hrt := hc.1
  refine ⟨fun v => ?_, (I.cseen_le :), fun v hv hpv => ?_, (I.cseen_ge :), (I.parity :),
    fun h => ?_, fun h v hv => ?_, fun h v hv => ?_, (I.stage :), fun v k hk => ?_⟩
  · show upd s.seen u (s.cseen c) v ≤ s.ep
    unfold upd; split
    · exact I.cseen_le c
    · exact I.seen_le v
  · show s.ep ≤ upd s.seen u (s.cseen c) v + 1
    unfold upd; split
    · exact I.cseen_ge c hcn
    · rename_i hvu; exact I.seen_ge v hv (by simpa [spSt, upd, hvu] using hpv)
  · have hd := I.hs h
    refine ⟨fun v hv hpv => ?_, hd.2⟩
    show upd s.seen u (s.cseen c) v = s.ep
    unfold upd; split
    · exact hd.2 c hcn
    · rename_i hvu; exact hd.1 v hv (by simpa [spSt, upd, hvu] using hpv)
  · have h' : s.cp = .ended ∨ s.cp = .chosen := h
    have hcs : s.cseen c = s.ep := (I.hs (by rcases h' with h' | h' <;> simp [h'])).2 c hcn
    have hst : s.seen t = s.ep := (I.flipped h' t hrt.1).1
    have hf := I.flipped h' v hv
    refine ⟨?_, fun k => ?_⟩
    · show upd s.seen u (s.cseen c) v = s.ep
      unfold upd; split
      · exact hcs
      · exact hf.1
    · show ¬ upd s.deep u (fun i => A i ∧ s.seen t ≠ s.ep) v k
      unfold upd; split
      · exact fun h' => h'.2 hst
      · exact hf.2 k
  · have hcp : s.cp = .trace := I.stage (by have : s.rstage = 2 := h; omega)
    have hst : s.seen t = s.ep := ((I.hs (.inl hcp)).1 t hrt.1 hrt.2.1)
    have hcs : s.cseen c = s.ep := (I.hs (.inl hcp)).2 c hcn
    have hf := I.st2 (show s.rstage = 2 from h) v hv
    refine ⟨?_, fun k => ?_⟩
    · show upd s.seen u (s.cseen c) v = s.ep
      unfold upd; split
      · exact hcs
      · exact hf.1
    · show ¬ upd s.deep u (fun i => A i ∧ s.seen t ≠ s.ep) v k
      unfold upd; split
      · exact fun h' => h'.2 hst
      · exact hf.2 k
  · have hvu : v ≠ u := by
      rintro rfl
      exact hk (by
        by_cases hh : s.pc v k = .idle
        · exact hh
        · exact absurd hpu (I.pend v k hh).2.1)
    have hr := I.pend v k hk
    simpa [St.runs, spSt, upd, hvu] using hr

theorem step (hf5 : D.f5 = true) {s s' : St} {l : Lbl} (I : EpInv C s)
    (hst : Step C D s l s') : EpInv C s' := by
  cases hst with
  | ld t h i f j a e o hc _ _ _ =>
    unfold ldSt; dsimp only
    split
    · epcopy I
    · refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), (I.parity :), (I.hs :), (I.flipped :), (I.st2 :),
        (I.stage :), ?_⟩
      intro u k hu
      by_cases hut : u = t
      · subst hut; exact hc.1
      · have := I.pend u k (by simpa [upd, hut] using hu)
        simpa [St.runs] using this
  | sl t h a f j sr x e o hp =>
    refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), (I.parity :), (I.hs :), (I.flipped :), (I.st2 :),
      (I.stage :), ?_⟩
    intro u k hu
    have ht := I.pend t h (by simp [hp])
    by_cases hut : u = t
    · subst hut; simpa [St.runs, slSt] using ht
    · have := I.pend u k (by simpa [slSt, upd, hut] using hu)
      simpa [St.runs, slSt] using this
  | hl t h a f j sr v w hp =>
    refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), (I.parity :), (I.hs :), (I.flipped :), (I.st2 :),
      (I.stage :), ?_⟩
    intro u k hu
    have ht := I.pend t h (by simp [hp])
    by_cases hut : u = t
    · subst hut; simpa [St.runs, hlSt] using ht
    · have := I.pend u k (by simpa [hlSt, upd, hut] using hu)
      simpa [St.runs, hlSt] using this
  | st => epcopy I
  | mv => epcopy I
  | nul => epcopy I
  | al => epcopy I
  | rc => epcopy I
  | rb => epcopy I
  | frT t i _ _ =>
    refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), (I.parity :), (I.hs :), ?_, ?_, (I.stage :),
      (I.pend :)⟩
    · intro hcp u hu
      have := I.flipped hcp u hu
      refine ⟨this.1, fun k => ?_⟩
      by_cases hut : u = t
      · subst hut
        by_cases hk : k = i
        · subst hk; simp [upd]
        · simp [upd, hk, this.2 k]
      · simp [upd, hut, this.2 k]
    · intro hr u hu
      have := I.st2 hr u hu
      refine ⟨this.1, fun k => ?_⟩
      by_cases hut : u = t
      · subst hut
        by_cases hk : k = i
        · subst hk; simp [upd]
        · simp [upd, hk, this.2 k]
      · simp [upd, hut, this.2 k]
  | frC t i _ _ =>
    refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), (I.parity :), (I.hs :), ?_, ?_, (I.stage :),
      (I.pend :)⟩
    · intro hcp u hu
      have := I.flipped hcp u hu
      refine ⟨this.1, fun k => ?_⟩
      by_cases hut : u = t
      · subst hut
        by_cases hk : k = i
        · subst hk; simp [upd]
        · simp [upd, hk, this.2 k]
      · simp [upd, hut, this.2 k]
    · intro hr u hu
      have := I.st2 hr u hu
      refine ⟨this.1, fun k => ?_⟩
      by_cases hut : u = t
      · subst hut
        by_cases hk : k = i
        · subst hk; simp [upd]
        · simp [upd, hk, this.2 k]
      · simp [upd, hut, this.2 k]
  | ck t Dp ht hnp hcpu hi1 hi2 hlt hnd hsame =>
    have hnhs : ¬ s.hsDone C := fun h => by have := h.1 t ht hnp; omega
    have hcs : ∀ c, (ckSt C s t Dp).cseen c = if c = s.cpu t then s.ep else s.cseen c := by
      intro c
      have := (I.cseen_le (s.cpu t) :)
      simp only [ckSt_cseen, ackSt_cseen]
      by_cases h1 : s.cseen (s.cpu t) < s.ep <;> by_cases h2 : c = s.cpu t <;>
        simp [h1, h2, upd] <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u; have := (I.seen_le u :)
      by_cases h : u = t <;> simp [h, upd, this]
    · intro c; have := (I.cseen_le c :); rw [hcs, ckSt_ep]; (try dsimp only); split <;> omega
    · intro u hu hpu; have h2 := (I.seen_ge u hu :)
      by_cases h : u = t <;> simp_all [upd]
    · intro c hc; have := (I.cseen_ge c hc :); rw [hcs, ckSt_ep]; (try dsimp only); split <;> omega
    · simpa using (I.parity :)
    · intro h; exact absurd ((I.hs :) (by simpa using h)) hnhs
    · intro h; have := (I.flipped :) (by simpa using h) t ht; omega
    · intro h; have := (I.st2 :) (by simpa using h) t ht; omega
    · intro h; simpa using (I.stage :) (by simpa using h)
    · intro u k hu
      have hu' : s.pc u k ≠ .idle := by simpa using hu
      have hr := (I.pend :) u k hu'
      by_cases hut : u = t
      · subst hut; cases k <;> simp_all
      · by_cases hc : s.cpu u = s.cpu t
        · have := hsame u hr.1 hc; cases k <;> simp_all
        · obtain ⟨h1, h2, h3, h4⟩ := hr
          refine ⟨h1, by simpa using h2, by simpa using h3, ?_⟩
          rw [hcs]; simp [hc, hut, upd, h4]
  | cAck c hc hno =>
    have hcs : ∀ c', (ackSt C s c).cseen c' = if c' = c ∧ s.cseen c < s.ep then s.ep
        else s.cseen c' := by
      intro c'; simp only [ackSt_cseen]
      by_cases h1 : s.cseen c < s.ep <;> by_cases h2 : c' = c <;> simp [h1, h2, upd]
    refine ⟨fun u => by simpa using (I.seen_le u :), ?_, fun u hu hp => by
      simpa using (I.seen_ge u hu (by simpa using hp) :), ?_, by simpa using (I.parity :), ?_,
      fun h => by simpa using (I.flipped :) (by simpa using h),
      fun h => by simpa using (I.st2 :) (by simpa using h),
      fun h => by simpa using (I.stage :) (by simpa using h), ?_⟩
    · intro c'; have := (I.cseen_le c' :); rw [hcs, ackSt_ep]; (try dsimp only); split <;> omega
    · intro c' hc'; have := (I.cseen_ge c' hc' :); rw [hcs, ackSt_ep]; (try dsimp only); split <;> omega
    · intro h
      have hd := (I.hs :) (by simpa using h)
      refine ⟨fun u hu hp => by simpa using hd.1 u hu (by simpa using hp), fun c' hc' => ?_⟩
      rw [hcs, ackSt_ep]; (try dsimp only); have := hd.2 c' hc'; split <;> omega
    · intro u k hu
      have hr := (I.pend :) u k (by simpa using hu)
      obtain ⟨h1, h2, h3, h4⟩ := hr
      refine ⟨h1, by simpa using h2, by simpa using h3, ?_⟩
      have hne := hno u h1 h2
      rw [hcs]; simp [hne, h4]
  | pk t hc =>
    refine ⟨(I.seen_le :), (I.cseen_le :), ?_, (I.cseen_ge :), (I.parity :), ?_, (I.flipped :),
      (I.st2 :), (I.stage :), ?_⟩
    · intro u hu hp
      by_cases h : u = t
      · subst h; simp [upd] at hp
      · exact (I.seen_ge u hu (by simpa [upd, h] using hp) :)
    · intro h
      have hd := (I.hs :) h
      exact ⟨fun u hu hp => by
        by_cases hh : u = t
        · subst hh; simp [upd] at hp
        · exact hd.1 u hu (by simpa [upd, hh] using hp), hd.2⟩
    · intro u k hu
      have hr := (I.pend :) u k hu
      by_cases h : u = t
      · subst h; cases k <;> simp_all [St.ctxOK]
      · obtain ⟨h1, h2, h3, h4⟩ := hr
        exact ⟨h1, by simpa [upd, h] using h2, h3, h4⟩
  | pkP t k e o hc _ _ _ =>
    refine ⟨(I.seen_le :), (I.cseen_le :), ?_, (I.cseen_ge :), (I.parity :), ?_, (I.flipped :),
      (I.st2 :), (I.stage :), ?_⟩
    · intro u hu hp
      by_cases h : u = t
      · subst h; simp [pkPSt, upd] at hp
      · exact (I.seen_ge u hu (by simpa [pkPSt, upd, h] using hp) :)
    · intro h
      have hd := (I.hs :) h
      exact ⟨fun u hu hp => by
        by_cases hh : u = t
        · subst hh; simp [pkPSt, upd] at hp
        · exact hd.1 u hu (by simpa [pkPSt, upd, hh] using hp), hd.2⟩
    · intro u k hu
      have hu' : s.pc u k ≠ .idle := hu
      have hr := (I.pend :) u k hu'
      by_cases h : u = t
      · subst h; exfalso; cases k
        · exact hu' hc.2.1
        · exact hu' (hc.2.2 rfl)
      · obtain ⟨h1, h2, h3, h4⟩ := hr
        exact ⟨h1, by simpa [pkPSt, upd, h] using h2, h3, h4⟩
  | wk t w k e o ht hp _ _ _ _ =>
    have hidle : ∀ k, s.pc t k = .idle := fun k => by
      by_cases hk : s.pc t k = .idle
      · exact hk
      · exact absurd hp ((I.pend :) t k hk).2.1
    refine ⟨?_, (I.cseen_le :), ?_, (I.cseen_ge :), (I.parity :), ?_, ?_, ?_, (I.stage :), ?_⟩
    · intro u; have := (I.seen_le u :); by_cases h : u = t <;> simp [wkSt, healToQ, h, upd, this]
    · intro u hu hpu; have := (I.seen_ge u hu hpu :)
      by_cases h : u = t
      · subst h; exact absurd hpu (by simpa [wkSt, healToQ] using hp)
      · simpa [wkSt, healToQ, h, upd] using this
    · intro h
      have hd := (I.hs :) h
      exact ⟨fun u hu hp' => by
        by_cases hh : u = t
        · subst hh; simp [wkSt, healToQ, upd]
        · simpa [wkSt, healToQ, upd, hh] using hd.1 u hu (by simpa [wkSt, healToQ] using hp'),
        hd.2⟩
    · intro h u hu
      have := (I.flipped :) h u hu
      by_cases hh : u = t
      · subst hh; simp [wkSt, healToQ, upd]
      · simpa [wkSt, healToQ, upd, hh] using this
    · intro h u hu
      have := (I.st2 :) h u hu
      by_cases hh : u = t
      · subst hh; simp [wkSt, healToQ, upd]
      · simpa [wkSt, healToQ, upd, hh] using this
    · intro u k hu
      have hu' : s.pc u k ≠ .idle := by simpa [wkSt, healToQ] using hu
      have hr := (I.pend :) u k hu'
      by_cases h : u = t
      · subst h; exact absurd (hidle k) hu'
      · obtain ⟨h1, h2, h3, h4⟩ := hr
        exact ⟨h1, by simpa [wkSt, healToQ] using h2, by simpa [wkSt, healToQ] using h3,
          by simpa [wkSt, healToQ, upd, h] using h4⟩
  | mg t c hc hcn hs hidle =>
    refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), (I.parity :), ?_,
      (I.flipped :), (I.st2 :), (I.stage :), ?_⟩
    · intro h; exact (I.hs :) h
    · intro u k hu
      have hr := (I.pend :) u k hu
      by_cases h : u = t
      · subst h; cases k <;> simp_all [St.ctxOK]
      · obtain ⟨h1, h2, h3, h4⟩ := hr
        exact ⟨h1, h2, by simpa [upd, h] using h3, by simpa [upd, h] using h4⟩
  | scP t ht hp hlt hnd =>
    have hidle : ∀ k, s.pc t k = .idle := fun k => by
      by_cases hk : s.pc t k = .idle
      · exact hk
      · exact absurd hp ((I.pend :) t k hk).2.1
    refine ⟨?_, (I.cseen_le :), ?_, (I.cseen_ge :), (I.parity :), ?_, ?_, ?_, (I.stage :), ?_⟩
    · intro u; have := (I.seen_le u :); by_cases h : u = t <;> simp [healToQ, h, upd, this]
    · intro u hu hpu; have := (I.seen_ge u hu hpu :)
      by_cases h : u = t
      · subst h; exact absurd hpu (by simpa [healToQ] using hp)
      · simpa [healToQ, h, upd] using this
    · intro h
      have hd := (I.hs :) h
      exact ⟨fun u hu hp' => by
        by_cases hh : u = t
        · subst hh; simp [healToQ, upd]
        · simpa [healToQ, upd, hh] using hd.1 u hu (by simpa [healToQ] using hp'), hd.2⟩
    · intro h u hu
      have := (I.flipped :) h u hu
      by_cases hh : u = t
      · subst hh; omega
      · simpa [healToQ, upd, hh] using this
    · intro h u hu
      have := (I.st2 :) h u hu
      by_cases hh : u = t
      · subst hh; omega
      · simpa [healToQ, upd, hh] using this
    · intro u k hu
      have hu' : s.pc u k ≠ .idle := by simpa [healToQ] using hu
      have hr := (I.pend :) u k hu'
      by_cases h : u = t
      · subst h; exact absurd (hidle k) hu'
      · obtain ⟨h1, h2, h3, h4⟩ := hr
        exact ⟨h1, by simpa [healToQ] using h2, by simpa [healToQ] using h3,
          by simpa [healToQ, upd, h] using h4⟩
  | h1 hcp hhs _ =>
    have hnm : ¬ isMark s.ep := fun hm => by
      have := (I.parity :).2 hm; rcases this with h | h | h | h <;> simp_all
    refine ⟨fun u => by have := (I.seen_le u :); simp; omega,
      fun c => by have := (I.cseen_le c :); simp; omega,
      fun u hu hp => by have := hhs.1 u hu hp; simp; omega,
      fun c hc => by have := hhs.2 c hc; simp; omega, ?_, fun h => by simp at h,
      fun h => by simp at h, fun h => by simp at h, fun h => by simp at h, (I.pend :)⟩
    simp only [true_or, true_iff]
    unfold isMark at hnm ⊢; omega
  | h1c hcp hhs =>
    refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), ?_, fun _ => hhs,
      fun h => by simp at h, (I.st2 :), fun _ => rfl, (I.pend :)⟩
    have := (I.parity :); simp_all
  | fl => epcopy I
  | tr x _ _ => unfold trSt; dsimp only; split <;> epcopy I
  | trM => split <;> epcopy I
  | trR => epcopy I
  | sp t u c j A arg hc hu hpu _ hcn _ _ _ =>
    exact spL (s := alSt C D s t j (C.tid u)) (by epcopy I) hc hpu hcn
  | ex t hc _ =>
    refine ⟨(I.seen_le :), (I.cseen_le :), ?_, (I.cseen_ge :), (I.parity :), ?_, (I.flipped :),
      (I.st2 :), (I.stage :), ?_⟩
    · intro u hu hp
      by_cases h : u = t
      · subst h; simp [exSt, upd] at hp
      · exact (I.seen_ge u hu (by simpa [exSt, upd, h] using hp) :)
    · intro h
      have hd := (I.hs :) h
      exact ⟨fun u hu hp => by
        by_cases hh : u = t
        · subst hh; simp [exSt, upd] at hp
        · exact hd.1 u hu (by simpa [exSt, upd, hh] using hp), hd.2⟩
    · intro u k hu
      have hu' : s.pc u k ≠ .idle := hu
      have hr := (I.pend :) u k hu'
      by_cases h : u = t
      · subst h; cases k <;> simp_all [St.ctxOK]
      · obtain ⟨h1, h2, h3, h4⟩ := hr
        exact ⟨h1, by simpa [exSt, upd, h] using h2, h3, h4⟩
  | trC => unfold scC; split <;> epcopy I
  | trE => epcopy I
  | rS hcp _ =>
    exact ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), (I.parity :), (I.hs :),
      (I.flipped :), fun h => by simp at h, fun _ => hcp, (I.pend :)⟩
  | rX =>
    exact ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), (I.parity :), (I.hs :),
      (I.flipped :), fun h => by simp at h, fun h => by simp at h, (I.pend :)⟩
  | rB5 => epcopy I
  | rQ5 _ h1 _ _ hfl =>
    exact ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), (I.parity :), (I.hs :),
      (I.flipped :), fun _ => hfl, fun _ => (I.stage :) (by simp [h1]), (I.pend :)⟩
  | rA5 => epcopy I
  | rE5 _ h2 _ _ _ =>
    have htr : s.cp = .trace := (I.stage :) (by simp [h2])
    refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), ?_,
      fun _ => (I.hs :) (by simp [htr]), fun _ => (I.st2 :) h2, fun h => by simp at h,
      fun h => by simp at h, (I.pend :)⟩
    have := (I.parity :); simp_all
  | rA0 _ h0 => simp [hf5] at h0
  | rB0 _ h0 => simp [hf5] at h0
  | rQ0 h0 => simp [hf5] at h0
  | rE0 h0 => simp [hf5] at h0
  | ch E hcp _ =>
    have h0 : s.rstage = 0 := by
      by_cases h : s.rstage = 0
      · exact h
      · have := (I.stage :) h; simp_all
    refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), ?_,
      fun _ => (I.hs :) (by simp [hcp]), fun _ => (I.flipped :) (by simp [hcp]),
      fun h => by simp [chSt, h0] at h, fun h => by simp [chSt, h0] at h, (I.pend :)⟩
    have := (I.parity :); simp_all [chSt]
  | h3 hcp hhs =>
    have hm : isMark s.ep := (I.parity :).1 (by simp [hcp])
    have h0 : s.rstage = 0 := by
      by_cases h : s.rstage = 0
      · exact h
      · have := (I.stage :) h; simp_all
    refine ⟨fun u => by have := (I.seen_le u :); simp; omega,
      fun c => by have := (I.cseen_le c :); simp; omega,
      fun u hu hp => by have := hhs.1 u hu hp; simp; omega,
      fun c hc => by have := hhs.2 c hc; simp; omega, ?_, fun h => by simp at h,
      fun h => by simp at h, fun h => by simp [h0] at h, fun h => by simp [h0] at h, (I.pend :)⟩
    simp only [reduceCtorEq, false_or, false_iff]
    unfold isMark at hm ⊢; omega
  | h3c hcp hhs =>
    have h0 : s.rstage = 0 := by
      by_cases h : s.rstage = 0
      · exact h
      · have := (I.stage :) h; simp_all
    refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), ?_, fun _ => hhs,
      fun h => by simp at h, fun h => by simp [h0] at h, fun h => by simp [h0] at h, (I.pend :)⟩
    have := (I.parity :); simp_all
  | cpy => epcopy I
  | ins => split <;> epcopy I
  | rd hcp _ _ =>
    have h0 : s.rstage = 0 := by
      by_cases h : s.rstage = 0
      · exact h
      · have := (I.stage :) h; simp_all
    refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), ?_,
      fun _ => (I.hs :) (by simp [hcp]), fun h => by simp at h, fun h => by simp [h0] at h,
      fun h => by simp [h0] at h, (I.pend :)⟩
    have := (I.parity :); simp_all
  | res t c Dp ht hp _ _ hc hidle hdeep =>
    have hti : ∀ k, s.pc t k = .idle := fun k => by
      by_cases hk : s.pc t k = .idle
      · exact hk
      · exact absurd hp ((I.pend :) t k hk).2.1
    dsimp only
    split
    · rename_i hlt
      have hcs : ∀ c', (ckSt C { s with parked := upd s.parked t False, cpu := upd s.cpu t c } t
          Dp).cseen c' = if c' = c then s.ep else s.cseen c' := by
        intro c'
        have := (I.cseen_le c :)
        simp only [ckSt_cseen, ackSt_cseen, upd_same]
        by_cases h1 : s.cseen c < s.ep <;> by_cases h2 : c' = c <;>
          simp [h1, h2, upd] <;> omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u; have := (I.seen_le u :); by_cases h : u = t <;> simp [h, upd, this]
      · intro c'; have := (I.cseen_le c' :); rw [hcs, ckSt_ep]; (try dsimp only); split <;> omega
      · intro u hu hpu; have h2 := (I.seen_ge u hu :)
        by_cases h : u = t <;> simp_all [upd]
      · intro c' hc'; have := (I.cseen_ge c' hc' :); rw [hcs, ckSt_ep]; (try dsimp only); split <;> omega
      · simpa using (I.parity :)
      · intro h
        have hd := (I.hs :) (by simpa using h)
        refine ⟨fun u hu hpu => ?_, fun c' hc' => ?_⟩
        · by_cases hh : u = t
          · subst hh; simp [upd]
          · simpa [upd, hh] using hd.1 u hu (by simpa [upd, hh] using hpu)
        · rw [hcs, ckSt_ep]; (try dsimp only); have := hd.2 c' hc'; split <;> omega
      · intro h; have := (I.flipped :) (by simpa using h) t ht; omega
      · intro h; have := (I.st2 :) (by simpa using h) t ht; omega
      · intro h; simpa using (I.stage :) (by simpa using h)
      · intro u k hu
        have hu' : s.pc u k ≠ .idle := by simpa using hu
        have hr := (I.pend :) u k hu'
        by_cases hut : u = t
        · subst hut; exact absurd (hti k) hu'
        · obtain ⟨h1, h2, h3, h4⟩ := hr
          by_cases hcu : s.cpu u = c
          · have := hidle u h1 hcu; cases k <;> simp_all
          · refine ⟨h1, by simpa [upd, hut] using h2, by simpa [upd, hut] using h3, ?_⟩
            rw [hcs]; simp [hcu, hut, upd, h4]
    · rename_i hge
      have hst : s.seen t = s.ep := by have := (I.seen_le t :); omega
      have hcs : ∀ c', (ackSt C { s with parked := upd s.parked t False, cpu := upd s.cpu t c }
          c).cseen c' = if c' = c ∧ s.cseen c < s.ep then s.ep else s.cseen c' := by
        intro c'; simp only [ackSt_cseen]
        by_cases h1 : s.cseen c < s.ep <;> by_cases h2 : c' = c <;> simp [h1, h2, upd]
      refine ⟨fun u => by simpa using (I.seen_le u :), ?_, ?_, ?_, by simpa using (I.parity :),
        ?_, fun h => by simpa using (I.flipped :) (by simpa using h),
        fun h => by simpa using (I.st2 :) (by simpa using h),
        fun h => by simpa using (I.stage :) (by simpa using h), ?_⟩
      · intro c'; have := (I.cseen_le c' :); rw [hcs, ackSt_ep]; (try dsimp only); split <;> omega
      · intro u hu hpu
        by_cases hh : u = t
        · subst hh; simp [hst]
        · simpa using (I.seen_ge u hu (by simpa [upd, hh] using hpu) :)
      · intro c' hc'; have := (I.cseen_ge c' hc' :); rw [hcs, ackSt_ep]; (try dsimp only); split <;> omega
      · intro h
        have hd := (I.hs :) (by simpa using h)
        refine ⟨fun u hu hpu => ?_, fun c' hc' => ?_⟩
        · by_cases hh : u = t
          · subst hh; simp [hst]
          · simpa using hd.1 u hu (by simpa [upd, hh] using hpu)
        · rw [hcs, ackSt_ep]; (try dsimp only); have := hd.2 c' hc'; split <;> omega
      · intro u k hu
        have hu' : s.pc u k ≠ .idle := by simpa using hu
        have hr := (I.pend :) u k hu'
        by_cases hut : u = t
        · subst hut; exact absurd (hti k) hu'
        · obtain ⟨h1, h2, h3, h4⟩ := hr
          by_cases hcu : s.cpu u = c
          · have := hidle u h1 hcu; cases k <;> simp_all
          · refine ⟨h1, by simpa [upd, hut] using h2, by simpa [upd, hut] using h3, ?_⟩
            rw [hcs]; simp [hcu, hut, upd, h4]

end EpInv

end Binman
