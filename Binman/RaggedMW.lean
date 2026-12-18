import Binman.ThmMW
import Binman.Ragged

/-! # Several tracing workers: ragged counter reads

`rSW` reads the collector's counter and every worker counter in one step, and `rE5W` compares
them in one step. The runtime reads them one at a time. As in `Ragged.lean` for the per-CPU
counters, the ragged reading is enough: if, after the wave, each CPU's counter and each worker
counter is found unchanged at some moment of its own, and the collector's own counter is
unchanged at the end, then at the end everything reachable is marked, no context is between a
load and its push, and every grey entry is marked.

The argument: the counters only grow and the values read at the round's start stay fixed, so
at the first state `S0` every per-worker counter and the collector's counter are at most their
start values; their sum is the ghost total, which is at least its start value (`rmono`), so
the total did not move at `S0`; T4 applies there, and the clean state is stable at stage 2. -/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design} {nw : Nat}

/-- A run segment of the system with workers along which the final round stays at stage 2. -/
inductive SegMW2 (C : Cfg) (D : Design) (nw : Nat) : SW → SW → Prop
  | refl (S : SW) : SegMW2 C D nw S S
  | step {S S1 S2 : SW} {l : Lbl} : SegMW2 C D nw S S1 → StepMW C D nw S1 l S2 → S2.s.rstage = 2 →
      SegMW2 C D nw S S2

/-- What a step at stage 2 that stays at stage 2 does to the counters. -/
def RoundMonoMW (S S' : SW) : Prop :=
  RoundMono S.s S'.s ∧ S.cb ≤ S'.cb ∧ S'.cb0 = S.cb0 ∧ (∀ w, S.wc w ≤ S'.wc w) ∧ S'.wr0 = S.wr0

theorem RoundMonoMW.refl (S : SW) : RoundMonoMW S S :=
  ⟨RoundMono.refl _, Nat.le_refl _, rfl, fun _ => Nat.le_refl _, rfl⟩

theorem RoundMonoMW.trans {S1 S2 S3 : SW} (h1 : RoundMonoMW S1 S2) (h2 : RoundMonoMW S2 S3) :
    RoundMonoMW S1 S3 :=
  ⟨h1.1.trans h2.1, Nat.le_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    fun w => Nat.le_trans (h1.2.2.2.1 w) (h2.2.2.2.1 w), h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem stepMW_mono {S S' : SW} {l : Lbl} (h2 : S.s.rstage = 2) (hst : StepMW C D nw S l S')
    (h2' : S'.s.rstage = 2) : RoundMonoMW S S' := by
  cases hst with
  | base l s' cb' hb _ hcc =>
    have m := step_mono h2 hb h2'
    exact ⟨m, by have := m.2.1; dsimp only; omega, rfl, fun _ => Nat.le_refl _, rfl⟩
  | wM w x =>
    split
    · exact ⟨RoundMono.refl S.s, Nat.le_refl _, rfl, fun _ => Nat.le_refl _, rfl⟩
    · exact RoundMonoMW.refl _
  | wR => exact RoundMonoMW.refl _
  | wC w x f v =>
    refine ⟨⟨fun _ => ?_, ?_, ?_, ?_, fun _ h => ?_⟩, Nat.le_refl _, rfl, fun d => ?_, rfl⟩
    · show S.s.cnt _ ≤ (scC (S.view w) x f v).cnt _
      unfold scC; split <;> exact Nat.le_refl _
    · show S.s.ccnt ≤ (scC (S.view w) x f v).ccnt
      rw [scC_ccnt]; split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
    · show (scC (S.view w) x f v).r0 = S.s.r0
      unfold scC; split <;> rfl
    · exact scC_rc0 _ _ _ _
    · show (scC (S.view w) x f v).rack _
      unfold scC; split <;> exact h
    · dsimp only; split
      · exact le_upd_succ _ _ _
      · exact Nat.le_refl _
  | wE => exact ⟨RoundMono.refl S.s, Nat.le_refl _, rfl, fun _ => Nat.le_refl _, rfl⟩
  | rSW _ h0 => rw [h2] at h0; cases h0
  | rE5W => cases h2'

theorem SegMW2.rstage {S0 S1 : SW} (h : SegMW2 C D nw S0 S1) (h2 : S0.s.rstage = 2) :
    S1.s.rstage = 2 := by
  cases h with
  | refl => exact h2
  | step _ _ h' => exact h'

theorem SegMW2.mono {S0 S1 : SW} (h : SegMW2 C D nw S0 S1) (h2 : S0.s.rstage = 2) :
    RoundMonoMW S0 S1 := by
  induction h with
  | refl => exact RoundMonoMW.refl _
  | step hs hst h2' ih => exact ih.trans (stepMW_mono (hs.rstage h2) hst h2')

theorem SegMW2.reach {S0 S1 : SW} (h : SegMW2 C D nw S0 S1) (hR : ReachMW C D nw S0) :
    ReachMW C D nw S1 := by
  induction h with
  | refl => exact hR
  | step _ hst _ ih => exact .step ih hst

/-- An open scan contradicts "every grey entry is marked": its object is queued and unmarked. -/
theorem InvMW.no_scan_of_clean {S : SW} (J : InvMW C nw S) (hent : entMarked C S.s) {w x : Nat}
    (hw : w < nw) (hsc : (S.ws w).sc = some x) : False :=
  ((J.view w hw).scan x hsc).2.2.1 (hent x (.inl ((J.view w hw).scan x hsc).2.1))

theorem clean_stepMW (hf5 : D.f5 = true) {S S' : SW} {l : Lbl} (J : InvMW C nw S) (h2 : S.s.rstage = 2)
    (hent : entMarked C S.s) (hns : noSlow S.s) (hst : StepMW C D nw S l S')
    (h2' : S'.s.rstage = 2) : entMarked C S'.s ∧ noSlow S'.s := by
  cases hst with
  | base l s' cb' hb _ _ => exact clean_step_inv hf5 J.inv J.scan h2 hent hns hb h2'
  | wM w x =>
    split
    · refine clean_of (s := S.s) (fun y hy => ?_) (fun _ h => h) rfl hent hns
      rcases hy with hq | hb
      · have hq' : upd S.s.q x False y := hq
        by_cases hyx : y = x
        · subst hyx; simp [upd_same] at hq'
        · exact .inl (by rwa [upd_ne _ _ hyx] at hq')
      · exact .inr hb
    · exact ⟨hent, hns⟩
  | wR => exact ⟨hent, hns⟩
  | wC w x f v hw _ hsc => exact (J.no_scan_of_clean hent hw hsc).elim
  | wE w x hw _ hsc => exact (J.no_scan_of_clean hent hw hsc).elim
  | rSW _ h0 => rw [h2] at h0; cases h0
  | rE5W => cases h2'

theorem SegMW2.clean (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S0 S1 : SW}
    (h : SegMW2 C D nw S0 S1) (hR : ReachMW C D nw S0) (h2 : S0.s.rstage = 2)
    (hc : entMarked C S0.s ∧ noSlow S0.s) : entMarked C S1.s ∧ noSlow S1.s := by
  induction h with
  | refl => exact hc
  | step hs hst h2' ih =>
    exact clean_stepMW hf5 (InvMW.ofReach hf4 hf5 hfs (hs.reach hR)) (hs.rstage h2) ih.1 ih.2 hst h2'

/-- **Ragged counter reads with several workers.** Let `S0` be a state of the final round at
stage 2 after the wave. Suppose each CPU `c`'s counter is read at a state `u c` of its own and
each worker `w`'s counter at a state `v w` of its own, each reached from `S0` with the round
still at stage 2, and each found equal to its value at the round's start; and that the
collector's own counter is unchanged at `S1`, reached from `S0` likewise. Then at `S1`
everything reachable is marked, no context is between a load and its push, and every grey
entry is marked. No order among the reads is assumed. -/
theorem raggedMW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = true) {S0 S1 : SW}
    (hR : ReachMW C D nw S0) (h2 : S0.s.rstage = 2) (hra : ∀ t, t < C.nt → S0.s.rack t)
    (hs : SegMW2 C D nw S0 S1)
    (u : Nat → SW) (hu : ∀ c, c < C.nc → SegMW2 C D nw S0 (u c))
    (hcnt : ∀ c, c < C.nc → (u c).s.cnt c = (u c).s.r0 c)
    (v : Nat → SW) (hv : ∀ w, w < nw → SegMW2 C D nw S0 (v w))
    (hwc : ∀ w, w < nw → (v w).wc w = (v w).wr0 w) (hcb : S1.cb = S1.cb0) :
    (∀ x, Rch C S1.s x → S1.s.mark x) ∧ noSlow S1.s ∧ entMarked C S1.s := by
  have J0 := InvMW.ofReach hf4 hf5 hfs hR
  have hrm := J0.inv.r.rmono (by omega)
  have hc0 : ∀ c, c < C.nc → S0.s.cnt c = S0.s.r0 c := by
    intro c hc
    have m := ((hu c hc).mono h2).1
    have h1 := m.1 c
    rw [hcnt c hc, m.2.2.1] at h1
    have h3 := hrm.1 c
    omega
  have hwle : ∀ w, w < nw → S0.wc w ≤ S0.wr0 w := by
    intro w hw
    have m := (hv w hw).mono h2
    have h1 := m.2.2.2.1 w
    rw [hwc w hw, m.2.2.2.2] at h1
    exact h1
  have hcble : S0.cb ≤ S0.cb0 := by
    have m := hs.mono h2
    have h1 := m.2.1
    rw [hcb, m.2.2.1] at h1
    exact h1
  have hsum : ∀ n, n ≤ nw → sumTo S0.wc n ≤ sumTo S0.wr0 n := by
    intro n
    induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih =>
      intro hn; simp only [sumTo]
      have := ih (by omega); have := hwle n (by omega); omega
  have hcc0 : S0.s.ccnt = S0.s.rc0 := by
    have h1 := J0.cc; have h2' := J0.rc; have h3 := hrm.2; have h4 := hsum nw (Nat.le_refl _)
    omega
  obtain ⟨_, hns0, hent0⟩ := T4_inv J0.inv h2 hra hc0 hcc0
  have hcl := SegMW2.clean hf4 hf5 hfs hs hR h2 ⟨hent0, hns0⟩
  have J1 := InvMW.ofReach hf4 hf5 hfs (hs.reach hR)
  have h21 := hs.rstage h2
  obtain ⟨E, I⟩ := J1.inv
  have htr : S1.s.cp = .trace := E.stage (by omega)
  exact ⟨I.rch_marked (E.parity.1 (.inr (.inl htr))) hcl.1 hcl.2 (E.st2 h21) (E.hs (.inl htr)).2,
    hcl.2, hcl.1⟩

end

end Binman
