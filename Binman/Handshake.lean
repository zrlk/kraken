import Binman.Progress

/-!
# Progress: the handshakes end under fairness and the priority rule

From H1 (and H3), every thread and CPU is flipped and the collector moves on (`hs_ends`,
`hs3_ends`), in every infinite run that is weakly fair, on effects, to the checkpoint, the CPU
acknowledgement, the steps finishing an operation in flight, the collector's frontier heal and
the end of the handshake, and that follows the priority rule `Prio` (P21): while an unparked
thread on a CPU is not flipped, no context on that CPU starts an operation, parks, exits or
migrates. `Prio` implies `BPrio 0` (`bprio_of_prio`, `Binman/HandshakeB.lean`); the runtime is to
follow a per-CPU budget, which implies the weaker `FPrio`, under which both handshakes still end
(`hsF_ends`, `hs3F_ends`). Weak fairness of the checkpoint alone is not enough
(`CexStarve.starve`), and neither is strong fairness (`CexOverlap.overlap`).
-/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-! ## Threads sit on valid CPUs and are no newer than them -/

theorem ackSt_cseen_ge (s : St) (c d : Nat) : s.cseen d ≤ (ackSt C s c).cseen d := by
  rw [ackSt_cseen]; split
  · unfold upd; split
    · rename_i h1 h2; subst h2; omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem ackSt_cseen_at {s : St} {c : Nat} (h : s.cseen c ≤ s.ep) : (ackSt C s c).cseen c = s.ep := by
  rw [ackSt_cseen]; split
  · simp
  · omega

/-- An unparked thread is on a valid CPU and its mask is no newer than the CPU's. -/
def CpuOK (C : Cfg) (s : St) : Prop :=
  ∀ t, t < C.nt → ¬ s.parked t → s.seen t ≤ s.cseen (s.cpu t) ∧ s.cpu t < C.nc

/-- `CpuOK` is preserved by every step (the step form of `CpuOK.ofReach`). -/
theorem CpuOK.step {s s' : St} {l : Lbl} (E : EpInv C s) (ih : CpuOK C s) (hst : Step C D s l s') :
    CpuOK C s' := by
  cases hst with
  | ck t Dp ht hpk hc =>
    intro u hu hpu
    simp only [ckSt_parked, ckSt_seen, ckSt_cpu, ckSt_cseen] at hpu ⊢
    obtain ⟨h1, h2⟩ := ih u hu hpu
    refine ⟨?_, h2⟩
    unfold upd; split
    · rename_i hut; subst hut; rw [ackSt_cseen_at (E.cseen_le _)]; exact Nat.le_refl _
    · exact Nat.le_trans h1 (ackSt_cseen_ge (C := C) s _ _)
  | cAck c hc hno =>
    intro u hu hpu
    simp only [ackSt_parked, ackSt_seen, ackSt_cpu] at hpu ⊢
    obtain ⟨h1, h2⟩ := ih u hu hpu
    exact ⟨Nat.le_trans h1 (ackSt_cseen_ge (C := C) s _ _), h2⟩
  | res t c Dp ht hpt _ _ hc =>
    intro u hu hpu
    split at hpu
    · rename_i hlt
      rw [if_pos hlt]
      simp only [ckSt_parked, ckSt_seen, ckSt_cpu, ckSt_cseen, upd] at hpu ⊢
      by_cases hut : u = t
      · subst hut; simp only [ite_true]
        rw [ackSt_cseen_at (s := { s with parked := upd s.parked u False, cpu := upd s.cpu u c })
          (E.cseen_le c)]
        exact ⟨Nat.le_refl _, hc⟩
      · simp only [hut, ite_false] at hpu ⊢
        obtain ⟨h1, h2⟩ := ih u hu hpu
        exact ⟨Nat.le_trans h1 (ackSt_cseen_ge (C := C)
          { s with parked := upd s.parked t False, cpu := upd s.cpu t c } _ _), h2⟩
    · rename_i hlt
      rw [if_neg hlt]
      simp only [ackSt_parked, ackSt_seen, ackSt_cpu, upd] at hpu ⊢
      by_cases hut : u = t
      · subst hut; simp only [ite_true]
        refine ⟨?_, hc⟩
        have := ackSt_cseen_at (C := C)
          (s := { s with parked := upd s.parked u False, cpu := upd s.cpu u c }) (E.cseen_le c)
        rw [this]; exact E.seen_le u
      · simp only [hut, ite_false] at hpu ⊢
        obtain ⟨h1, h2⟩ := ih u hu hpu
        exact ⟨Nat.le_trans h1 (ackSt_cseen_ge (C := C)
          { s with parked := upd s.parked t False, cpu := upd s.cpu t c } _ _), h2⟩
  | sp t u c j A arg hc hu hpu _ hcn =>
    intro v hv hpv
    simp only [spSt, alSt, upd] at hpv ⊢
    by_cases hvu : v = u
    · subst hvu; simp [hcn]
    · simp only [hvu, ite_false] at hpv ⊢; exact ih v hv hpv
  | mg t c hc hcn hse _ =>
    intro v hv hpv
    simp only [upd] at hpv ⊢
    by_cases hvt : v = t
    · subst hvt; simp [hse, hcn]
    · simp only [hvt, ite_false] at hpv ⊢; exact ih v hv hpv
  | pk t => intro v hv hpv; simp only [upd] at hpv
            by_cases hvt : v = t
            · subst hvt; simp at hpv
            · simp only [hvt, ite_false] at hpv; exact ih v hv hpv
  | ex t => intro v hv hpv; simp only [exSt, upd] at hpv ⊢
            by_cases hvt : v = t
            · subst hvt; simp at hpv
            · simp only [hvt, ite_false] at hpv; exact ih v hv hpv
  | pkP t k e o => intro v hv hpv; simp only [pkPSt, upd] at hpv ⊢
                   by_cases hvt : v = t
                   · subst hvt; simp at hpv
                   · simp only [hvt, ite_false] at hpv; exact ih v hv hpv
  | wk t w k e o ht hpt =>
    intro v hv hpv; simp only [wkSt, healToQ, upd] at hpv ⊢
    by_cases hvt : v = t
    · subst hvt; exact absurd hpt hpv
    · simp only [hvt, ite_false]; exact ih v hv hpv
  | scP t ht hpt =>
    intro v hv hpv; simp only [healToQ, upd] at hpv ⊢
    by_cases hvt : v = t
    · subst hvt; exact absurd hpt hpv
    · simp only [hvt, ite_false]; exact ih v hv hpv
  | ld t h i f j a e o => simp only [ldSt]; split <;> exact ih
  | trM x => split <;> exact ih
  | trC x f v => simp only [scC]; split <;> exact ih
  | tr x => simp only [trSt]; split <;> exact ih
  | ins x b => split <;> exact ih
  | _ => exact ih

theorem CpuOK.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {s : St}
    (h : Reach C D s) : CpuOK C s := by
  induction h with
  | init => intro t _ _; simp [Binman.init, hnc]
  | @step s s' l hR hst ih => exact CpuOK.step (Inv.ofReach hf4 hf5 hR).ep ih hst

/-- The state facts the handshake argument uses. The argument is stated over a
run on which they hold, not over `Reach`, so that it applies to runs of an extension whose states
are not base-reachable (the worker system); `JH.ofReach` gives them on base runs. -/
structure JH (C : Cfg) (s : St) : Prop where
  inv : Inv C s
  scan : ScanInv C s
  cpu : CpuOK C s

theorem JH.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {s : St}
    (h : Reach C D s) : JH C s :=
  ⟨Inv.ofReach hf4 hf5 h, ScanInv.ofReach hf4 hf5 h, CpuOK.ofReach hf4 hf5 hnc h⟩

/-! ## Single steps, in any phase -/

theorem step_cseen {s s' : St} {l : Lbl} (hst : Step C D s l s') (c : Nat) :
    s.cseen c ≤ s'.cseen c := by
  cases hst with
  | ck t Dp => simp only [ckSt_cseen]; exact ackSt_cseen_ge (C := C) s _ c
  | cAck c' => exact ackSt_cseen_ge (C := C) s _ c
  | res t c' Dp =>
    split
    · simp only [ckSt_cseen]
      exact ackSt_cseen_ge (C := C) { s with parked := upd s.parked t False, cpu := upd s.cpu t c' } _ c
    · exact ackSt_cseen_ge (C := C) { s with parked := upd s.parked t False, cpu := upd s.cpu t c' } _ c
  | ld t h i f j a e o => simp only [ldSt]; split <;> exact Nat.le_refl _
  | trM x => split <;> exact Nat.le_refl _
  | trC x f v => simp only [scC]; split <;> exact Nat.le_refl _
  | tr x => simp only [trSt]; split <;> exact Nat.le_refl _
  | ins x b => split <;> exact Nat.le_refl _
  | _ => exact Nat.le_refl _

/-- A context's program counter moves only by a load from idle, the slow path, or the heal. -/
theorem pc_step {s s' : St} {l : Lbl} (hst : Step C D s l s') {t : Nat} {h : Bool}
    (hne : s'.pc t h ≠ s.pc t h) :
    (s.pc t h = .idle ∧ s.ctxOK C t h ∧ s'.cpu t = s.cpu t) ∨
    (∃ a f j sr v, s.pc t h = .slow a f j sr v ∧ ∃ w, s'.pc t h = .heal a f j sr v w) ∨
    (∃ a f j sr v w, s.pc t h = .heal a f j sr v w ∧ s'.pc t h = .idle) := by
  cases hst with
  | ld t' h' i f j a e o hc =>
    simp only [ldSt] at hne ⊢
    split at hne
    · exact absurd rfl hne
    · rename_i hng
      rw [if_neg hng]
      by_cases htt : t = t' ∧ h = h'
      · obtain ⟨rfl, rfl⟩ := htt
        exact .inl ⟨hc.2.1, hc, rfl⟩
      · exfalso; apply hne; simp only [upd]
        by_cases ht : t = t'
        · subst ht; have : h ≠ h' := fun e => htt ⟨rfl, e⟩
          simp [upd, this]
        · simp [ht]
  | sl t' h' a f j sr x e o hp =>
    simp only [slSt, upd] at hne ⊢
    by_cases htt : t = t' ∧ h = h'
    · obtain ⟨rfl, rfl⟩ := htt
      exact .inr (.inl ⟨a, f, j, sr, _, hp, Ref.ptr (s.fwdA x) s.ep o, by simp [upd]⟩)
    · exfalso; apply hne
      by_cases ht : t = t'
      · subst ht; have : h ≠ h' := fun e => htt ⟨rfl, e⟩
        simp [upd, this]
      · simp [ht]
  | hl t' h' a f j sr v w hp =>
    simp only [hlSt] at hne ⊢
    by_cases htt : t = t' ∧ h = h'
    · obtain ⟨rfl, rfl⟩ := htt
      exact .inr (.inr ⟨a, f, j, sr, v, w, hp, by simp [upd]⟩)
    · exfalso; apply hne; simp only [upd]
      by_cases ht : t = t'
      · subst ht; have : h ≠ h' := fun e => htt ⟨rfl, e⟩
        simp [upd, this]
      · simp [ht]
  | trM x => exfalso; split at hne <;> exact hne rfl
  | trC x f v => exfalso; simp only [scC] at hne; split at hne <;> exact hne rfl
  | tr x => exfalso; simp only [trSt] at hne; split at hne <;> exact hne rfl
  | ins x b => exfalso; split at hne <;> exact hne rfl
  | cAck c => exfalso; simp only [ackSt_pc] at hne; exact hne rfl
  | ck t' Dp => exfalso; simp only [ckSt_pc] at hne; exact hne rfl
  | res t' c Dp =>
    exfalso; split at hne
    · simp only [ckSt_pc] at hne; exact hne rfl
    · simp only [ackSt_pc] at hne; exact hne rfl
  | _ => exact absurd rfl hne

/-- A thread with a context inside an operation neither moves nor parks. -/
theorem busy_stay (E : EpInv C s) {s' : St} {l : Lbl} (hst : Step C D s l s') {t : Nat} {h : Bool}
    (hb : s.pc t h ≠ .idle) : s'.cpu t = s.cpu t ∧ ¬ s'.parked t := by
  have hr := E.pend t h hb
  have hno : ¬ s.ctxOK C t false := fun hc => by
    cases h
    · exact hb hc.2.1
    · exact hb (hc.2.2 rfl)
  cases hst with
  | pk t' hc =>
    by_cases ht : t = t'
    · subst ht; exact absurd hc hno
    · simp [upd, ht]; exact hr.2.1
  | ex t' hc =>
    by_cases ht : t = t'
    · subst ht; exact absurd hc hno
    · simp [exSt, upd, ht]; exact hr.2.1
  | pkP t' k e o hc =>
    by_cases ht : t = t'
    · subst ht; exact absurd hc hno
    · simp [pkPSt, upd, ht]; exact hr.2.1
  | mg t' c hc =>
    by_cases ht : t = t'
    · subst ht; exact absurd hc hno
    · simp [upd, ht]; exact hr.2.1
  | res t' c Dp ht' hp =>
    by_cases ht : t = t'
    · subst ht; exact absurd hp hr.2.1
    · split
      · simp [ckSt_parked, ckSt_cpu, upd, ht]; exact hr.2.1
      · simp [ackSt_parked, ackSt_cpu, upd, ht]; exact hr.2.1
  | sp t' u c j A arg _ _ hp =>
    by_cases ht : t = u
    · subst ht; exact absurd hp hr.2.1
    · simp [spSt, alSt, upd, ht]; exact hr.2.1
  | ld t' h' i f j a e o => simp only [ldSt]; split <;> exact ⟨rfl, hr.2.1⟩
  | trM x => split <;> exact ⟨rfl, hr.2.1⟩
  | trC x f v => simp only [scC]; split <;> exact ⟨rfl, hr.2.1⟩
  | tr x => simp only [trSt]; split <;> exact ⟨rfl, hr.2.1⟩
  | ins x b => split <;> exact ⟨rfl, hr.2.1⟩
  | cAck c => simp only [ackSt_cpu, ackSt_parked]; exact ⟨trivial, hr.2.1⟩
  | ck t' Dp => simp only [ckSt_cpu, ckSt_parked]; exact ⟨trivial, hr.2.1⟩
  | _ => exact ⟨rfl, hr.2.1⟩

/-- A thread's mask moves only to the epoch, or, for a thread spawned from a parked descriptor,
to its new CPU's. -/
theorem seen_step (E : EpInv C s) {s' : St} {l : Lbl} (hst : Step C D s l s') {t : Nat}
    (hne : s'.seen t ≠ s.seen t) :
    (s'.seen t = s.ep ∧ (¬ s.parked t → s'.cseen (s.cpu t) = s.ep)) ∨
    (s.parked t ∧ s'.seen t = s.cseen (s'.cpu t) ∧ ¬ s'.parked t) := by
  cases hst with
  | ck t' Dp =>
    by_cases ht : t = t'
    · subst ht
      refine .inl ⟨by simp [ckSt_seen, upd], fun _ => ?_⟩
      simp only [ckSt_cseen]; exact ackSt_cseen_at (E.cseen_le _)
    · simp [ckSt_seen, upd, ht] at hne
  | res t' c Dp _ hp =>
    by_cases ht : t = t'
    · subst ht
      split at hne
      · refine .inl ⟨?_, fun h => absurd hp h⟩
        split
        · simp [ckSt_seen, upd]
        · contradiction
      · split
        · contradiction
        · simp only [ackSt_seen] at hne; exact absurd rfl hne
    · exfalso; split at hne
      · simp [ckSt_seen, upd, ht] at hne
      · simp only [ackSt_seen] at hne; exact hne rfl
  | wk t' w k e o _ hp =>
    by_cases ht : t = t'
    · subst ht; exact .inl ⟨by simp [wkSt, healToQ, upd], fun h => absurd hp h⟩
    · simp [wkSt, healToQ, upd, ht] at hne
  | scP t' _ hp =>
    by_cases ht : t = t'
    · subst ht; exact .inl ⟨by simp [upd], fun h => absurd hp h⟩
    · simp [upd, ht] at hne
  | sp t' u c j A arg _ _ hp =>
    by_cases ht : t = u
    · subst ht; exact .inr ⟨hp, by simp [spSt, alSt, upd], by simp [spSt, alSt, upd]⟩
    · simp [spSt, alSt, upd, ht] at hne
  | ld t' h i f j a e o => simp only [ldSt] at hne; split at hne <;> exact absurd rfl hne
  | trM x => split at hne <;> exact absurd rfl hne
  | trC x f v => simp only [scC] at hne; split at hne <;> exact absurd rfl hne
  | tr x => simp only [trSt] at hne; split at hne <;> exact absurd rfl hne
  | ins x b => split at hne <;> exact absurd rfl hne
  | cAck c => simp only [ackSt_seen] at hne; exact absurd rfl hne
  | _ => exact absurd rfl hne

/-- A thread is unparked only by a resume (which flips it, or finds it flipped) or a spawn. -/
theorem unpark_step (_E : EpInv C s) {s' : St} {l : Lbl} (hst : Step C D s l s') {t : Nat}
    (hp : s.parked t) (hnp : ¬ s'.parked t) :
    s.ep ≤ s'.seen t ∨ s'.seen t = s.cseen (s'.cpu t) := by
  cases hst with
  | res t' c Dp =>
    by_cases ht : t = t'
    · subst ht
      split
      · left; simp [ckSt_seen, upd]
      · rename_i hlt; left; simp only [ackSt_seen]; omega
    · exfalso; apply hnp; split
      · simp only [ckSt_parked, upd, ht, ite_false]; exact hp
      · simp only [ackSt_parked, upd, ht, ite_false]; exact hp
  | sp t' u c j A arg =>
    by_cases ht : t = u
    · subst ht; right; simp [spSt, alSt, upd]
    · exfalso; apply hnp; simp only [spSt, alSt, upd, ht, ite_false]; exact hp
  | pk t' => exfalso; apply hnp; simp only [upd]; split
             · trivial
             · exact hp
  | ex t' => exfalso; apply hnp; simp only [exSt, upd]; split
             · trivial
             · exact hp
  | pkP t' k e o => exfalso; apply hnp; simp only [pkPSt, upd]; split
                    · trivial
                    · exact hp
  | ld t' h i f j a e o => exfalso; simp only [ldSt] at hnp; split at hnp <;> exact hnp hp
  | trM x => exfalso; split at hnp <;> exact hnp hp
  | trC x f v => exfalso; simp only [scC] at hnp; split at hnp <;> exact hnp hp
  | tr x => exfalso; simp only [trSt] at hnp; split at hnp <;> exact hnp hp
  | ins x b => exfalso; split at hnp <;> exact hnp hp
  | cAck c => exfalso; simp only [ackSt_parked] at hnp; exact hnp hp
  | ck t' Dp => exfalso; simp only [ckSt_parked] at hnp; exact hnp hp
  | _ => exact absurd hp hnp

/-- A slot goes beyond the frontier only for a parked thread or when its thread is flipped. -/
theorem deep_step {s s' : St} {l : Lbl} (hst : Step C D s l s') {t i : Nat}
    (h : s'.deep t i) (hn : ¬ s.deep t i) :
    s.parked t ∨ (s.seen t < s.ep ∧ s'.seen t = s.ep) := by
  cases hst with
  | ck t' Dp _ _ _ _ _ hlt =>
    simp only [ckSt_deep, ckSt_seen, upd] at h ⊢
    by_cases ht : t = t'
    · subst ht; simp [hlt]
    · simp [ht] at h; exact absurd h hn
  | res t' c Dp _ hp =>
    by_cases ht : t = t'
    · subst ht; exact .inl hp
    · exfalso; split at h
      · simp only [ckSt_deep, upd, ht, ite_false] at h; exact hn h
      · simp only [ackSt_deep] at h; exact hn h
  | sp t' u c j A arg _ _ hp =>
    by_cases ht : t = u
    · subst ht; exact .inl hp
    · exfalso; simp only [spSt, alSt, upd, ht, ite_false] at h; exact hn h
  | wk t' w k e o => exfalso; simp only [wkSt, upd] at h; split at h
                     · simp at h
                     · exact hn h
  | frT t' i' =>
    have h' : upd s.deep t' (upd (s.deep t') i' False) t i := h
    exfalso; unfold upd at h'; by_cases ht : t = t' <;> by_cases hi : i = i' <;> simp_all
  | frC t' i' =>
    have h' : upd s.deep t' (upd (s.deep t') i' False) t i := h
    exfalso; unfold upd at h'; by_cases ht : t = t' <;> by_cases hi : i = i' <;> simp_all
  | ld t' h' i f j a' e o => simp only [ldSt] at h; split at h <;> exact absurd h hn
  | trM x => split at h <;> exact absurd h hn
  | trC x f v => simp only [scC] at h; split at h <;> exact absurd h hn
  | tr x => simp only [trSt] at h; split at h <;> exact absurd h hn
  | ins x b' => split at h <;> exact absurd h hn
  | cAck c => simp only [ackSt_deep] at h; exact absurd h hn
  | _ => exact absurd h hn

theorem h1_cp (E : EpInv C s) {s' : St} {l : Lbl} (hst : Step C D s l s') (h : s.cp = .h1wait) :
    (s'.cp = .h1wait ∨ s'.cp = .trace) ∧ s'.ep = s.ep := by
  have hr0 : s.rstage = 0 := Classical.byContradiction fun h0 => by
    have := E.stage h0; rw [h] at this; exact absurd this (by simp)
  cases hst <;> simp_all [ldSt, slSt, hlSt, alSt, pkPSt, wkSt, spSt, exSt, scC, healToBuf,
    healToQ] <;> (try split) <;> (try simp_all)

theorem h3_cp (E : EpInv C s) {s' : St} {l : Lbl} (hst : Step C D s l s') (h : s.cp = .h3wait) :
    (s'.cp = .h3wait ∨ s'.cp = .copy) ∧ s'.ep = s.ep := by
  have hr0 : s.rstage = 0 := Classical.byContradiction fun h0 => by
    have := E.stage h0; rw [h] at this; exact absurd this (by simp)
  cases hst <;> simp_all [ldSt, slSt, hlSt, alSt, pkPSt, wkSt, spSt, exSt, scC, healToBuf,
    healToQ] <;> (try split) <;> (try simp_all)

/-! ## Fair runs and the priority rule -/

/-- An unparked thread on CPU `c` is not flipped: its checkpoint (and the CPU's
acknowledgement) is pending. -/
def PendOn (C : Cfg) (s : St) (c : Nat) : Prop :=
  ∃ u, u < C.nt ∧ ¬ s.parked u ∧ s.cpu u = c ∧ s.seen u < s.ep

/-- P21 as a priority rule on a run (it implies `BPrio 0`, `bprio_of_prio`; the runtime's rule is
the weaker `FPrio` of `Binman/HandshakeB.lean`): while a checkpoint is pending on a
CPU, no idle context on that CPU starts an operation, and no thread on it parks, exits or
migrates. -/
def Prio (C : Cfg) (ρ : Nat → St) : Prop :=
  ∀ n t h, t < C.nt → ¬ (ρ n).parked t → PendOn C (ρ n) ((ρ n).cpu t) → (ρ n).pc t h = .idle →
    (ρ (n + 1)).pc t h = .idle ∧ ¬ (ρ (n + 1)).parked t ∧ (ρ (n + 1)).cpu t = (ρ n).cpu t

/-- Weak fairness, on effects, of the steps the handshakes need. -/
structure HFair (C : Cfg) (D : Design) (ρ : Nat → St) : Prop where
  sl : ∀ t h a f j sr x e o, WFair (fun n => (ρ n).pc t h = .slow a f j sr (.ptr x e o))
    (fun n => (ρ (n + 1)).pc t h ≠ .slow a f j sr (.ptr x e o))
  hl : ∀ t h a f j sr v w, WFair (fun n => (ρ n).pc t h = .heal a f j sr v w)
    (fun n => (ρ (n + 1)).pc t h ≠ .heal a f j sr v w)
  frC : ∀ t i, t < C.nt → WFair (fun n => (ρ n).deep t i) (fun n => ¬ (ρ (n + 1)).deep t i)
  ck : ∀ t, t < C.nt → WFair (fun n => ckEn C (ρ n) t)
    (fun n => (ρ (n + 1)).seen t = (ρ (n + 1)).ep)
  cAck : ∀ c, c < C.nc → WFair (fun n => cAckEn C (ρ n) c)
    (fun n => (ρ (n + 1)).cseen c = (ρ (n + 1)).ep)
  h1c : WFair (fun n => (ρ n).cp = .h1wait ∧ (ρ n).hsDone C) (fun n => (ρ (n + 1)).cp = .trace)
  h3c : WFair (fun n => (ρ n).cp = .h3wait ∧ (ρ n).hsDone C) (fun n => (ρ (n + 1)).cp = .copy)

/-- The hypotheses of the handshake argument, along a run whose epoch is fixed from `n`: the
state facts `JH` everywhere, and a base step from every state from `n` on. -/
structure HCtx (C : Cfg) (D : Design) (ρ : Nat → St) (n : Nat) : Prop where
  f4 : D.f4 = true
  f5 : D.f5 = true
  nc : 0 < C.nc
  jh : ∀ m, JH C (ρ m)
  stp : ∀ m, n ≤ m → ∃ l, Step C D (ρ m) l (ρ (m + 1))
  fair : HFair C D ρ
  prio : Prio C ρ
  dfin : DFin ρ
  epc : ∀ m, n ≤ m → (ρ (m + 1)).ep = (ρ m).ep

/-- The contexts of threads in a list of threads. -/
def ctxs (k : Nat) : List (Nat × Bool) := (List.range k).flatMap (fun t => [(t, false), (t, true)])

theorem mem_ctxs {k : Nat} {p : Nat × Bool} (h : p.1 < k) : p ∈ ctxs k := by
  unfold ctxs; rw [List.mem_flatMap]
  refine ⟨p.1, List.mem_range.2 h, ?_⟩
  rcases p with ⟨t, b⟩; cases b <;> simp

namespace HCtx

variable {ρ : Nat → St} {n : Nat} (K : HCtx C D ρ n)
include K

theorem inv (m : Nat) : Inv C (ρ m) := (K.jh m).inv
theorem cpuok (m : Nat) : CpuOK C (ρ m) := (K.jh m).cpu

/-- A context leaves an operation in flight. -/
theorem op_ends {t : Nat} {h : Bool} {m : Nat} (hnm : n ≤ m) (hb : (ρ m).pc t h ≠ .idle) :
    ∃ k, m ≤ k ∧ (ρ k).pc t h ≠ .idle ∧ (ρ (k + 1)).pc t h = .idle := by
  have heal_ends : ∀ m1 a f j sr v w, n ≤ m1 → (ρ m1).pc t h = .heal a f j sr v w →
      ∃ k, m1 ≤ k ∧ (ρ k).pc t h ≠ .idle ∧ (ρ (k + 1)).pc t h = .idle := by
    intro m1 a f j sr v w hn1 hh
    obtain ⟨j1, hj1, hp1, hq1⟩ := wf_leave (P := fun k => (ρ k).pc t h = .heal a f j sr v w)
      (K.fair.hl t h a f j sr v w) hh
    obtain ⟨_, hst⟩ := K.stp j1 (by omega)
    have hne : (ρ (j1 + 1)).pc t h ≠ (ρ j1).pc t h := by rw [hp1]; exact hq1
    rcases pc_step hst hne with ⟨hi, _⟩ | ⟨_, _, _, _, _, hsl, _⟩ | ⟨_, _, _, _, _, _, _, hid⟩
    · rw [hp1] at hi; exact absurd hi (by simp)
    · rw [hp1] at hsl; exact absurd hsl (by simp)
    · exact ⟨j1, hj1, by rw [hp1]; simp, hid⟩
  cases hp : (ρ m).pc t h with
  | idle => exact absurd hp hb
  | heal a f j sr v w => exact heal_ends m a f j sr v w hnm hp
  | slow a f j sr v =>
    obtain ⟨x, e, o, rfl⟩ : ∃ x e o, v = .ptr x e o := by
      cases v with
      | null => exact absurd rfl ((K.jh m).scan.vslow t h a f j sr _ hp)
      | ptr x e o => exact ⟨x, e, o, rfl⟩
    obtain ⟨j1, hj1, hp1, hq1⟩ := wf_leave (P := fun k => (ρ k).pc t h = .slow a f j sr (.ptr x e o))
      (K.fair.sl t h a f j sr x e o) hp
    obtain ⟨_, hst⟩ := K.stp j1 (by omega)
    have hne : (ρ (j1 + 1)).pc t h ≠ (ρ j1).pc t h := by rw [hp1]; exact hq1
    rcases pc_step hst hne with ⟨hi, _⟩ | ⟨_, _, _, _, _, _, w, hh⟩ | ⟨_, _, _, _, _, _, hh, _⟩
    · rw [hp1] at hi; exact absurd hi (by simp)
    · obtain ⟨k, hk, h1, h2⟩ := heal_ends (j1 + 1) _ _ _ _ _ w (by omega) hh
      exact ⟨k, by omega, h1, h2⟩
    · rw [hp1] at hh; exact absurd hh (by simp)

/-- A thread whose checkpoint stays pending forever contradicts fairness and the priority
rule: the contexts on its CPU drain, its frontier is healed, and its checkpoint is then enabled
for good. -/
theorem pend_false {m0 u c : Nat} (hm0 : n ≤ m0) (hu : u < C.nt)
    (H : ∀ m, m0 ≤ m → ¬ (ρ m).parked u ∧ (ρ m).cpu u = c ∧ (ρ m).seen u < (ρ m).ep) : False := by
  have hpend : ∀ m, m0 ≤ m → PendOn C (ρ m) c := fun m hm =>
    ⟨u, hu, (H m hm).1, (H m hm).2.1, (H m hm).2.2⟩
  -- the busy contexts on `c` only shrink, and drain
  let BC := fun m (p : Nat × Bool) => p.1 < C.nt ∧ (ρ m).cpu p.1 = c ∧ ¬ (ρ m).parked p.1 ∧
    (ρ m).pc p.1 p.2 ≠ .idle
  have bcA : ∀ m, m0 ≤ m → ∀ p, BC (m + 1) p → BC m p := by
    intro m hm p hp
    obtain ⟨_, hst⟩ := K.stp m (by omega)
    have E := (K.inv m).ep
    by_cases hi : (ρ m).pc p.1 p.2 = .idle
    · exfalso
      have hne : (ρ (m + 1)).pc p.1 p.2 ≠ (ρ m).pc p.1 p.2 := by rw [hi]; exact hp.2.2.2
      rcases pc_step hst hne with ⟨_, hc, hcpu⟩ | ⟨_, _, _, _, _, hsl, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩
      · have hcm : (ρ m).cpu p.1 = c := by rw [← hcpu]; exact hp.2.1
        have := K.prio m p.1 p.2 hp.1 hc.1.2.1 (by rw [hcm]; exact hpend m hm) hi
        exact hp.2.2.2 this.1
      · rw [hi] at hsl; exact absurd hsl (by simp)
      · rw [hi] at hh; exact absurd hh (by simp)
    · obtain ⟨hcpu, _⟩ := busy_stay E hst hi
      exact ⟨hp.1, by rw [← hcpu]; exact hp.2.1, (E.pend _ _ hi).2.1, hi⟩
  obtain ⟨n1, hn1, hb1, h1⟩ := settle (S := BC) (b := m0) bcA (ctxs C.nt) (fun p hp => mem_ctxs hp.1) m0
  have bc0 : ∀ m, n1 ≤ m → ∀ p, ¬ BC m p := by
    intro m hm p hp
    have hp1 : BC n1 p := anti_from (S := BC) (b := m0) bcA hb1 hm hp
    have hall : ∀ k, n1 ≤ k → BC k p := fun k hk => keep_all (S := BC) h1 hk hp1
    obtain ⟨k, hk, hk1, hk2⟩ := K.op_ends (by omega) (hall n1 (Nat.le_refl _)).2.2.2
    exact (hall (k + 1) (by omega)).2.2.2 hk2
  -- the thread's frontier only shrinks, and is healed
  have dA : ∀ m, m0 ≤ m → ∀ i, (ρ (m + 1)).deep u i → (ρ m).deep u i := by
    intro m hm i hd
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨_, hst⟩ := K.stp m (by omega)
    rcases deep_step hst hd hn with hp | ⟨_, hse⟩
    · exact (H m hm).1 hp
    · have := (H (m + 1) (by omega)).2.2; rw [hse, K.epc m (by omega)] at this; omega
  obtain ⟨Kd, hKd⟩ := K.dfin m0 u
  obtain ⟨n2, hn2, hb2, h2⟩ := settle (S := fun m i => (ρ m).deep u i) (b := m0) dA (List.range Kd)
    (fun i hi => List.mem_range.2 (Classical.byContradiction fun h => hKd i (by omega) hi)) n1
  have d0 : ∀ m, n2 ≤ m → ∀ i, ¬ (ρ m).deep u i := by
    intro m hm i hd
    have hd2 : (ρ n2).deep u i := anti_from (S := fun m i => (ρ m).deep u i) (b := m0) dA hb2 hm hd
    have hall : ∀ k, n2 ≤ k → (ρ k).deep u i := fun k hk =>
      keep_all (S := fun m i => (ρ m).deep u i) h2 hk hd2
    obtain ⟨k, hk, hnd⟩ := wf_ev (K.fair.frC u i hu) (fun k hk => hall k hk)
    exact hnd (hall (k + 1) (by omega))
  -- the checkpoint is enabled from then on
  obtain ⟨k, hk, hse⟩ := wf_ev (K.fair.ck u hu) (T := n2) (fun m hm => by
    obtain ⟨hp, hc, hs⟩ := H m (by omega)
    have idle : ∀ v, v < C.nt → (ρ m).cpu v = c → ∀ h, (ρ m).pc v h = .idle := by
      intro v hv hcv h
      refine Classical.byContradiction fun hb => ?_
      have hpv := ((K.inv m).ep.pend v h hb).2.1
      exact bc0 m (by omega) (v, h) ⟨hv, hcv, hpv, hb⟩
    exact ⟨hu, hp, (K.cpuok m u hu hp).2, idle u hu hc false, idle u hu hc true, hs, d0 m hm,
      fun v hv hcv => ⟨idle v hv (hcv.trans hc) false, idle v hv (hcv.trans hc) true⟩⟩)
  have := (H (k + 1) (by omega)).2.2; omega

end HCtx

namespace HCtx

variable {ρ : Nat → St} {n : Nat} (K : HCtx C D ρ n)
include K

theorem ep_le {m k : Nat} (hm : n ≤ m) (hk : m ≤ k) : (ρ k).ep = (ρ m).ep := by
  induction k with
  | zero => have : m = 0 := by omega
            subst this; rfl
  | succ k ih =>
    by_cases h : m = k + 1
    · subst h; rfl
    · rw [K.epc k (by omega), ih (by omega)]

/-- A pending thread stays on its CPU and unparked while its CPU is not flipped, or while it
is not flipped itself. -/
theorem stay {m : Nat} (hm : n ≤ m) {u : Nat} (hu : u < C.nt) (hp : ¬ (ρ m).parked u)
    (hs : (ρ m).seen u < (ρ m).ep) :
    ¬ (ρ (m + 1)).parked u ∧ (ρ (m + 1)).cpu u = (ρ m).cpu u := by
  obtain ⟨_, hst⟩ := K.stp m hm
  have hpend : PendOn C (ρ m) ((ρ m).cpu u) := ⟨u, hu, hp, rfl, hs⟩
  by_cases hi : (ρ m).pc u false = .idle
  · have := K.prio m u false hu hp hpend hi; exact ⟨this.2.1, this.2.2⟩
  · have := busy_stay (K.inv m).ep hst hi; exact ⟨this.2, this.1⟩

/-- Every CPU is eventually flipped, for good. -/
theorem cpu_ev {c : Nat} (hc : c < C.nc) :
    ∃ T, n ≤ T ∧ ∀ m, T ≤ m → (ρ m).cseen c = (ρ m).ep := by
  have keep : ∀ m, n ≤ m → (ρ m).cseen c = (ρ m).ep → (ρ (m + 1)).cseen c = (ρ (m + 1)).ep := by
    intro m hm h
    obtain ⟨_, hst⟩ := K.stp m hm
    have h1 := step_cseen hst c
    have h2 := (K.inv (m + 1)).ep.cseen_le c
    rw [K.epc m hm] at h2 ⊢; omega
  by_cases hx : ∃ m, n ≤ m ∧ (ρ m).cseen c = (ρ m).ep
  · obtain ⟨m, hm, h⟩ := hx
    exact ⟨m, hm, fun k hk => keep_all (S := fun k (_ : Unit) => (ρ k).cseen c = (ρ k).ep)
      (fun j hj _ h => keep j (by omega) h) hk (x := ()) h⟩
  exfalso
  have hno : ∀ m, n ≤ m → (ρ m).cseen c < (ρ m).ep := fun m hm => by
    have := (K.inv m).ep.cseen_le c
    exact Nat.lt_of_le_of_ne this (fun h => hx ⟨m, hm, h⟩)
  -- no unparked thread is ever on `c`: it would be pending forever
  have empty : ∀ m, n ≤ m → ∀ u, u < C.nt → ¬ (ρ m).parked u → (ρ m).cpu u ≠ c := by
    intro m hm u hu hp hcu
    refine K.pend_false (m0 := m) (u := u) (c := c) hm hu (fun k hk => ?_)
    induction k with
    | zero => have : m = 0 := by omega
              subst this
              have := (K.cpuok 0 u hu hp).1; rw [hcu] at this
              exact ⟨hp, hcu, Nat.lt_of_le_of_lt this (hno 0 hm)⟩
    | succ k ih =>
      by_cases hk' : m = k + 1
      · subst hk'
        have := (K.cpuok (k + 1) u hu hp).1; rw [hcu] at this
        exact ⟨hp, hcu, Nat.lt_of_le_of_lt this (hno (k + 1) hm)⟩
      · obtain ⟨hpk, hck, hsk⟩ := ih (by omega)
        obtain ⟨hp1, hc1⟩ := K.stay (m := k) (by omega) hu hpk hsk
        refine ⟨hp1, hc1.trans hck, ?_⟩
        by_cases hse : (ρ (k + 1)).seen u = (ρ k).seen u
        · rw [hse, K.epc k (by omega)]; exact hsk
        · obtain ⟨_, hst⟩ := K.stp k (by omega)
          rcases seen_step (K.inv k).ep hst hse with ⟨_, hcs⟩ | ⟨hp', _⟩
          · have := hcs hpk; rw [hck] at this
            have := hno (k + 1) (by omega); rw [K.epc k (by omega)] at this; omega
          · exact absurd hp' hpk
  obtain ⟨k, hk, hcs⟩ := wf_ev (K.fair.cAck c hc) (T := n) (fun m hm => ⟨hc, empty m hm⟩)
  have := hno (k + 1) (by omega); omega

/-- Once every CPU is flipped, every unparked thread is eventually flipped, for good. -/
theorem thr_ev {T : Nat} (hT : n ≤ T) (hcpu : ∀ m, T ≤ m → ∀ c, c < C.nc → (ρ m).cseen c = (ρ m).ep) :
    ∃ T', T ≤ T' ∧ ∀ m, T' ≤ m → ∀ t, t < C.nt → ¬ (ρ m).parked t → (ρ m).seen t = (ρ m).ep := by
  let UT := fun m t => t < C.nt ∧ ¬ (ρ m).parked t ∧ (ρ m).seen t < (ρ m).ep
  have utA : ∀ m, T ≤ m → ∀ t, UT (m + 1) t → UT m t := by
    intro m hm t ht
    obtain ⟨_, hst⟩ := K.stp m (by omega)
    have E := (K.inv m).ep
    have hep := K.epc m (by omega)
    have hpm : ¬ (ρ m).parked t := fun hp => by
      rcases unpark_step E hst hp ht.2.1 with h | h
      · have := ht.2.2; rw [hep] at this; omega
      · have := ht.2.2
        rw [h, hcpu m hm _ (K.cpuok (m + 1) t ht.1 ht.2.1).2] at this; omega
    refine ⟨ht.1, hpm, ?_⟩
    by_cases hse : (ρ (m + 1)).seen t = (ρ m).seen t
    · rw [← hse, ← hep]; exact ht.2.2
    · rcases seen_step E hst hse with ⟨h, _⟩ | ⟨hp, _⟩
      · have := ht.2.2; rw [h, hep] at this; omega
      · exact absurd hp hpm
  obtain ⟨n3, hn3, hb3, h3⟩ := settle (S := UT) (b := T) utA (List.range C.nt)
    (fun t ht => List.mem_range.2 ht.1) T
  refine ⟨n3, hb3, fun m hm t ht hp => Classical.byContradiction fun hne => ?_⟩
  have hu : UT m t := ⟨ht, hp, Nat.lt_of_le_of_ne ((K.inv m).ep.seen_le t) hne⟩
  have hu3 : UT n3 t := anti_from (S := UT) (b := T) utA hb3 hm hu
  have hall : ∀ k, n3 ≤ k → UT k t := fun k hk => keep_all (S := UT) h3 hk hu3
  refine K.pend_false (m0 := n3) (u := t) (c := (ρ n3).cpu t) (by omega) ht (fun k hk => ?_)
  refine ⟨(hall k hk).2.1, ?_, (hall k hk).2.2⟩
  induction k with
  | zero => have : n3 = 0 := by omega
            subst this; rfl
  | succ k ih =>
    by_cases hk' : n3 = k + 1
    · subst hk'; rfl
    · have hk2 := hall k (by omega)
      rw [(K.stay (m := k) (by omega) ht hk2.2.1 hk2.2.2).2]; exact ih (by omega)

/-- The handshake eventually holds for good. -/
theorem hs_ev : ∃ T, n ≤ T ∧ ∀ m, T ≤ m → (ρ m).hsDone C := by
  obtain ⟨T1, h1⟩ := ev_all (P := fun c m => (ρ m).cseen c = (ρ m).ep) C.nc (fun c hc => by
    obtain ⟨T, _, hT⟩ := K.cpu_ev hc; exact ⟨T, hT⟩)
  obtain ⟨T2, h2, h2'⟩ := K.thr_ev (T := max n T1) (by omega)
    (fun m hm c hc => h1 m (by omega) c hc)
  exact ⟨T2, by omega, fun m hm => ⟨fun t ht hp => h2' m hm t ht hp,
    fun c hc => h1 m (by omega) c hc⟩⟩

end HCtx

/-- `hs_ends` over a run on which `JH` holds and whose steps from `n` on are base steps outside
tracing (for the worker system, `StepMW.base_off_trace`). -/
theorem hs_endsJ (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {ρ : Nat → St} {n : Nat}
    (hJ : ∀ m, JH C (ρ m)) (hS : ∀ m, n ≤ m → (ρ m).cp ≠ .trace → ∃ l, Step C D (ρ m) l (ρ (m + 1)))
    (F : HFair C D ρ) (hP : Prio C ρ) (hD : DFin ρ)
    (h : (ρ n).cp = .h1wait) : ∃ m, n ≤ m ∧ (ρ m).cp = .trace := by
  refine Classical.byContradiction fun hn => ?_
  have hw : ∀ m, n ≤ m → (ρ m).cp = .h1wait ∧ (ρ (m + 1)).ep = (ρ m).ep := by
    intro m hm
    induction m with
    | zero =>
      have : n = 0 := by omega
      subst this
      obtain ⟨_, hs⟩ := hS 0 (by omega) (by rw [h]; decide)
      exact ⟨h, (h1_cp (hJ _).inv.ep hs h).2⟩
    | succ m ih =>
      by_cases hk : n = m + 1
      · subst hk; obtain ⟨_, hs⟩ := hS (m + 1) (by omega) (by rw [h]; decide)
        exact ⟨h, (h1_cp (hJ _).inv.ep hs h).2⟩
      · have hcp := (ih (by omega)).1
        obtain ⟨_, hs⟩ := hS m (by omega) (by rw [hcp]; decide)
        have hcp' : (ρ (m + 1)).cp = .h1wait := by
          rcases (h1_cp (hJ _).inv.ep hs hcp).1 with h' | h'
          · exact h'
          · exact absurd ⟨m + 1, by omega, h'⟩ hn
        obtain ⟨_, hs'⟩ := hS (m + 1) (by omega) (by rw [hcp']; decide)
        exact ⟨hcp', (h1_cp (hJ _).inv.ep hs' hcp').2⟩
  have K : HCtx C D ρ n := ⟨hf4, hf5, hnc, hJ, fun m hm => hS m hm (by rw [(hw m hm).1]; decide), F, hP,
    hD, fun m hm => (hw m hm).2⟩
  obtain ⟨T, hT, hs⟩ := K.hs_ev
  obtain ⟨k, hk, hc⟩ := wf_ev F.h1c (T := T) (fun m hm => ⟨(hw m (by omega)).1, hs m hm⟩)
  exact hn ⟨k + 1, by omega, hc⟩

/-- **The first handshake ends** (conditional on P21 as `Prio`; under the weaker rules see
`hsF_ends`, finitely many starts, and `hsB_ends`, at most `k` starts). -/
theorem hs_ends (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {ρ : Nat → St}
    (hr : Run C D ρ) (F : HFair C D ρ) (hP : Prio C ρ) (hD : DFin ρ) {n : Nat}
    (h : (ρ n).cp = .h1wait) : ∃ m, n ≤ m ∧ (ρ m).cp = .trace :=
  hs_endsJ hf4 hf5 hnc (fun m => JH.ofReach hf4 hf5 hnc (Run.reach hr m)) (fun m _ _ => hr.2 m) F hP hD h

/-- `hs3_ends` over a run as in `hs_endsJ`. -/
theorem hs3_endsJ (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {ρ : Nat → St} {n : Nat}
    (hJ : ∀ m, JH C (ρ m)) (hS : ∀ m, n ≤ m → (ρ m).cp ≠ .trace → ∃ l, Step C D (ρ m) l (ρ (m + 1)))
    (F : HFair C D ρ) (hP : Prio C ρ) (hD : DFin ρ)
    (h : (ρ n).cp = .h3wait) : ∃ m, n ≤ m ∧ (ρ m).cp = .copy := by
  refine Classical.byContradiction fun hn => ?_
  have hw : ∀ m, n ≤ m → (ρ m).cp = .h3wait ∧ (ρ (m + 1)).ep = (ρ m).ep := by
    intro m hm
    induction m with
    | zero =>
      have : n = 0 := by omega
      subst this
      obtain ⟨_, hs⟩ := hS 0 (by omega) (by rw [h]; decide)
      exact ⟨h, (h3_cp (hJ _).inv.ep hs h).2⟩
    | succ m ih =>
      by_cases hk : n = m + 1
      · subst hk; obtain ⟨_, hs⟩ := hS (m + 1) (by omega) (by rw [h]; decide)
        exact ⟨h, (h3_cp (hJ _).inv.ep hs h).2⟩
      · have hcp := (ih (by omega)).1
        obtain ⟨_, hs⟩ := hS m (by omega) (by rw [hcp]; decide)
        have hcp' : (ρ (m + 1)).cp = .h3wait := by
          rcases (h3_cp (hJ _).inv.ep hs hcp).1 with h' | h'
          · exact h'
          · exact absurd ⟨m + 1, by omega, h'⟩ hn
        obtain ⟨_, hs'⟩ := hS (m + 1) (by omega) (by rw [hcp']; decide)
        exact ⟨hcp', (h3_cp (hJ _).inv.ep hs' hcp').2⟩
  have K : HCtx C D ρ n := ⟨hf4, hf5, hnc, hJ, fun m hm => hS m hm (by rw [(hw m hm).1]; decide), F, hP,
    hD, fun m hm => (hw m hm).2⟩
  obtain ⟨T, hT, hs⟩ := K.hs_ev
  obtain ⟨k, hk, hc⟩ := wf_ev F.h3c (T := T) (fun m hm => ⟨(hw m (by omega)).1, hs m hm⟩)
  exact hn ⟨k + 1, by omega, hc⟩

/-- **The second handshake ends** (conditional on P21 as `Prio`; under the weaker rules see
`hs3F_ends`, finitely many starts, and `hs3B_ends`, at most `k` starts). -/
theorem hs3_ends (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {ρ : Nat → St}
    (hr : Run C D ρ) (F : HFair C D ρ) (hP : Prio C ρ) (hD : DFin ρ) {n : Nat}
    (h : (ρ n).cp = .h3wait) : ∃ m, n ≤ m ∧ (ρ m).cp = .copy :=
  hs3_endsJ hf4 hf5 hnc (fun m => JH.ofReach hf4 hf5 hnc (Run.reach hr m)) (fun m _ _ => hr.2 m) F hP hD h

end Binman
