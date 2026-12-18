import Binman.Handshake

/-!
# The handshakes end under a bounded priority rule

Weaker forms of P21. `FPrio`: during one handshake (a stretch of the run where the epoch does
not change), each CPU sees finitely many starts while an acknowledgement is pending on it (a
start: an idle context on the CPU begins an operation, or a thread on it parks, exits or
migrates). `BPrio k`: at most `k` such starts per CPU and handshake; it implies `FPrio`
(`fprio_of_bprio`), and `Prio` implies `BPrio 0` (`bprio_of_prio`). Under `FPrio` both handshakes
end (`hsF_ends`, `hs3F_ends`): after the last start the run follows `Prio`, and `hs_ends`
applies to the rest of the run.
-/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

noncomputable section

/-- The number of steps `j` with `n ≤ j < m` at which `P` holds. -/
def cntF (P : Nat → Prop) (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cntF P n m + (if n ≤ m ∧ P m then 1 else 0)

theorem cntF_mono (P : Nat → Prop) (n : Nat) {m m' : Nat} (h : m ≤ m') : cntF P n m ≤ cntF P n m' := by
  induction m' with
  | zero => have : m = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ m' ih =>
    by_cases hm : m = m' + 1
    · subst hm; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- A bounded count means finitely many occurrences. -/
theorem cntF_fin {P : Nat → Prop} {n k : Nat} (h : ∀ m, cntF P n m ≤ k) :
    ∃ N, n ≤ N ∧ ∀ m, N ≤ m → ¬ P m := by
  refine Classical.byContradiction fun hn => ?_
  have inf : ∀ N, n ≤ N → ∃ m, N ≤ m ∧ P m := fun N hN =>
    Classical.byContradiction fun h' => hn ⟨N, hN, fun m hm hp => h' ⟨m, hm, hp⟩⟩
  have grow : ∀ j, ∃ m, j ≤ cntF P n m := by
    intro j
    induction j with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm', hp⟩ := inf (max m n) (by omega)
      refine ⟨m' + 1, ?_⟩
      have h1 := cntF_mono P n (show m ≤ m' by omega)
      show j + 1 ≤ cntF P n m' + (if n ≤ m' ∧ P m' then 1 else 0)
      rw [if_pos ⟨by omega, hp⟩]; omega
  obtain ⟨m, hm⟩ := grow (k + 1)
  have := h m; omega

/-- A context on CPU `c`, while an acknowledgement is pending there, starts an operation (or its
thread parks, exits or migrates) at step `m`. -/
def Start (C : Cfg) (ρ : Nat → St) (c m : Nat) : Prop :=
  ∃ t h, t < C.nt ∧ ¬ (ρ m).parked t ∧ (ρ m).cpu t = c ∧ PendOn C (ρ m) c ∧
    (ρ m).pc t h = .idle ∧
    ¬ ((ρ (m + 1)).pc t h = .idle ∧ ¬ (ρ (m + 1)).parked t ∧ (ρ (m + 1)).cpu t = (ρ m).cpu t)

/-- The bounded priority rule: during one handshake (a stretch with a fixed epoch), at most
`k` starts happen on each CPU while an acknowledgement is pending on it. -/
def BPrio (C : Cfg) (k : Nat) (ρ : Nat → St) : Prop :=
  ∀ n, (∀ m, n ≤ m → (ρ (m + 1)).ep = (ρ m).ep) → ∀ c m, cntF (Start C ρ c) n m ≤ k

/-- The weakest form: during one handshake, each CPU sees finitely many starts while an
acknowledgement is pending on it. -/
def FPrio (C : Cfg) (ρ : Nat → St) : Prop :=
  ∀ n, (∀ m, n ≤ m → (ρ (m + 1)).ep = (ρ m).ep) → ∀ c, ∃ N, n ≤ N ∧ ∀ m, N ≤ m → ¬ Start C ρ c m

theorem fprio_of_bprio {k : Nat} {ρ : Nat → St} (h : BPrio C k ρ) : FPrio C ρ :=
  fun n he c => cntF_fin (h n he c)

/-- `Prio` implies the bounded rule with `k = 0`. The converse fails: `BPrio` constrains only
stretches whose epoch stays fixed from `n` on. -/
theorem bprio_of_prio {ρ : Nat → St} (h : Prio C ρ) : BPrio C 0 ρ := by
  intro n _ c m
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    show cntF (Start C ρ c) n m + (if n ≤ m ∧ Start C ρ c m then 1 else 0) ≤ 0
    rw [if_neg]
    · exact ih
    · rintro ⟨_, t, h', ht, hp, hc, hpend, hi, hn⟩
      exact hn (h m t h' ht hp (by rw [hc]; exact hpend) hi)

/-! ## Shifting a run -/

theorem wf_shift {en tk : Nat → Prop} (h : WFair en tk) (N : Nat) :
    WFair (fun m => en (N + m)) (fun m => tk (N + m)) := by
  rintro ⟨a, ha⟩
  have h1 : EvAlw en := ⟨N + a, fun m hm => by
    have : en (N + (m - N)) := ha (m - N) (by omega)
    rwa [show N + (m - N) = m by omega] at this⟩
  intro b
  obtain ⟨m, hm, ht⟩ := h h1 (N + b)
  refine ⟨m - N, by omega, ?_⟩
  show tk (N + (m - N))
  rwa [show N + (m - N) = m by omega]

theorem run_shift {ρ : Nat → St} (hr : Run C D ρ) (N : Nat) : Run C D (fun m => ρ (N + m)) :=
  ⟨Run.reach hr N, fun m => hr.2 (N + m)⟩

theorem hfair_shift {ρ : Nat → St} (F : HFair C D ρ) (N : Nat) :
    HFair C D (fun m => ρ (N + m)) :=
  ⟨fun t h a f j sr x e o => wf_shift (F.sl t h a f j sr x e o) N,
   fun t h a f j sr v w => wf_shift (F.hl t h a f j sr v w) N,
   fun t i ht => wf_shift (F.frC t i ht) N,
   fun t ht => wf_shift (F.ck t ht) N,
   fun c hc => wf_shift (F.cAck c hc) N,
   wf_shift F.h1c N, wf_shift F.h3c N⟩

theorem dfin_shift {ρ : Nat → St} (h : DFin ρ) (N : Nat) : DFin (fun m => ρ (N + m)) :=
  fun m t => h (N + m) t

/-- Under the weak rule, the run follows `Prio` from some point of a handshake on (over `JH`). -/
theorem prio_evJ {ρ : Nat → St} (hJ : ∀ m, JH C (ρ m)) (hB : FPrio C ρ) {n : Nat}
    (he : ∀ m, n ≤ m → (ρ (m + 1)).ep = (ρ m).ep) :
    ∃ N, n ≤ N ∧ Prio C (fun m => ρ (N + m)) := by
  obtain ⟨N, hN⟩ := ev_all (P := fun c m => ¬ Start C ρ c m) C.nc (fun c _ => by
    obtain ⟨N, _, h⟩ := hB n he c; exact ⟨N, h⟩)
  refine ⟨max n N, by omega, fun m t h ht hp hpend hi => ?_⟩
  have hc := ((hJ (max n N + m)).cpu t ht hp).2
  refine Classical.byContradiction fun hn => hN (max n N + m) (by omega) _ hc ?_
  exact ⟨t, h, ht, hp, rfl, hpend, hi, hn⟩

/-- `prio_evJ` on a base run. -/
theorem prio_ev (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc)
    {ρ : Nat → St} (hr : Run C D ρ) (hB : FPrio C ρ) {n : Nat}
    (he : ∀ m, n ≤ m → (ρ (m + 1)).ep = (ρ m).ep) :
    ∃ N, n ≤ N ∧ Prio C (fun m => ρ (N + m)) :=
  prio_evJ (fun m => JH.ofReach hf4 hf5 hnc (Run.reach hr m)) hB he

/-- `hsF_ends` over a run as in `hs_endsJ`. -/
theorem hsF_endsJ (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {ρ : Nat → St} {n : Nat}
    (hJ : ∀ m, JH C (ρ m)) (hS : ∀ m, n ≤ m → (ρ m).cp ≠ .trace → ∃ l, Step C D (ρ m) l (ρ (m + 1)))
    (F : HFair C D ρ) (hB : FPrio C ρ) (hD : DFin ρ)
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
  obtain ⟨N, hN, hP⟩ := prio_evJ hJ hB (fun m hm => (hw m hm).2)
  obtain ⟨m, _, hm⟩ := hs_endsJ hf4 hf5 hnc (n := 0) (fun m => hJ (N + m))
    (fun m _ hc => hS (N + m) (by omega) hc) (hfair_shift F N) hP (dfin_shift hD N)
    (by simpa using (hw N hN).1)
  exact hn ⟨N + m, by omega, hm⟩

/-- **The first handshake ends when, in each handshake, finitely many operations start on a CPU
while an acknowledgement is pending on it.** -/
theorem hsF_ends (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc)
    {ρ : Nat → St} (hr : Run C D ρ) (F : HFair C D ρ) (hB : FPrio C ρ) (hD : DFin ρ) {n : Nat}
    (h : (ρ n).cp = .h1wait) : ∃ m, n ≤ m ∧ (ρ m).cp = .trace :=
  hsF_endsJ hf4 hf5 hnc (fun m => JH.ofReach hf4 hf5 hnc (Run.reach hr m)) (fun m _ _ => hr.2 m) F hB hD h

/-- `hs3F_ends` over a run as in `hs_endsJ`. -/
theorem hs3F_endsJ (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {ρ : Nat → St} {n : Nat}
    (hJ : ∀ m, JH C (ρ m)) (hS : ∀ m, n ≤ m → (ρ m).cp ≠ .trace → ∃ l, Step C D (ρ m) l (ρ (m + 1)))
    (F : HFair C D ρ) (hB : FPrio C ρ) (hD : DFin ρ)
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
  obtain ⟨N, hN, hP⟩ := prio_evJ hJ hB (fun m hm => (hw m hm).2)
  obtain ⟨m, _, hm⟩ := hs3_endsJ hf4 hf5 hnc (n := 0) (fun m => hJ (N + m))
    (fun m _ hc => hS (N + m) (by omega) hc) (hfair_shift F N) hP (dfin_shift hD N)
    (by simpa using (hw N hN).1)
  exact hn ⟨N + m, by omega, hm⟩

/-- **The second handshake ends under the same rule.** -/
theorem hs3F_ends (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc)
    {ρ : Nat → St} (hr : Run C D ρ) (F : HFair C D ρ) (hB : FPrio C ρ) (hD : DFin ρ) {n : Nat}
    (h : (ρ n).cp = .h3wait) : ∃ m, n ≤ m ∧ (ρ m).cp = .copy :=
  hs3F_endsJ hf4 hf5 hnc (fun m => JH.ofReach hf4 hf5 hnc (Run.reach hr m)) (fun m _ _ => hr.2 m) F hB hD h

/-- The first handshake ends under the bounded priority rule, for any bound `k`. -/
theorem hsB_ends (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {k : Nat}
    {ρ : Nat → St} (hr : Run C D ρ) (F : HFair C D ρ) (hB : BPrio C k ρ) (hD : DFin ρ) {n : Nat}
    (h : (ρ n).cp = .h1wait) : ∃ m, n ≤ m ∧ (ρ m).cp = .trace :=
  hsF_ends hf4 hf5 hnc hr F (fprio_of_bprio hB) hD h

/-- The second handshake ends under the bounded priority rule, for any bound `k`. -/
theorem hs3B_ends (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {k : Nat}
    {ρ : Nat → St} (hr : Run C D ρ) (F : HFair C D ρ) (hB : BPrio C k ρ) (hD : DFin ρ) {n : Nat}
    (h : (ρ n).cp = .h3wait) : ∃ m, n ≤ m ∧ (ρ m).cp = .copy :=
  hs3F_ends hf4 hf5 hnc hr F (fprio_of_bprio hB) hD h

end

end Binman
