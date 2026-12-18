import Binman.Model

/-!
# Runs and fairness

Infinite runs of a step relation, and the two fairness conditions on an action, given by its
enabling condition `en` and its occurrence `tk` along a run (both indexed by the step number):

* weak fairness: an action enabled from some point on, continuously, occurs infinitely often;
* strong fairness: an action enabled infinitely often occurs infinitely often.

A run is built from a periodic schedule: a list of `p` state transformers applied in turn
(`sched`); `sched_run` reduces "every consecutive pair is a step" to one obligation per
transformer, over a state predicate preserved by one period.
-/

namespace Binman

open Classical

noncomputable section

/-- `P` holds infinitely often. -/
def InfOft (P : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ P m

/-- `P` holds from some point on. -/
def EvAlw (P : Nat → Prop) : Prop := ∃ n, ∀ m, n ≤ m → P m

/-- Weak fairness of an action enabled when `en`, occurring when `tk`. -/
def WFair (en tk : Nat → Prop) : Prop := EvAlw en → InfOft tk

/-- Strong fairness of an action enabled when `en`, occurring when `tk`. -/
def SFair (en tk : Nat → Prop) : Prop := InfOft en → InfOft tk

/-- An action disabled infinitely often satisfies weak fairness, whatever happens. -/
theorem wfair_of_inf_dis {en tk : Nat → Prop} (h : InfOft (fun n => ¬ en n)) : WFair en tk := by
  rintro ⟨n, hn⟩
  obtain ⟨m, hm, hne⟩ := h n
  exact absurd (hn m hm) hne

/-- An action enabled infinitely often that never occurs violates strong fairness. -/
theorem not_sfair {en tk : Nat → Prop} (he : InfOft en) (ht : ∀ n, ¬ tk n) : ¬ SFair en tk := by
  intro h
  obtain ⟨m, _, hm⟩ := h he 0
  exact ht m hm

/-- An infinite run of the relation `R` from a state satisfying `I`. -/
def RunR (R : St → St → Prop) (I : St → Prop) (ρ : Nat → St) : Prop :=
  I (ρ 0) ∧ ∀ n, R (ρ n) (ρ (n + 1))

/-- An infinite run of the model from a reachable state. -/
def Run (C : Cfg) (D : Design) (ρ : Nat → St) : Prop :=
  RunR (fun s s' => ∃ l, Step C D s l s') (Reach C D) ρ

/-- The premises of the checkpoint `ck` of thread `t` (they do not depend on `Dp`). -/
def ckEn (C : Cfg) (s : St) (t : Nat) : Prop :=
  t < C.nt ∧ ¬ s.parked t ∧ s.cpu t < C.nc ∧ s.pc t false = .idle ∧ s.pc t true = .idle ∧
    s.seen t < s.ep ∧ (∀ i, ¬ s.deep t i) ∧
    (∀ u, u < C.nt → s.cpu u = s.cpu t → s.pc u false = .idle ∧ s.pc u true = .idle)

/-- The premises of the CPU acknowledgement `cAck` of CPU `c`. -/
def cAckEn (C : Cfg) (s : St) (c : Nat) : Prop :=
  c < C.nc ∧ ∀ u, u < C.nt → ¬ s.parked u → s.cpu u ≠ c

/-- The premises of the end of the final round `rE5`. -/
def rE5En (C : Cfg) (D : Design) (s : St) : Prop :=
  D.f5 = true ∧ s.rstage = 2 ∧ (∀ t, t < C.nt → s.rack t) ∧
    (∀ c, c < C.nc → s.cnt c = s.r0 c) ∧ s.ccnt = s.rc0 ∧ s.sc = none

/-! ## Periodic schedules -/

/-- The first `k` transformers of a period, applied in turn. -/
def stg (nx : Nat → St → St) : Nat → St → St
  | 0, x => x
  | k + 1, x => nx k (stg nx k x)

/-- The schedule: position in the period and state. -/
def sched (nx : Nat → St → St) (p : Nat) (x0 : St) : Nat → Nat × St
  | 0 => (0, x0)
  | n + 1 => ((if (sched nx p x0 n).1 + 1 = p then 0 else (sched nx p x0 n).1 + 1),
      nx (sched nx p x0 n).1 (sched nx p x0 n).2)

variable {nx : Nat → St → St} {p : Nat} {x0 : St}

theorem sched_lt (hp : 0 < p) : ∀ n, (sched nx p x0 n).1 < p := by
  intro n
  induction n with
  | zero => exact hp
  | succ n ih =>
    show (if (sched nx p x0 n).1 + 1 = p then 0 else (sched nx p x0 n).1 + 1) < p
    split <;> omega

theorem sched_next {n k : Nat} (h : (sched nx p x0 n).1 = k) (hk : k + 1 < p) :
    (sched nx p x0 (n + 1)).1 = k + 1 := by
  show (if (sched nx p x0 n).1 + 1 = p then 0 else (sched nx p x0 n).1 + 1) = k + 1
  rw [h, if_neg (by omega)]

theorem sched_from0 {m : Nat} (h : (sched nx p x0 m).1 = 0) :
    ∀ i, i < p → (sched nx p x0 (m + i)).1 = i := by
  intro i
  induction i with
  | zero => intro _; exact h
  | succ i ih => intro hi; exact sched_next (ih (by omega)) hi

theorem sched_phase0 (hp : 0 < p) : InfOft (fun n => (sched nx p x0 n).1 = 0) := by
  suffices H : ∀ d n, p - (sched nx p x0 n).1 = d → ∃ m, n ≤ m ∧ (sched nx p x0 m).1 = 0 from
    fun n => H _ n rfl
  intro d
  induction d with
  | zero => intro n hd; have := sched_lt (nx := nx) (x0 := x0) hp n; omega
  | succ d ih =>
    intro n hd
    by_cases h0 : (sched nx p x0 n).1 = 0
    · exact ⟨n, Nat.le_refl _, h0⟩
    · have hs : (sched nx p x0 (n + 1)).1 =
          if (sched nx p x0 n).1 + 1 = p then 0 else (sched nx p x0 n).1 + 1 := rfl
      by_cases h1 : (sched nx p x0 n).1 + 1 = p
      · rw [if_pos h1] at hs; exact ⟨n + 1, Nat.le_succ _, hs⟩
      · rw [if_neg h1] at hs
        obtain ⟨m, hm, hm0⟩ := ih (n + 1) (by omega)
        exact ⟨m, by omega, hm0⟩

/-- Every phase `i < p` recurs. -/
theorem sched_phase (hp : 0 < p) {i : Nat} (hi : i < p) :
    InfOft (fun n => (sched nx p x0 n).1 = i) := by
  intro n
  obtain ⟨m, hm, h0⟩ := sched_phase0 (nx := nx) (x0 := x0) hp n
  exact ⟨m + i, by omega, sched_from0 h0 i hi⟩

theorem sched_inv (hp : 0 < p) {P : St → Prop} (hP : ∀ x, P x → P (stg nx p x)) (h0 : P x0) :
    ∀ n, ∃ x, P x ∧ (sched nx p x0 n).2 = stg nx (sched nx p x0 n).1 x := by
  intro n
  induction n with
  | zero => exact ⟨x0, h0, rfl⟩
  | succ n ih =>
    obtain ⟨x, hx, he⟩ := ih
    have hk := sched_lt (nx := nx) (x0 := x0) hp n
    have h2 : (sched nx p x0 (n + 1)).2 = nx (sched nx p x0 n).1 (sched nx p x0 n).2 := rfl
    have h1 : (sched nx p x0 (n + 1)).1 =
        if (sched nx p x0 n).1 + 1 = p then 0 else (sched nx p x0 n).1 + 1 := rfl
    rw [h2, h1, he]
    generalize (sched nx p x0 n).1 = k at hk ⊢
    by_cases hk1 : k + 1 = p
    · rw [if_pos hk1]
      refine ⟨stg nx p x, hP x hx, ?_⟩
      subst hk1; rfl
    · rw [if_neg hk1]
      exact ⟨x, hx, rfl⟩

/-- A periodic schedule is a run, given one step obligation per transformer. -/
theorem sched_run (hp : 0 < p) {P : St → Prop} (hP : ∀ x, P x → P (stg nx p x)) (h0 : P x0)
    {R : St → St → Prop} {I : St → Prop} (hI : I x0)
    (hS : ∀ k x, k < p → P x → R (stg nx k x) (nx k (stg nx k x))) :
    RunR R I (fun n => (sched nx p x0 n).2) := by
  refine ⟨hI, fun n => ?_⟩
  obtain ⟨x, hx, he⟩ := sched_inv hp hP h0 n
  have h2 : (sched nx p x0 (n + 1)).2 = nx (sched nx p x0 n).1 (sched nx p x0 n).2 := rfl
  show R (sched nx p x0 n).2 (sched nx p x0 (n + 1)).2
  rw [h2, he]
  exact hS _ x (sched_lt hp n) hx

end

end Binman
