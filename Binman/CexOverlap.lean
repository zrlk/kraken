import Binman.Handshake
import Binman.Witness

/-!
# Counterexample (liveness): the handshake starved under strong fairness

Design: F4 and F5 on. Three threads, two CPUs. Thread 0 allocates object 1 and rebinds it
into closure 0 of CPU 0; the handlers of threads 1 and 2 (both on CPU 0) read the closure, so
all three hold object 1. Thread 0 parks; a cycle starts; thread 0 resumes on CPU 1 (flipped by
the resume), allocates object 2 (coloured with the new epoch) and stores it into field 0 of
object 1. Threads 1 and 2 stay on CPU 0 with the old mask. Thread 1 loads field 0 of object 1:
the new colour fails its fast path. Then, forever, the two threads interleave their loads so
that one of them is always inside its slow path or heal:

* thread 2 loads (slow path), thread 1 finishes (slow path, heal), thread 1 loads again;
* thread 2 finishes (slow path, heal).

The checkpoint of a thread on CPU 0 needs every context on CPU 0 idle, so it is never enabled:
strong fairness of `ck` and of `cAck` holds (vacuously), the run is weakly fair to every step
`hs_ends` uses (`HFair`), every frontier is finite, and still the first handshake never ends.
What fails is the priority rule `Prio` (P21): it forbids thread 2's load while thread 1's
checkpoint is pending.
-/

namespace Binman
namespace CexOverlap

open Classical

noncomputable section

def C : Cfg := { nt := 3, nc := 2, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

theorem lt3 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ u, u < 3 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

theorem lt2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ u, u < 2 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0
  | 1, _ => exact h1

def o1 : St := alSt C D init 0 0 1
def o2 : St :=
  let c := o1.cpu 0
  let s1 := healToBuf C o1 (fun r => r = o1.slot 0 0 ∨ r = o1.cl c 0) c
  { s1 with
    cl := upd o1.cl c (upd (o1.cl c) 0 (o1.healR (o1.slot 0 0)))
    slot := upd o1.slot 0 (upd (o1.slot 0) 1 (o1.healR (o1.cl c 0))) }
def o3 : St := { o2 with slot := upd o2.slot 1 (upd (o2.slot 1) 0 (o2.cl (o2.cpu 1) 0)) }
def o4 : St := { o3 with slot := upd o3.slot 2 (upd (o3.slot 2) 0 (o3.cl (o3.cpu 2) 0)) }
def o5 : St := { o4 with parked := upd o4.parked 0 True }
def o6 : St := { o5 with ep := o5.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def o7 : St := ckSt C { o6 with parked := upd o6.parked 0 False, cpu := upd o6.cpu 0 1 } 0
  (fun _ => False)
def o8 : St := alSt C D o7 0 1 2
def o9 : St := { o8 with fld := upd o8.fld 1 (upd (o8.fld 1) 0 (o8.slot 0 1)) }
def o10 : St := ldSt o9 1 false 1 0 1 (o9.slot 1 0)

macro "ovx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
  Witness.fwdR_eq, Witness.fwdOf_moved, Witness.fwdOf_untouched, Witness.fwdOf_pinned,
  Witness.fwdOf_ite, Witness.healR_null, Witness.healR_ptr', upd, init, C, D, alSt, ldSt,
  ckSt, ackSt, healToBuf, healToQ, pinSet, pushSet, isMark, colOf,
  Witness.good_null, Witness.good_ptr, Witness.healR_ite, Witness.good_ite, Witness.ite_eq',
  Witness.upd_upd_same, Witness.upd_upd_swap, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10])

macro "ovy" : tactic => `(tactic| (ovx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : Reach C D o1 :=
  .step .init (Step.al init 0 0 1 (by ovx) (by ovx) (by ovx) (by intro u; simp [C]; omega))
theorem r2 : Reach C D o2 := .step r1 (Step.rb o1 0 0 0 1 (by ovx) (by ovx) (by ovx))
theorem r3 : Reach C D o3 := .step r2 (Step.rc o2 1 0 0 (by ovx) (by ovx))
theorem r4 : Reach C D o4 := .step r3 (Step.rc o3 2 0 0 (by ovx) (by ovx))
theorem r5 : Reach C D o5 := .step r4 (Step.pk o4 0 (by ovx))
theorem r6 : Reach C D o6 :=
  .step r5 (Step.h1 o5 (by ovx) ⟨lt3 (by ovx) (by ovx) (by ovx), lt2 (by ovx) (by ovx)⟩ (by ovy))
theorem r7 : Reach C D o7 := by
  have h := Step.res (C := C) (D := D) o6 0 1 (fun _ => False) (by ovx) (by ovx) (by ovx)
    (by ovx) (by ovx) (lt3 (by ovx) (by ovx) (by ovx)) (by ovx)
  dsimp only at h
  rw [if_pos (by ovx)] at h
  exact .step r6 h
theorem r8 : Reach C D o8 :=
  .step r7 (Step.al o7 0 1 2 (by ovx) (by ovx) (by ovx) (by intro u; simp [C]; omega))
theorem r9 : Reach C D o9 :=
  .step r8 (Step.st o8 0 false 0 0 1 1 1 1 (by ovx) (by ovx) (by ovx) (by ovx) (by ovx))
theorem r10 : Reach C D o10 :=
  .step r9 (Step.ld o9 1 false 0 0 1 1 0 1 (by ovx) (by ovx) (by ovx) (by ovx))


/-- The state at the start of a period: thread 1 is in its slow path, thread 2 is idle. -/
def P (x : St) : Prop :=
  x.ep = 1 ∧ x.cp = .h1wait ∧ x.seen 0 = 1 ∧ x.seen 1 = 0 ∧ x.seen 2 = 0 ∧ x.cseen 0 = 0 ∧
    x.cpu 0 = 1 ∧ x.cpu 1 = 0 ∧ x.cpu 2 = 0 ∧ ¬ x.parked 0 ∧ ¬ x.parked 1 ∧ ¬ x.parked 2 ∧
    x.pc 1 false = .slow 1 0 1 (.ptr 1 0 1) (.ptr 2 1 2) ∧ x.pc 2 false = .idle ∧
    (∀ t, t ≠ 1 → t ≠ 2 → x.pc t false = .idle) ∧ (∀ t, x.pc t true = .idle) ∧
    (∀ t i, ¬ x.deep t i) ∧ x.slot 1 0 = .ptr 1 0 1 ∧ x.slot 2 0 = .ptr 1 0 1 ∧
    x.fld 1 0 = .ptr 2 1 2 ∧ x.rs 2 = .untouched

theorem P10 : P o10 := by
  refine ⟨by ovy, by ovy, by ovy, by ovy, by ovy, by ovy, by ovy, by ovy, by ovy, by ovy, by ovy,
    by ovy, by ovy, by ovy, ?_, ?_, ?_, by ovy, by ovy, by ovy, by ovy⟩
  · intro t h1 h2; ovy
  · intro t; by_cases a : t = 1
    · subst a; ovx
    · ovx; rw [if_neg a]
  · intro t i; ovy

/-- The period. -/
def nx : Nat → St → St
  | 0, s => ldSt s 2 false 1 0 1 (s.slot 2 0)
  | 1, s => slSt C s 1 false 1 0 1 (.ptr 1 0 1) 2 1 2
  | 2, s => hlSt s 1 false 1 0 1 (.ptr 2 1 2) (.ptr 2 1 2)
  | 3, s => ldSt s 1 false 1 0 1 (s.slot 1 0)
  | 4, s => slSt C s 2 false 1 0 1 (.ptr 1 0 1) 2 1 2
  | _, s => hlSt s 2 false 1 0 1 (.ptr 2 1 2) (.ptr 2 1 2)

macro "ovz" : tactic => `(tactic| simp_all [stg, nx, ldSt, slSt, hlSt, isMark, upd, St.fwdA,
  Witness.fwdR_eq, Witness.fwdOf_untouched, Witness.good_ptr, colOf, St.ctxOK, St.runs, C, D,
  ckEn, cAckEn])

theorem P_period : ∀ x, P x → P (stg nx 6 x) := by
  intro x ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21⟩
  refine ⟨by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz,
    by ovz, by ovz, by ovz, ?_, ?_, ?_, by ovz, by ovz, by ovz, by ovz⟩
  · intro t ht1 ht2; have := h15 t ht1 ht2; ovz
  · intro t; have := h16 t
    by_cases a : t = 2
    · subst a; ovz
    · by_cases b : t = 1
      · subst b; ovz
      · ovz
  · intro t i; have := h17 t i; ovz

theorem steps : ∀ k x, k < 6 → P x → ∃ l, Step C D (stg nx k x) l (nx k (stg nx k x)) := by
  intro k x hk ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21⟩
  have d2 := h17 2; have d1 := h17 1; have p1 := h16 1; have p2 := h16 2
  match k, hk with
  | 0, _ => exact ⟨_, Step.ld _ 2 false 0 0 1 1 0 1 (by ovz) (by ovz) (by ovz) (by ovz)⟩
  | 1, _ => exact ⟨_, Step.sl _ 1 false 1 0 1 (.ptr 1 0 1) 2 1 2 (by ovz)⟩
  | 2, _ => exact ⟨_, Step.hl _ 1 false 1 0 1 (.ptr 1 0 1) (.ptr 2 1 2) (.ptr 2 1 2) (by ovz)⟩
  | 3, _ => exact ⟨_, Step.ld _ 1 false 0 0 1 1 0 1 (by ovz) (by ovz) (by ovz) (by ovz)⟩
  | 4, _ => exact ⟨_, Step.sl _ 2 false 1 0 1 (.ptr 1 0 1) 2 1 2 (by ovz)⟩
  | 5, _ => exact ⟨_, Step.hl _ 2 false 1 0 1 (.ptr 1 0 1) (.ptr 2 1 2) (.ptr 2 1 2) (by ovz)⟩


/-- The run. -/
def ρ (n : Nat) : St := (sched nx 6 o10 n).2

theorem run : Run C D ρ := sched_run (by decide) P_period P10 r10 steps

theorem at_phase (n : Nat) : ∃ x, P x ∧ ρ n = stg nx (sched nx 6 o10 n).1 x :=
  sched_inv (by decide) P_period P10 n

/-- What holds at every step of the run: nothing is flipped on CPU 0, and one of its two
threads is always inside an operation. -/
theorem always (n : Nat) : (ρ n).cp = .h1wait ∧ (ρ n).ep = 1 ∧ (ρ n).seen 0 = 1 ∧
    (ρ n).seen 1 = 0 ∧ (ρ n).cpu 0 = 1 ∧ (ρ n).cpu 1 = 0 ∧ (ρ n).cpu 2 = 0 ∧
    ¬ (ρ n).parked 0 ∧ ¬ (ρ n).parked 1 ∧ (∀ t i, ¬ (ρ n).deep t i) ∧
    ((ρ n).pc 1 false ≠ .idle ∨ (ρ n).pc 2 false ≠ .idle) := by
  obtain ⟨x, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21⟩, he⟩ := at_phase n
  have hk := sched_lt (nx := nx) (x0 := o10) (by decide : 0 < 6) n
  rw [he]
  generalize (sched nx 6 o10 n).1 = k at hk
  match k, hk with
  | 0, _ => exact ⟨by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz,
      fun t i => by have := h17 t i; ovz, .inl (by ovz)⟩
  | 1, _ => exact ⟨by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz,
      fun t i => by have := h17 t i; ovz, .inl (by ovz)⟩
  | 2, _ => exact ⟨by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz,
      fun t i => by have := h17 t i; ovz, .inl (by ovz)⟩
  | 3, _ => exact ⟨by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz,
      fun t i => by have := h17 t i; ovz, .inr (by ovz)⟩
  | 4, _ => exact ⟨by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz,
      fun t i => by have := h17 t i; ovz, .inl (by ovz)⟩
  | 5, _ => exact ⟨by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz, by ovz,
      fun t i => by have := h17 t i; ovz, .inl (by ovz)⟩

/-- No checkpoint is ever enabled. -/
theorem no_ck (n t : Nat) : ¬ ckEn C (ρ n) t := by
  obtain ⟨_, hep, hs0, _, _, hc1, hc2, _, _, _, hb⟩ := always n
  rintro ⟨ht, _, _, hi0, _, hlt, _, hall⟩
  match t, (show t < 3 from ht) with
  | 0, _ => rw [hs0, hep] at hlt; omega
  | 1, _ =>
    rcases hb with h | h
    · exact h hi0
    · exact h (hall 2 (by decide) (by rw [hc2, hc1])).1
  | 2, _ =>
    rcases hb with h | h
    · exact h (hall 1 (by decide) (by rw [hc1, hc2])).1
    · exact h hi0

/-- No CPU acknowledgement is ever enabled. -/
theorem no_ack (n c : Nat) : ¬ cAckEn C (ρ n) c := by
  obtain ⟨_, _, _, _, hc0, hc1, _, hp0, hp1, _, _⟩ := always n
  rintro ⟨hc, hall⟩
  match c, (show c < 2 from hc) with
  | 0, _ => exact hall 1 (by decide) hp1 hc1
  | 1, _ => exact hall 0 (by decide) hp0 hc0

theorem no_hs (n : Nat) : ¬ (ρ n).hsDone C := fun h => by
  obtain ⟨_, hep, _, hs1, _, _, _, _, hp1, _, _⟩ := always n
  have := h.1 1 (by decide) hp1; rw [hs1, hep] at this; omega

/-- Every context is idle infinitely often. -/
theorem idle_inf (t : Nat) (h : Bool) : InfOft (fun n => (ρ n).pc t h = .idle) := by
  intro n0
  by_cases h1 : t = 1 ∧ h = false
  · obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨n, hn, hp⟩ := sched_phase (nx := nx) (x0 := o10) (by decide : 0 < 6)
      (by decide : 3 < 6) n0
    refine ⟨n, hn, ?_⟩
    obtain ⟨x, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21⟩, he⟩ := at_phase n
    rw [he, hp]; ovz
  · obtain ⟨n, hn, hp⟩ := sched_phase (nx := nx) (x0 := o10) (by decide : 0 < 6)
      (by decide : 0 < 6) n0
    refine ⟨n, hn, ?_⟩
    obtain ⟨x, ⟨h1', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21⟩, he⟩ := at_phase n
    rw [he, hp]
    show x.pc t h = .idle
    cases h
    · by_cases ht2 : t = 2
      · subst ht2; exact h14
      · exact h15 t (fun e => h1 ⟨e, rfl⟩) ht2
    · exact h16 t

/-- **Counterexample (the handshake under strong fairness).** An infinite run from a reachable
state that is weakly fair to every step the handshake theorem uses (`HFair`), strongly fair to
the checkpoint and the CPU acknowledgement, with finite frontiers, in which the first handshake
never ends. Only the priority rule `Prio` (P21) is violated. -/
theorem overlap :
    Run C D ρ ∧ HFair C D ρ ∧
    (∀ t, SFair (fun n => ckEn C (ρ n) t) (fun n => (ρ (n + 1)).seen t = (ρ (n + 1)).ep)) ∧
    (∀ c, SFair (fun n => cAckEn C (ρ n) c) (fun n => (ρ (n + 1)).cseen c = (ρ (n + 1)).ep)) ∧
    DFin ρ ∧ 0 < C.nc ∧ ∀ n, (ρ n).cp = .h1wait := by
  refine ⟨run, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, by decide, fun n => (always n).1⟩
  · intro t h a f j sr x e o
    exact wfair_of_inf_dis (fun n0 => let ⟨m, hm, hi⟩ := idle_inf t h n0
      ⟨m, hm, by show ¬ _ = _; dsimp only at hi; rw [hi]; simp⟩)
  · intro t h a f j sr v w
    exact wfair_of_inf_dis (fun n0 => let ⟨m, hm, hi⟩ := idle_inf t h n0
      ⟨m, hm, by show ¬ _ = _; dsimp only at hi; rw [hi]; simp⟩)
  · intro t i _
    exact wfair_of_inf_dis (fun n0 => ⟨n0, Nat.le_refl _, (always n0).2.2.2.2.2.2.2.2.2.1 t i⟩)
  · intro t _; exact wfair_of_inf_dis (fun n0 => ⟨n0, Nat.le_refl _, no_ck n0 t⟩)
  · intro c _; exact wfair_of_inf_dis (fun n0 => ⟨n0, Nat.le_refl _, no_ack n0 c⟩)
  · exact wfair_of_inf_dis (fun n0 => ⟨n0, Nat.le_refl _, fun h => no_hs n0 h.2⟩)
  · exact wfair_of_inf_dis (fun n0 => ⟨n0, Nat.le_refl _, fun h => by
      rw [(always n0).1] at h; exact absurd h.1 (by simp)⟩)
  · intro t hinf; obtain ⟨m, _, h⟩ := hinf 0; exact absurd h (no_ck m t)
  · intro c hinf; obtain ⟨m, _, h⟩ := hinf 0; exact absurd h (no_ack m c)
  · intro n t; exact ⟨0, fun i _ => (always n).2.2.2.2.2.2.2.2.2.1 t i⟩

end

end CexOverlap
end Binman
