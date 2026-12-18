import Binman.Live
import Binman.Witness

/-!
# Counterexample (liveness): every root push counts, and the final round never ends

Design: F4 and F5 on; under the old rule the root treatment bumps its CPU's push counter on
every root heal in a marking epoch, whatever the references healed (`oldHtb`; the model's
`healToBuf` now pushes and counts only non-good, non-null references). The run is in the model
extended with a `rebind` under the old rule (`StepO`). One thread, one CPU, each address its own
region.

The thread allocates object 1 into slot 0; a cycle starts, the thread checkpoints, and the
collector traces object 1, so the queue and the buffer are empty. Then, forever, one period:

* `rS`: the final round starts and reads the counters;
* `rb`: the thread performs a kernel `rebind` of a null closure with a null slot; both get the
  root treatment, nothing is pushed, but the CPU's counter is bumped;
* `rB5`, `rQ5`, `rA5`: the buffer is observed empty, the queue is empty, the thread acknowledges;
* `rX`: the round is abandoned (its end `rE5` is disabled: the counter moved).

The run is infinite, the round reaches its last stage infinitely often with every premise of
`rE5` true except the counter comparison, and marking never ends. Nothing was pushed. The fix
(a root treatment pushes and counts only for a non-good, non-null reference) disables exactly
this: in the model the same round reaches a state where `rE5` is enabled (`fixed`).
-/

namespace Binman
namespace CexLive

open Classical
open Witness (lt1)

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

def l1 : St := alSt C D init 0 0 1
def l2 : St := { l1 with ep := l1.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def l3 : St := ckSt C l2 0 (fun _ => False)
def l4 : St := { l3 with cp := .trace }
def l5 : St := { l4 with q := fun x => l4.q x ∨ l4.buf 0 x, buf := upd l4.buf 0 (fun _ => False) }
def l6 : St := trSt l5 1

macro "lvx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
  Witness.fwdR_eq, Witness.fwdOf_moved, Witness.fwdOf_untouched, Witness.fwdOf_pinned,
  Witness.fwdOf_ite, Witness.healR_null, Witness.healR_ptr', upd, init, C, D, alSt,
  ckSt, ackSt, healToBuf, healToQ, trSt, pinSet, pushSet, isMark, colOf,
  Witness.good_null, Witness.good_ptr, Witness.healR_ite, Witness.good_ite, Witness.ite_eq',
  Witness.upd_upd_same, Witness.upd_upd_swap, l1, l2, l3, l4, l5, l6])

macro "lvy" : tactic => `(tactic| (lvx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : Reach C D l1 :=
  .step .init (Step.al init 0 0 1 (by lvx) (by lvx) (by lvx) (by intro u; simp [C]; omega))
theorem r2 : Reach C D l2 := .step r1 (Step.h1 l1 (by lvx) ⟨lt1 (by lvx), lt1 (by lvx)⟩ (by lvy))
theorem r3 : Reach C D l3 :=
  .step r2 (Step.ck l2 0 (fun _ => False) (by lvx) (by lvx) (by lvx) (by lvx) (by lvx)
    (by lvx) (by lvx) (lt1 (by lvx)))
theorem r4 : Reach C D l4 := .step r3 (Step.h1c l3 (by lvx) ⟨lt1 (by lvx), lt1 (by lvx)⟩)
theorem r5 : Reach C D l5 := .step r4 (Step.fl l4 0 (by lvx))
theorem r6 : Reach C D l6 := .step r5 (Step.tr l5 1 (by lvx) (by lvy) rfl (by lvx))

/-- The state at the start of each period. -/
def P (x : St) : Prop :=
  x.ep = 1 ∧ x.cp = .trace ∧ x.rstage = 0 ∧ (∀ c y, ¬ x.buf c y) ∧ (∀ y, ¬ x.q y) ∧
    x.slot 0 1 = .null ∧ x.cl 0 0 = .null ∧ x.seen 0 = 1 ∧ x.cseen 0 = 1 ∧ ¬ x.parked 0 ∧
    x.cpu 0 = 0 ∧ x.pc 0 false = .idle ∧ x.pc 0 true = .idle ∧ (∀ i, ¬ x.deep 0 i) ∧
    x.sc = none

theorem P6 : P l6 := by
  refine ⟨by lvy, by lvy, by lvy, ?_, ?_, by lvy, by lvy, by lvy, by lvy, by lvy, by lvy, by lvy, by lvy,
    ?_, by lvy⟩
  · intro c y; lvy
  · intro y; lvy
  · intro i; lvy

/-- The root treatment under the old rule: every root treatment in a marking epoch pushes the
targets of all the references healed and bumps the CPU's counter. -/
def oldHtb (s : St) (R : Ref → Prop) (c : Nat) : St :=
  { s with
    rs := fun a => if pinSet C s R a then .pinned else s.rs a
    buf := if isMark s.ep then upd s.buf c (fun x => s.buf c x ∨ pushSet s R x) else s.buf
    cnt := if isMark s.ep then upd s.cnt c (s.cnt c + 1) else s.cnt }

/-- A kernel `rebind` with root treatment `h` (the model's `rb` for `h = healToBuf C`). -/
def rbG (h : St → (Ref → Prop) → Nat → St) (s : St) (t k i j : Nat) : St :=
  let c := s.cpu t
  let s1 := h s (fun r => r = s.slot t i ∨ r = s.cl c k) c
  { s1 with
    cl := upd s.cl c (upd (s.cl c) k (s.healR (s.slot t i)))
    slot := upd s.slot t (upd (s.slot t) j (s.healR (s.cl c k))) }

/-- The model with the old rule: every step of the model, and a `rebind` under the old root
treatment (same premises as `rb`). -/
inductive StepO : St → St → Prop
  | base {s s' : St} {l : Lbl} : Step C D s l s' → StepO s s'
  | rbOld (s : St) (t k i j : Nat) :
      s.ctxOK C t false → ¬ s.deep t i → ¬ s.deep t j → StepO s (rbG oldHtb s t k i j)

/-- The rebind of the period (old rule): thread 0, closure 0, slot 1 into slot 1. -/
def rbSt (s : St) : St := rbG oldHtb s 0 0 1 1

/-- The period: `rS`, `rb`, `rB5`, `rQ5`, `rA5`, `rX`. -/
def nx : Nat → St → St
  | 0, s => { s with rstage := 1, r0 := s.cnt, rc0 := s.ccnt,
                     rack := fun _ => False, rbuf := fun _ => False }
  | 1, s => rbSt s
  | 2, s => { s with rbuf := upd s.rbuf 0 True }
  | 3, s => { s with rstage := 2 }
  | 4, s => { s with rack := upd s.rack 0 True }
  | _, s => { s with rstage := 0 }

/-- The same period in the model (the `rebind` under the model's root treatment). -/
def nxN : Nat → St → St
  | 1, s => rbG (healToBuf C) s 0 0 1 1
  | k, s => nx k s

macro "lvz" : tactic => `(tactic| simp_all [stg, nx, nxN, rbSt, rbG, oldHtb, healToBuf, pushSet, pinSet, isMark,
  upd, Witness.healR_null, St.ctxOK, St.runs, C, D])

theorem P_period : ∀ x, P x → P (stg nx 6 x) := by
  intro x ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  refine ⟨by lvz, by lvz, by lvz, ?_, by lvz, by lvz, by lvz, by lvz, by lvz, by lvz, by lvz, by lvz,
    by lvz, by lvz, by lvz⟩
  intro c y
  by_cases hc : c = 0 <;> lvz

theorem steps : ∀ k x, k < 6 → P x → StepO (stg nx k x) (nx k (stg nx k x)) := by
  intro k x hk ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  match k, hk with
  | 0, _ => exact .base (Step.rS _ (by lvz) (by lvz))
  | 1, _ => exact .rbOld _ 0 0 1 1 (by lvz) (by lvz) (by lvz)
  | 2, _ => exact .base (Step.rB5 _ 0 rfl (by lvz) (by decide) (by lvz))
  | 3, _ => exact .base (Step.rQ5 _ rfl (by lvz) (lt1 (by lvz)) (by lvz) (lt1 (by lvz)))
  | 4, _ => exact .base (Step.rA5 _ 0 rfl (by lvz) (by decide) (Or.inr (by lvz)))
  | 5, _ => exact .base (Step.rX _)

/-- The run. -/
def ρ (n : Nat) : St := (sched nx 6 l6 n).2

theorem run : RunR StepO (Reach C D) ρ :=
  sched_run (by decide) P_period P6 r6 steps

theorem at_phase (n : Nat) : ∃ x, P x ∧ ρ n = stg nx (sched nx 6 l6 n).1 x :=
  sched_inv (by decide) P_period P6 n

/-- No state of the run enables `rE5`, and marking never ends. -/
theorem stuck (n : Nat) : (ρ n).cp = .trace ∧ ¬ rE5En C D (ρ n) := by
  obtain ⟨x, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, he⟩ :=
    at_phase n
  have hk := sched_lt (nx := nx) (x0 := l6) (by decide : 0 < 6) n
  rw [he]
  generalize (sched nx 6 l6 n).1 = k at hk
  match k, hk with
  | 0, _ => exact ⟨by lvz, fun ⟨_, h, _⟩ => by lvz⟩
  | 1, _ => exact ⟨by lvz, fun ⟨_, h, _⟩ => by lvz⟩
  | 2, _ => exact ⟨by lvz, fun ⟨_, h, _⟩ => by lvz⟩
  | 3, _ => exact ⟨by lvz, fun ⟨_, h, _⟩ => by lvz⟩
  | 4, _ => exact ⟨by lvz, fun ⟨_, _, _, h, _⟩ => by have := h 0 (by decide); lvz⟩
  | 5, _ => exact ⟨by lvz, fun ⟨_, _, _, h, _⟩ => by have := h 0 (by decide); lvz⟩

/-- Infinitely often the round is at its last stage with every premise of `rE5` true except
the counter comparison, and the counter differs although nothing was pushed. -/
theorem only_counter :
    InfOft (fun n => (ρ n).rstage = 2 ∧ (∀ t, t < C.nt → (ρ n).rack t) ∧
      (ρ n).ccnt = (ρ n).rc0 ∧ (ρ n).sc = none ∧ (∀ c y, ¬ (ρ n).buf c y) ∧
      (∀ y, ¬ (ρ n).q y) ∧ (ρ n).cnt 0 ≠ (ρ n).r0 0) := by
  intro n0
  obtain ⟨n, hn, hp⟩ := sched_phase (nx := nx) (x0 := l6) (by decide : 0 < 6)
    (by decide : 5 < 6) n0
  refine ⟨n, hn, ?_⟩
  obtain ⟨x, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, he⟩ :=
    at_phase n
  rw [he, hp]
  refine ⟨by lvz, lt1 (by lvz), by lvz, by lvz, ?_, by lvz, by lvz⟩
  intro c y
  by_cases hc : c = 0 <;> lvz

/-- **Counterexample (liveness of the final round).** Under the old rule "every root treatment in
a marking epoch pushes and counts" (`StepO`), an infinite run from a reachable state of the model
repeats one kernel `rebind` of null references per round; the round reaches its last stage
infinitely often with nothing to trace, yet `rE5` is never enabled and marking never ends. -/
theorem livelock :
    RunR StepO (Reach C D) ρ ∧ (∀ n, (ρ n).cp = .trace ∧ ¬ rE5En C D (ρ n)) ∧
    InfOft (fun n => (ρ n).rstage = 2 ∧ (∀ t, t < C.nt → (ρ n).rack t) ∧
      (ρ n).ccnt = (ρ n).rc0 ∧ (ρ n).sc = none ∧ (∀ c y, ¬ (ρ n).buf c y) ∧
      (∀ y, ¬ (ρ n).q y) ∧ (ρ n).cnt 0 ≠ (ρ n).r0 0) :=
  ⟨run, stuck, only_counter⟩

/-- The fixed rule: in the model, the same period is a sequence of steps and, after `rA5`, the
end of the round `rE5` is enabled (the `rebind` of null references neither pushes nor counts). -/
theorem fixed_period (x : St) (hx : P x) :
    (∀ k, k < 5 → ∃ l, Step C D (stg nxN k x) l (nxN k (stg nxN k x))) ∧
      rE5En C D (stg nxN 5 x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hx
  refine ⟨fun k hk => ?_, ⟨rfl, by lvz, lt1 (by lvz), lt1 (by lvz), by lvz, by lvz⟩⟩
  match k, hk with
  | 0, _ => exact ⟨_, Step.rS _ (by lvz) (by lvz)⟩
  | 1, _ => exact ⟨_, Step.rb _ 0 0 1 1 (by lvz) (by lvz) (by lvz)⟩
  | 2, _ => exact ⟨_, Step.rB5 _ 0 rfl (by lvz) (by decide) (by lvz)⟩
  | 3, _ => exact ⟨_, Step.rQ5 _ rfl (by lvz) (lt1 (by lvz)) (by lvz) (lt1 (by lvz))⟩
  | 4, _ => exact ⟨_, Step.rA5 _ 0 rfl (by lvz) (by decide) (Or.inr (by lvz))⟩

theorem reach_stg {f : Nat → St → St} {x : St} (hx : Reach C D x) :
    ∀ m, (∀ k, k < m → ∃ l, Step C D (stg f k x) l (f k (stg f k x))) →
      Reach C D (stg f m x)
  | 0, _ => hx
  | m + 1, h => by
    obtain ⟨l, hs⟩ := h m (by omega)
    exact .step (reach_stg hx m fun k hk => h k (by omega)) hs

/-- **The fix (liveness of the final round).** From the same reachable state, the model's
round with the same `rebind` reaches a state where `rE5` is enabled. -/
theorem fixed :
    Reach C D (stg nxN 5 l6) ∧ rE5En C D (stg nxN 5 l6) :=
  ⟨reach_stg r6 5 fun k hk => (fixed_period l6 P6).1 k hk, (fixed_period l6 P6).2⟩

end

end CexLive

/-!
# Counterexample (liveness): a checkpoint starved under weak fairness

Design: F4 and F5 on. Two threads, two CPUs. Thread 0 allocates object 1, rebinds it into
closure 0 of CPU 0; the handler of thread 1 (also on CPU 0) reads the closure, so both threads
hold object 1. Thread 0 parks; a cycle starts; thread 0 resumes on CPU 1 (flipped by the
resume), allocates object 2 (coloured with the new epoch) and stores it into field 0 of
object 1. Thread 1 stays on CPU 0 with the old mask. Then, forever: thread 1 loads field 0 of
object 1, which fails its fast path (the new colour against the old mask), takes the slow path
and heals (the heal stores the same value: the new colour is the current one, but not the
thread's). Thread 1's checkpoint `ck` is enabled only between two loads: it is disabled
infinitely often, so weak fairness of `ck` holds while `ck` never occurs, and the CPU
acknowledgement `cAck` of CPU 0 is never enabled. Strong fairness of `ck` excludes the run
(the requirement on the runtime: a pending checkpoint goes ahead of a new operation).
-/

namespace CexStarve

open Classical

noncomputable section

def C : Cfg := { nt := 2, nc := 2, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

theorem lt2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ u, u < 2 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0
  | 1, _ => exact h1

def m1 : St := alSt C D init 0 0 1
def m2 : St :=
  let c := m1.cpu 0
  let s1 := healToBuf C m1 (fun r => r = m1.slot 0 0 ∨ r = m1.cl c 0) c
  { s1 with
    cl := upd m1.cl c (upd (m1.cl c) 0 (m1.healR (m1.slot 0 0)))
    slot := upd m1.slot 0 (upd (m1.slot 0) 1 (m1.healR (m1.cl c 0))) }
def m3 : St := { m2 with slot := upd m2.slot 1 (upd (m2.slot 1) 0 (m2.cl (m2.cpu 1) 0)) }
def m4 : St := { m3 with parked := upd m3.parked 0 True }
def m5 : St := { m4 with ep := m4.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def m6 : St := ckSt C { m5 with parked := upd m5.parked 0 False, cpu := upd m5.cpu 0 1 } 0
  (fun _ => False)
def m7 : St := alSt C D m6 0 1 2
def m8 : St := { m7 with fld := upd m7.fld 1 (upd (m7.fld 1) 0 (m7.slot 0 1)) }

macro "svx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
  Witness.fwdR_eq, Witness.fwdOf_moved, Witness.fwdOf_untouched, Witness.fwdOf_pinned,
  Witness.fwdOf_ite, Witness.healR_null, Witness.healR_ptr', upd, init, C, D, alSt,
  ckSt, ackSt, healToBuf, healToQ, pinSet, pushSet, isMark, colOf,
  Witness.good_null, Witness.good_ptr, Witness.healR_ite, Witness.good_ite, Witness.ite_eq',
  Witness.upd_upd_same, Witness.upd_upd_swap, m1, m2, m3, m4, m5, m6, m7, m8])

macro "svy" : tactic => `(tactic| (svx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : Reach C D m1 :=
  .step .init (Step.al init 0 0 1 (by svx) (by svx) (by svx) (by intro u; simp [C]; omega))
theorem r2 : Reach C D m2 := .step r1 (Step.rb m1 0 0 0 1 (by svx) (by svx) (by svx))
theorem r3 : Reach C D m3 := .step r2 (Step.rc m2 1 0 0 (by svx) (by svx))
theorem r4 : Reach C D m4 := .step r3 (Step.pk m3 0 (by svx))
theorem r5 : Reach C D m5 :=
  .step r4 (Step.h1 m4 (by svx) ⟨lt2 (by svx) (by svx), lt2 (by svx) (by svx)⟩ (by svy))
theorem r6 : Reach C D m6 := by
  have h := Step.res (C := C) (D := D) m5 0 1 (fun _ => False) (by svx) (by svx) (by svx)
    (by svx) (by svx) (lt2 (by svx) (by svx)) (by svx)
  dsimp only at h
  rw [if_pos (by svx)] at h
  exact .step r5 h
theorem r7 : Reach C D m7 :=
  .step r6 (Step.al m6 0 1 2 (by svx) (by svx) (by svx) (by intro u; simp [C]; omega))
theorem r8 : Reach C D m8 :=
  .step r7 (Step.st m7 0 false 0 0 1 1 1 1 (by svx) (by svx) (by svx) (by svx) (by svx))

/-- The state between two loads of thread 1. -/
def P (x : St) : Prop :=
  x.ep = 1 ∧ x.seen 1 = 0 ∧ x.cseen 0 = 0 ∧ x.cpu 0 = 1 ∧ x.cpu 1 = 0 ∧ ¬ x.parked 1 ∧
    x.pc 1 false = .idle ∧ x.pc 1 true = .idle ∧ (∀ i, ¬ x.deep 1 i) ∧
    x.slot 1 0 = .ptr 1 0 1 ∧ x.fld 1 0 = .ptr 2 1 2 ∧ x.rs 2 = .untouched

theorem P8 : P m8 := by
  refine ⟨by svy, by svy, by svy, by svy, by svy, by svy, by svy, by svy, ?_, by svy, by svy,
    by svy⟩
  intro i; svy

/-- The period: thread 1 loads field 0 of object 1 into slot 1, slow path, heal. -/
def nx : Nat → St → St
  | 0, s => ldSt s 1 false 1 0 1 (s.slot 1 0)
  | 1, s => slSt C s 1 false 1 0 1 (.ptr 1 0 1) 2 1 2
  | _, s => hlSt s 1 false 1 0 1 (.ptr 2 1 2) (.ptr 2 1 2)

macro "svz" : tactic => `(tactic| simp_all [stg, nx, ldSt, slSt, hlSt, isMark, upd, St.fwdA,
  Witness.fwdR_eq, Witness.fwdOf_untouched, Witness.good_ptr, colOf, St.ctxOK, St.runs, C, D,
  ckEn, cAckEn])

theorem P_period : ∀ x, P x → P (stg nx 3 x) := by
  intro x ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨by svz, by svz, by svz, by svz, by svz, by svz, by svz, by svz, by svz, by svz, ?_,
    by svz⟩
  by_cases hf : (1 : Nat) = 1 <;> svz

theorem steps : ∀ k x, k < 3 → P x → ∃ l, Step C D (stg nx k x) l (nx k (stg nx k x)) := by
  intro k x hk ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  match k, hk with
  | 0, _ => exact ⟨_, Step.ld _ 1 false 0 0 1 1 0 1 (by svz) (by svz) (by svz) (by svz)⟩
  | 1, _ => exact ⟨_, Step.sl _ 1 false 1 0 1 (.ptr 1 0 1) 2 1 2 (by svz)⟩
  | 2, _ => exact ⟨_, Step.hl _ 1 false 1 0 1 (.ptr 1 0 1) (.ptr 2 1 2) (.ptr 2 1 2) (by svz)⟩

/-- The run. -/
def ρ (n : Nat) : St := (sched nx 3 m8 n).2

theorem run : Run C D ρ :=
  sched_run (by decide) P_period P8 r8 steps

theorem at_phase (n : Nat) : ∃ x, P x ∧ ρ n = stg nx (sched nx 3 m8 n).1 x :=
  sched_inv (by decide) P_period P8 n

/-- Thread 1 is never flipped, and CPU 0 never acknowledges. -/
theorem never (n : Nat) : (ρ n).seen 1 < (ρ n).ep ∧ ¬ cAckEn C (ρ n) 0 := by
  obtain ⟨x, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, he⟩ := at_phase n
  have hk := sched_lt (nx := nx) (x0 := m8) (by decide : 0 < 3) n
  rw [he]
  generalize (sched nx 3 m8 n).1 = k at hk
  match k, hk with
  | 0, _ => exact ⟨by svz, fun ⟨_, h⟩ => h 1 (by decide) (by svz) (by svz)⟩
  | 1, _ => exact ⟨by svz, fun ⟨_, h⟩ => h 1 (by decide) (by svz) (by svz)⟩
  | 2, _ => exact ⟨by svz, fun ⟨_, h⟩ => h 1 (by decide) (by svz) (by svz)⟩

theorem en_inf : InfOft (fun n => ckEn C (ρ n) 1) := by
  intro n0
  obtain ⟨n, hn, hp⟩ := sched_phase (nx := nx) (x0 := m8) (by decide : 0 < 3)
    (by decide : 0 < 3) n0
  refine ⟨n, hn, ?_⟩
  obtain ⟨x, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, he⟩ := at_phase n
  rw [he, hp]
  refine ⟨by decide, by svz, by svz, by svz, by svz, by svz, by svz, lt2 ?_ ?_⟩
  · intro h; svz
  · intro _; svz

theorem dis_inf : InfOft (fun n => ¬ ckEn C (ρ n) 1) := by
  intro n0
  obtain ⟨n, hn, hp⟩ := sched_phase (nx := nx) (x0 := m8) (by decide : 0 < 3)
    (by decide : 1 < 3) n0
  refine ⟨n, hn, ?_⟩
  obtain ⟨x, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, he⟩ := at_phase n
  rw [he, hp]
  intro ⟨_, _, _, h, _⟩
  svz

/-- **Counterexample (starvation of the checkpoint).** An infinite run from a reachable state
in which thread 1 is never checkpointed (its mask stays older than the epoch), although its
checkpoint is enabled infinitely often: weak fairness of the checkpoint holds, strong fairness
fails, and the acknowledgement of its CPU is never enabled. -/
theorem starve :
    Run C D ρ ∧ (∀ n, (ρ n).seen 1 < (ρ n).ep ∧ ¬ cAckEn C (ρ n) 0) ∧
    InfOft (fun n => ckEn C (ρ n) 1) ∧
    WFair (fun n => ckEn C (ρ n) 1) (fun n => (ρ (n + 1)).seen 1 = (ρ (n + 1)).ep) ∧
    ¬ SFair (fun n => ckEn C (ρ n) 1) (fun n => (ρ (n + 1)).seen 1 = (ρ (n + 1)).ep) :=
  ⟨run, never, en_inf, wfair_of_inf_dis dis_inf,
    not_sfair en_inf (fun n h => by have := (never (n + 1)).1; omega)⟩

end

end CexStarve
end Binman
