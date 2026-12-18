import Binman.XBuf

/-!
# An assist drains its own CPU's buffers

An assist is runtime code that a thread runs on its own CPU, in slot 0, at a safe point, with
interrupts off. One of its jobs is to drain that CPU's mark buffers into the collector's queue.
The design's drain (`StepX.fl`) requires G2: no push in flight on the CPU, by either context
(`SX.idle`). This file shows that the assist's own conditions give G2.

The state adds to the design's state, per CPU, the context that executes (`run c = false`: the
thread context; `true`: the handler) and whether interrupts are enabled (`ien`). The steps:

* every step of the design that starts, writes or ends no push (`npf`);
* step 1, 2 or 3 of a push by context `k` on CPU `c`, only while `k` executes on `c` (`ctx`);
* an interrupt (`hin`): the handler starts on `c` if interrupts are enabled; the thread may be
  inside a push;
* the handler's return (`hout`): it runs to completion, so it returns with no push in flight;
* the thread masks or unmasks interrupts (`setI`);
* the assist's drain (`afl`): the thread executes on `c`, interrupts are off, and the thread is at
  a safe point, so none of its own pushes is in flight (G1: no safe point inside a push).

Results: `ReachXA.sim` (every reachable state's design part is reachable in the design, and no
handler push is in flight while the thread executes), `assist_fl_idle` (the assist's conditions
give `SX.idle`, so `afl` is an instance of the design's `fl`: `StepXA.toX`), `StepXA.run_off`
(with interrupts off no handler starts, so the thread keeps executing and G2 keeps holding until it
unmasks), and `afl_enabled` (the drain is enabled after the thread masks interrupts).
-/

namespace Binman

open Classical

noncomputable section

/-- A state of the design with, per CPU, the context that executes (`false`: the thread
context, `true`: the handler) and whether interrupts are enabled. -/
structure SXR where
  x : SX
  run : Nat → Bool
  ien : Nat → Bool

def SXR.init : SXR := ⟨SX.init, fun _ => false, fun _ => true⟩

variable (C : Cfg) (D : Design)

/-- The steps. -/
inductive StepXA : SXR → Lbl → SXR → Prop
  /-- a step of the design that starts, writes or ends no push -/
  | npf {R : SXR} {l : Lbl} {x' : SX} :
      StepX C D true true R.x l x' → x'.pf = R.x.pf → StepXA R l { R with x := x' }
  /-- a step of the design that changes only context `k`'s push in flight on CPU `c`: only
  the context that executes on `c` takes it -/
  | ctx {R : SXR} {l : Lbl} {x' : SX} (c : Nat) (k : Bool) :
      StepX C D true true R.x l x' → R.run c = k →
      (∀ c' k', ¬ (c' = c ∧ k' = k) → x'.pf c' k' = R.x.pf c' k') →
      StepXA R l { R with x := x' }
  /-- an interrupt: the handler starts on `c` (its thread may be inside a push) -/
  | hin (R : SXR) (c : Nat) : R.run c = false → R.ien c = true →
      StepXA R {} { R with run := upd R.run c true }
  /-- the handler returns: it runs to completion, with no push in flight -/
  | hout (R : SXR) (c : Nat) : R.run c = true → R.x.pf c true = none →
      StepXA R {} { R with run := upd R.run c false }
  /-- the thread masks (`b = false`) or unmasks interrupts on its CPU -/
  | setI (R : SXR) (c : Nat) (b : Bool) : R.run c = false →
      StepXA R {} { R with ien := upd R.ien c b }
  /-- the assist's drain: by the thread, at a safe point, with interrupts off -/
  | afl (R : SXR) (c : Nat) : c < C.nc → R.run c = false → R.ien c = false →
      R.x.pf c false = none → StepXA R {} { R with x := flX R.x c }

inductive ReachXA : SXR → Prop
  | init : ReachXA SXR.init
  | step {R R' : SXR} {l : Lbl} : ReachXA R → StepXA C D R l R' → ReachXA R'

/-- No handler push is in flight on a CPU while its thread executes. -/
def InvR (R : SXR) : Prop := ∀ c, R.run c = false → R.x.pf c true = none

variable {C D}

/-- **Simulation.** The design part of every reachable state is reachable in the design, and no
handler push is in flight on a CPU while its thread executes. -/
theorem ReachXA.sim {R : SXR} (h : ReachXA C D R) : ReachX C D true true R.x ∧ InvR R := by
  induction h with
  | init => exact ⟨.init, fun _ _ => rfl⟩
  | @step R0 R1 l _ hst ih =>
    obtain ⟨hX, I⟩ := ih
    cases hst with
    | npf hs hp =>
      refine ⟨.step hX hs, fun c hc => ?_⟩
      show _ = none
      rw [hp]; exact I c hc
    | ctx c k hs hr hoth =>
      refine ⟨.step hX hs, fun c' hc' => ?_⟩
      change R0.run c' = false at hc'
      show _ = none
      rw [hoth c' true ?_]
      · exact I c' hc'
      · rintro ⟨h1, h2⟩
        subst h1; subst h2
        rw [hc'] at hr; cases hr
    | hin c hr hie =>
      refine ⟨hX, fun c' hc' => ?_⟩
      change upd R0.run c true c' = false at hc'
      change R0.x.pf c' true = none
      by_cases e : c' = c
      · subst e; rw [upd_same] at hc'; cases hc'
      · rw [upd_ne _ _ e] at hc'; exact I c' hc'
    | hout c hr hn =>
      refine ⟨hX, fun c' hc' => ?_⟩
      change upd R0.run c false c' = false at hc'
      change R0.x.pf c' true = none
      by_cases e : c' = c
      · subst e; exact hn
      · rw [upd_ne _ _ e] at hc'; exact I c' hc'
    | setI c b hr => exact ⟨hX, I⟩
    | afl c hc hr hie hp0 =>
      have hi : R0.x.idle c := ⟨hp0, I c hr⟩
      exact ⟨.step hX (StepX.fl R0.x c hc hi), I⟩

/-- **The assist's drain satisfies G2.** In a reachable state, if the thread executes on `c`
and none of its own pushes is in flight (it is at a safe point), no push is in flight on `c`. -/
theorem assist_fl_idle {R : SXR} (h : ReachXA C D R) {c : Nat} (hr : R.run c = false)
    (hp : R.x.pf c false = none) : R.x.idle c :=
  ⟨hp, h.sim.2 c hr⟩

/-- Every step is a step of the design or leaves the design part unchanged; the assist's drain
is the design's drain. -/
theorem StepXA.toX {R R' : SXR} {l : Lbl} (h : ReachXA C D R) (hs : StepXA C D R l R') :
    StepX C D true true R.x l R'.x ∨ R'.x = R.x := by
  cases hs with
  | npf hs _ => exact Or.inl hs
  | ctx c k hs _ _ => exact Or.inl hs
  | hin c _ _ => exact Or.inr rfl
  | hout c _ _ => exact Or.inr rfl
  | setI c b _ => exact Or.inr rfl
  | afl c hc hr _ hp => exact Or.inl (StepX.fl R.x c hc (assist_fl_idle h hr hp))

/-- With interrupts off on `c` and the thread executing there, no handler starts: after any step
the thread still executes on `c`. So while the assist keeps interrupts off, G2's handler half
keeps holding, and a drain split into several steps sees no handler push. -/
theorem StepXA.run_off {R R' : SXR} {l : Lbl} (hs : StepXA C D R l R') {c : Nat}
    (hr : R.run c = false) (hi : R.ien c = false) : R'.run c = false := by
  cases hs with
  | hin c' _ hie =>
    change upd R.run c' true c = false
    by_cases e : c = c'
    · subst e; rw [hi] at hie; cases hie
    · rw [upd_ne _ _ e]; exact hr
  | hout c' _ _ =>
    change upd R.run c' false c = false
    by_cases e : c = c'
    · subst e; exact upd_same _ _ _
    · rw [upd_ne _ _ e]; exact hr
  | npf _ _ => exact hr
  | ctx _ _ _ _ _ => exact hr
  | setI _ _ _ => exact hr
  | afl _ _ _ _ _ => exact hr

/-- The ghost base state of every reachable state is reachable in the base model. -/
theorem ReachXA.reach {R : SXR} (h : ReachXA C D R) : Reach C D R.x.s := h.sim.1.reach

/-- The assist drains exactly the ghost buffer of its CPU (no entry is hidden in flight). -/
theorem ReachXA.afl_vis {R : SXR} (h : ReachXA C D R) {c : Nat} (hr : R.run c = false)
    (hp : R.x.pf c false = none) (x : Nat) : R.x.vis c x ↔ R.x.s.buf c x :=
  h.sim.1.vis_idle (assist_fl_idle h hr hp) x

/-- T2 carries over. -/
theorem T2r (hf4 : D.f4 = true) (hf5 : D.f5 = true) {R : SXR} (hR : ReachXA C D R) :
    (∀ x, Rch C R.x.s x → R.x.s.live x) ∧
    (postMark R.x.s → ∀ x, Rch C R.x.s x → R.x.s.mark x ∨ R.x.s.young (C.reg x)) ∧
    ((R.x.s.cp = .ended ∨ R.x.s.cp = .chosen) → ∀ x, Rch C R.x.s x → R.x.s.mark x) :=
  T2x hf4 hf5 hR.sim.1

/-- The initial state after the thread on CPU 0 masks interrupts. -/
def SXR.masked0 : SXR := { SXR.init with ien := upd SXR.init.ien 0 false }

/-- The assist's drain is enabled (not vacuous): after the thread on CPU 0 masks interrupts, it
can drain. -/
theorem afl_enabled (hc : 0 < C.nc) :
    ReachXA C D SXR.masked0 ∧ ReachXA C D { SXR.masked0 with x := flX SXR.masked0.x 0 } := by
  have h1 : ReachXA C D SXR.masked0 := .step .init (StepXA.setI _ 0 false rfl)
  exact ⟨h1, .step h1 (StepXA.afl _ 0 hc rfl (by simp [SXR.masked0]) rfl)⟩

end

end Binman
