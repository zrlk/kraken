import Binman.VarD
import Binman.Witness

/-!
# Variant (d): a copy made before H3 completes loses a store (rule D-1 needed)

Design: F4 and F5 on; variant (d) with `early = true` (a context copies whenever its slow path
would pin, so also while the H3 handshake is in progress). Two threads, two CPUs, each address
its own region. T = thread 0 on CPU 0, U = thread 1 on CPU 1; x = address 1, P = address 2
(P.f0 = x), copy target 3.

Trace: T allocates x and P, sets P.f0 = x, drops x and publishes P in a closure of CPU 0. U
picks P up (as a handler), loads x from P.f0 into a slot, and moves to CPU 1. Cycle 1 marks P
and x and chooses region 1 (x) for evacuation. H3 starts. T flips (its roots name only P, so
nothing is pinned), loads P.f0 = x (stale for T's new mask: slow path) and, H3 not yet complete,
copies x to 3 and installs the copy. U has not flipped yet: its reference to x has the colour
that is good for U's mask, so U stores into x by its fast path. The store goes to the old copy;
every context that flips from now on is forwarded to 3, which does not have it. T1 fails at the
store: the address is moved.

Variant (a) (pin only) is safe here: T's slow path pins x and nothing is copied. Rule D-1 (copy
only once H3 is complete, `early = false`) restores T1 to T6 (`Binman/VarD.lean`).

Second part (non-vacuity, rule D-1): the run of `Binman/Witness.lean` up to H3's completion,
then the thread loads the stale reference to object 1, copies it itself, installs its copy, and
its slow path forwards it to the copy, which it then reads.
-/

namespace Binman
namespace CexD

open Classical

noncomputable section

def C : Cfg := { nt := 2, nc := 2, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true, vd := true }

def k1 : St := alSt C D init 0 1 1
def k2 : St := alSt C D k1 0 0 2
def k3 : St := { k2 with fld := upd k2.fld 2 (upd (k2.fld 2) 0 (k2.slot 0 1)) }
def k4 : St := { k3 with slot := upd k3.slot 0 (upd (k3.slot 0) 1 .null) }
def k5 : St :=
  let c := k4.cpu 0
  let s1 := healToBuf C k4 (fun r => r = k4.slot 0 0 ∨ r = k4.cl c 0) c
  { s1 with
    cl := upd k4.cl c (upd (k4.cl c) 0 (k4.healR (k4.slot 0 0)))
    slot := upd k4.slot 0 (upd (k4.slot 0) 2 (k4.healR (k4.cl c 0))) }
def k6 : St := { k5 with slot := upd k5.slot 1 (upd (k5.slot 1) 0 (k5.cl (k5.cpu 1) 0)) }
def k7 : St := ldSt k6 1 false 2 0 1 (k6.slot 1 0)
def k8 : St := { k7 with cpu := upd k7.cpu 1 1 }
-- cycle 1: marking
def k9 : St := { k8 with ep := k8.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def k10 : St := ckSt C k9 0 (fun _ => False)
def k11 : St := ckSt C k10 1 (fun _ => False)
def k12 : St := { k11 with cp := .trace }
def k13 : St := { k12 with q := fun x => k12.q x ∨ k12.buf 0 x,
                           buf := upd k12.buf 0 (fun _ => False) }
def k14 : St := { k13 with q := fun x => k13.q x ∨ k13.buf 1 x,
                           buf := upd k13.buf 1 (fun _ => False) }
def k15 : St := trSt k14 2
def k16 : St := trSt k15 1
def k17 : St := { k16 with rstage := 1, r0 := k16.cnt, rc0 := k16.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def k18 : St := { k17 with rbuf := upd k17.rbuf 0 True }
def k19 : St := { k18 with rbuf := upd k18.rbuf 1 True }
def k20 : St := { k19 with rstage := 2 }
def k21 : St := { k20 with rack := upd k20.rack 0 True }
def k22 : St := { k21 with rack := upd k21.rack 1 True }
def k23 : St := { k22 with cp := .ended, rstage := 0 }
-- cycle 1: choose, H3 in progress
def k24 : St := chSt C k23 (fun r => r = 1)
def k25 : St := { k24 with ep := k24.ep + 1, cp := .h3wait, q := fun _ => False,
                           buf := fun _ _ => False }
def k26 : St := ckSt C k25 0 (fun _ => False)
def k27 : St := ldSt k26 0 false 2 0 1 (k26.slot 0 0)
def k28 : St := tcpSt k27 1 3
def k29 : St := { k28 with rs := upd k28.rs 1 (.moved 3), cop := upd k28.cop 1 none }
def k30 : St := { k29 with fld := upd k29.fld 1 (upd (k29.fld 1) 0 (k29.slot 1 0)) }

theorem lt2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ u, u < 2 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0
  | 1, _ => exact h1

macro "dx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
  Witness.fwdR_eq, Witness.fwdOf_moved, Witness.fwdOf_untouched, Witness.fwdOf_pinned,
  Witness.fwdOf_ite, Witness.healR_null, Witness.healR_ptr', upd, init, C, D, alSt, ldSt, slSt,
  hlSt, ckSt, ackSt, healToBuf, healToQ, trSt, chSt, tcpSt, pinSet, pushSet, isMark, colOf,
  Witness.good_null, Witness.good_ptr, Witness.healR_ite, Witness.good_ite, Witness.ite_eq',
  Witness.upd_upd_same, Witness.upd_upd_swap, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12,
  k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30])

macro "dy" : tactic => `(tactic| (dx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : Reach C D k1 := .step .init (Step.al init 0 1 1 (by dx) (by dx) (by dx) (by intro u; simp [C]; omega))
theorem r2 : Reach C D k2 := .step r1 (Step.al k1 0 0 2 (by dx) (by dx) (by dx) (by intro u; simp [C]; omega))
theorem r3 : Reach C D k3 :=
  .step r2 (Step.st k2 0 false 0 0 1 2 0 2 (by dx) (by dx) (by dx) (by dx) (by dx))
theorem r4 : Reach C D k4 := .step r3 (Step.nul k3 0 false 1 (by dx) (by dx))
theorem r5 : Reach C D k5 := .step r4 (Step.rb k4 0 0 0 2 (by dx) (by dx) (by dx))
theorem r6 : Reach C D k6 := .step r5 (Step.rc k5 1 0 0 (by dx) (by dx))
theorem r7 : Reach C D k7 :=
  .step r6 (Step.ld k6 1 false 0 0 1 2 0 2 (by dx) (by dx) (by dx) (by dx))
theorem r8 : Reach C D k8 :=
  .step r7 (Step.mg k7 1 1 (by dx) (by dx) (by dx) (lt2 (by dx) (by dx)))
theorem r9 : Reach C D k9 :=
  .step r8 (Step.h1 k8 (by dx) ⟨lt2 (by dx) (by dx), lt2 (by dx) (by dx)⟩ (by dx))
theorem r10 : Reach C D k10 :=
  .step r9 (Step.ck k9 0 (fun _ => False) (by dx) (by dx) (by dx) (by dx) (by dx) (by dx)
    (by dx) (lt2 (by dx) (by dx)))
theorem r11 : Reach C D k11 :=
  .step r10 (Step.ck k10 1 (fun _ => False) (by dx) (by dx) (by dx) (by dx) (by dx) (by dx)
    (by dx) (lt2 (by dx) (by dx)))
theorem r12 : Reach C D k12 :=
  .step r11 (Step.h1c k11 (by dx) ⟨lt2 (by dx) (by dx), lt2 (by dx) (by dx)⟩)
theorem r13 : Reach C D k13 := .step r12 (Step.fl k12 0 (by dx))
theorem r14 : Reach C D k14 := .step r13 (Step.fl k13 1 (by dx))
theorem r15 : Reach C D k15 := .step r14 (Step.tr k14 2 (by dx) (by dy) rfl (by dx))
theorem r16 : Reach C D k16 := .step r15 (Step.tr k15 1 (by dx) (by dy) rfl (by dx))
theorem r17 : Reach C D k17 := .step r16 (Step.rS k16 (by dx) (by dx))
theorem r18 : Reach C D k18 := .step r17 (Step.rB5 k17 0 (by dx) (by dx) (by dx) (by dy))
theorem r19 : Reach C D k19 := .step r18 (Step.rB5 k18 1 (by dx) (by dx) (by dx) (by dy))
theorem q19 : ∀ x, ¬ k19.q x := by
  intro x
  dx
  intro h1
  refine ⟨fun h2 => ⟨⟨fun h => h2 h.symm, ?_⟩, ?_⟩, h1⟩
  · intro _ _ _ _ _ h; exact absurd h.symm h2
  · intro _ _ _ h
    rcases h with ⟨_, h, _⟩ | ⟨_, _, h, _⟩
    · exact absurd h.symm h1
    · exact absurd h.symm h2
theorem r20 : Reach C D k20 :=
  .step r19 (Step.rQ5 k19 (by dx) (by dx) (lt2 (by dx) (by dx)) q19 (lt2 (by dx) (by dx)))
theorem r21 : Reach C D k21 := .step r20 (Step.rA5 k20 0 (by dx) (by dx) (by dx) (by dx))
theorem r22 : Reach C D k22 := .step r21 (Step.rA5 k21 1 (by dx) (by dx) (by dx) (by dx))
theorem r23 : Reach C D k23 :=
  .step r22 (Step.rE5 k22 (by dx) (by dx) (lt2 (by dx) (by dx)) (lt2 (by dx) (by dx)) (by dx) (by dx))
theorem r24 : Reach C D k24 := .step r23 (Step.ch k23 (fun r => r = 1) (by dx) (by dx)
  (by intro r hr u; subst hr; simp [C]; omega))
theorem r25 : Reach C D k25 :=
  .step r24 (Step.h3 k24 (by dx) ⟨lt2 (by dx) (by dx), lt2 (by dx) (by dx)⟩)
theorem r26 : Reach C D k26 :=
  .step r25 (Step.ck k25 0 (fun _ => False) (by dx) (by dx) (by dx) (by dx) (by dx) (by dx)
    (by dx) (lt2 (by dx) (by dx)))
theorem r27 : Reach C D k27 :=
  .step r26 (Step.ld k26 0 false 0 0 1 2 2 2 (by dx) (by dx) (by dx) (by dx))
theorem hp27 : k27.pc 0 false = .slow 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) := by dy
theorem r28 : ReachVD C D true k28 :=
  .step (ReachVD.ofReach r27)
    (StepVD.tcp k27 0 false 2 0 1 (.ptr 2 2 2) 1 1 1 3 hp27 (.inr ⟨rfl, by dx⟩) (by dx) (by dy)
      (by dy) (by dx) (by dx) (by intro u; simp [C]; omega))
theorem hrs28 : k28.rs 1 = .untouched := by dy
theorem r29 : ReachVD C D true k29 := by
  have h := Step.ins (C := C) (D := D) k28 1 3 (by dx)
  rw [ite_eq_left hrs28] at h
  exact .step r28 (.base h)
theorem st30 : StepVD C D true k29 { mu := fun y => y = 1 } k30 :=
  .base (Step.st k29 1 false 1 0 0 1 1 1 (by dx) (by dx) (by dx) (by dy) (by dx))

/-- **Counterexample**: with the rule as first written (a context may copy while H3 is in
progress), the copy is installed while U, not yet flipped, still uses the old address: U's store
goes to the old copy (it is lost: the copy 3 does not have it, and every context that flips is
forwarded to 3). -/
theorem lost_store :
    ReachVD C D true k28 ∧ k27.cp = .h3wait ∧ k27.seen 1 + 1 = k27.ep ∧
    ReachVD C D true k29 ∧ k29.rs 1 = .moved 3 ∧
    StepVD C D true k29 { mu := fun y => y = 1 } k30 ∧
    k30.fld 1 0 = .ptr 2 1 2 ∧ k30.fld 3 0 = .null :=
  ⟨r28, by dx, by dx, r29, by dy, st30, by dy, by dy⟩

/-- T1 fails for variant (d) without rule D-1. -/
theorem T1_fails_early :
    ¬ (∀ s l s' a, ReachVD C D true s → StepVD C D true s l s' → l.mu a → ¬ s.moved a) := by
  intro h
  exact h k29 _ k30 1 r29 st30 rfl ⟨3, by dy⟩

end

end CexD

namespace WitnessD

open Classical Witness

noncomputable section

-- after `Witness.w20` (H3 complete, copying allowed): the thread's own copy
def d21 : St := ldSt w20 0 false 2 0 1 (w20.slot 0 0)
def d22 : St := tcpSt d21 1 3
def d23 : St := { d22 with rs := upd d22.rs 1 (.moved 3), cop := upd d22.cop 1 none }
def d24 : St := slSt C d23 0 false 2 0 1 (.ptr 2 2 2) 1 1 1
def d25 : St := hlSt d24 0 false 2 0 1 (.ptr 1 1 1) (.ptr 3 2 1)
def d26 : St := ldSt d25 0 false 3 0 2 (d25.slot 0 1)

macro "ex" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
  fwdR_eq, fwdOf_moved, fwdOf_untouched, fwdOf_pinned, fwdOf_ite, healR_null, healR_ptr', upd,
  init, C, D, alSt, ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, trSt, chSt, tcpSt, pinSet,
  pushSet, isMark, colOf, good_null, good_ptr, healR_ite, good_ite, ite_eq', upd_upd_same,
  upd_upd_swap, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
  w19, w20, d21, d22, d23, d24, d25, d26])

macro "ey" : tactic => `(tactic| (ex <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem e21 : Reach C D d21 :=
  .step r20 (Step.ld w20 0 false 0 0 1 2 2 2 (by ex) (by ex) (by ex) (by ex))
theorem hp21 : d21.pc 0 false = .slow 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) := by ey
theorem e22 : ReachVD C D false d22 :=
  .step (ReachVD.ofReach e21)
    (StepVD.tcp d21 0 false 2 0 1 (.ptr 2 2 2) 1 1 1 3 hp21 (.inl (by ex)) (by ex) (by ey)
      (by ey) (by ex) (by ex) (by intro u; simp [Witness.C]; omega))
theorem hrs22 : d22.rs 1 = .untouched := by ey
theorem e23 : ReachVD C D false d23 := by
  have h := Step.ins (C := C) (D := D) d22 1 3 (by ex)
  rw [ite_eq_left hrs22] at h
  exact .step e22 (.base h)
theorem e24 : ReachVD C D false d24 :=
  .step e23 (.base (Step.sl d23 0 false 2 0 1 (.ptr 2 2 2) 1 1 1 (by ey)))
theorem e25 : ReachVD C D false d25 :=
  .step e24 (.base (Step.hl d24 0 false 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) (.ptr 3 2 1) (by ey)))
theorem e26 : ReachVD C D false d26 :=
  .step e25 (.base (Step.ld d25 0 false 1 0 2 3 2 1 (by ex) (by ex) (by ex) (by ey)))

/-- **Witness (d)** (F4, F5, rule D-1). After H3 completes the thread loads the stale reference
to object 1, copies 1 to 3 itself and installs its copy; its slow path then forwards the loaded
reference to 3, and it reads through 3. -/
theorem witnessD :
    ReachVD C D false d22 ∧ d22.cop 1 = some 3 ∧ d22.fld 3 = d21.fld 1 ∧
    ReachVD C D false d23 ∧ d23.rs 1 = .moved 3 ∧
    ReachVD C D false d25 ∧ d25.slot 0 1 = .ptr 3 2 1 ∧ d25.fld 2 0 = .ptr 3 2 1 ∧
    StepVD C D false d25 { mu := fun y => y = 3 } d26 ∧ ReachVD C D false d26 :=
  ⟨e22, by ex, by ex, e23, by ey, e25, by ey, by ey,
    .base (Step.ld d25 0 false 1 0 2 3 2 1 (by ex) (by ex) (by ex) (by ey)), e26⟩

end

end WitnessD
end Binman
