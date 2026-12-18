import Binman.CexDer
import Binman.StackCopy

/-!
# Counterexample: a stack copy without the frontier lock (S-7)

Design: F4 and F5 on; the trace of `CexDer` up to the install (O = address 1 moved to 3; the
thread's slot 1 holds the stale reference to 1 beyond the frontier). The kernel starts copying
the thread's stack (the frames are read). Without the frontier lock a collector worker finishes
the thread's frontier meanwhile: it heals slot 1 in the old range to 3 and clears the frontier
mark. The switch installs the copied frames: slot 1 again holds the reference to 1, now in
front of the frontier, and the thread loads through it: an access to the moved object (T1
fails). Under the lock the worker skips the thread (`frC_blocked`) and `stack_T1` holds.
-/

namespace Binman
namespace CexStk

open Classical
open Witness (C D lt1)
open CexDer (d18 d19 d20 d21 d22 d23)

noncomputable section

def k0 : KS := fun _ => none
def k1 : KS := upd k0 0 (some (d23.slot 0))
def s25 : St :=
  let s1 := healToQ C d23 (fun r => r = d23.slot 0 1)
  { s1 with
    slot := upd d23.slot 0 (upd (d23.slot 0) 1 (d23.healR (d23.slot 0 1)))
    deep := upd d23.deep 0 (upd (d23.deep 0) 1 False) }
def s26 : St := { s25 with slot := upd s25.slot 0 (d23.slot 0) }

macro "dx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
  Witness.fwdR_eq, Witness.fwdOf_moved, Witness.fwdOf_untouched, Witness.fwdOf_pinned,
  Witness.fwdOf_ite, Witness.healR_null, Witness.healR_ptr', upd, init, C, D, alSt, ldSt,
  ckSt, ackSt, healToBuf, healToQ, trSt, chSt, pinSet, pushSet, isMark, colOf,
  Witness.good_null, Witness.good_ptr, Witness.healR_ite, Witness.good_ite, Witness.ite_eq',
  Witness.upd_upd_same, Witness.upd_upd_swap, Witness.w1, Witness.w2, Witness.w3, Witness.w4,
  Witness.w5, Witness.w6, Witness.w7, Witness.w8, Witness.w9, Witness.w10, Witness.w11,
  Witness.w12, Witness.w13, Witness.w14, Witness.w15, Witness.w16, Witness.w17,
  d18, d19, d20, d21, d22, d23, k0, k1, s25, s26])

macro "dy" : tactic => `(tactic| (dx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem lift {s : St} (h : Reach C D s) : ReachK C D false (s, k0) := by
  induction h with
  | init => exact .init
  | step _ hst ih => exact .step ih (StepK.base k0 hst (fun h => by cases h))

theorem r18 : Reach C D d18 :=
  .step Witness.r17 (Step.ld Witness.w17 0 false 0 0 1 2 1 2 (by dx) (by dx) (by dx) CexDer.e17)
theorem r19 : Reach C D d19 := .step r18 (Step.h3 d18 (by dy) ⟨lt1 (by dy), lt1 (by dy)⟩)
theorem r20 : Reach C D d20 :=
  .step r19 (Step.ck d19 0 (fun i => i = 1) (by dx) (by dy) (by dy) (by dy) (by dy) (by dy)
    (by dy) (lt1 (by dy)))
theorem r21 : Reach C D d21 := .step r20 (Step.h3c d20 (by dy) ⟨lt1 (by dy), lt1 (by dy)⟩)
theorem r22 : Reach C D d22 :=
  .step r21 (Step.cpy d21 1 3 (by dy) (by dy) (by dy) (by dy) (by dy) (by dy)
    (by intro u; simp [C]; omega))
theorem r23 : Reach C D d23 := by
  have h := Step.ins (C := C) (D := D) d22 1 3 (by dy)
  rw [ite_eq_left CexDer.hrs22] at h
  exact .step r22 h
theorem rk24 : ReachK C D false (d23, k1) := .step (lift r23) (StepK.kS d23 k0 0 (by dy) rfl)
theorem rk25 : ReachK C D false (s25, k1) :=
  .step rk24 (StepK.base k1 (Step.frC d23 0 1 (by dx) (by dy)) (fun h => by cases h))
theorem rk26 : ReachK C D false (s26, upd k1 0 none) :=
  .step rk25 (StepK.kW s25 k1 0 (d23.slot 0) (by dx))

/-- **Counterexample (stack copy).** Without the frontier lock a reachable state has the
thread's slot 1, in front of the frontier, holding a reference to address 1, which is moved;
a load through it is enabled (T1 fails). The collector's heal of that slot landed in the old
range after the copy had read it. -/
theorem stale_frame :
    ReachK C D false (s26, upd k1 0 none) ∧ s25.slot 0 1 = .ptr 3 2 1 ∧ ¬ s25.deep 0 1 ∧
    s26.slot 0 1 = .ptr 1 1 1 ∧ ¬ s26.deep 0 1 ∧ s26.moved 1 ∧
    StepK C D false (s26, upd k1 0 none) { mu := fun y => y = 1 }
      (ldSt s26 0 false 1 0 2 (s26.slot 0 1), upd k1 0 none) :=
  ⟨rk26, by dy, by dy, by dy, by dy, ⟨3, by dy⟩,
    StepK.base _ (Step.ld s26 0 false 1 0 2 1 1 1 (by dy) (by dy) (by dy) (by dy))
      (fun h => by cases h)⟩

end

end CexStk
end Binman
