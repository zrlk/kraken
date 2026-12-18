import Binman.Witness
import Binman.Derived

/-!
# Counterexample: derived pointers not rebuilt when their base is forwarded (rule V-3 needed)

Design: F4 and F5 on; the cycle-1 prefix of `Witness` (O = address 1 chosen for evacuation,
P = address 2 with P.f0 = O). After choose, the thread loads P.f0 into slot 1 and derives a
raw pointer from it (address 1). At the H3 checkpoint slot 1 lies beyond the frontier (deep), so
O is not pinned; the collector copies O to 3 and installs the forwarding entry; the frame
returns across the frontier and its slot is healed to 3. Without the rebuild the derived pointer
still holds address 1: the thread then accesses the old, moved copy (T1 fails: an update through
it would be lost). With rule V-3 the heal rebuilds it to 3.
-/

namespace Binman
namespace CexDer

open Classical
open Witness (C D lt1)

noncomputable section

def dp0 : DP := fun _ _ => none
def d18 : St := ldSt Witness.w17 0 false 2 0 1 (Witness.w17.slot 0 0)
def dp18 : DP := upd dp0 0 (upd (dp0 0) 0 (some (1, 1)))
def d19 : St := { d18 with ep := d18.ep + 1, cp := .h3wait, q := fun _ => False,
                           buf := fun _ _ => False }
def d20 : St := ckSt C d19 0 (fun i => i = 1)
def d21 : St := { d20 with cp := .copy }
def d22 : St := { d21 with live := upd d21.live 3 True, fld := upd d21.fld 3 (d21.fld 1),
                           oid := upd d21.oid 3 (d21.oid 1), mark := upd d21.mark 3 True,
                           cop := upd d21.cop 1 (some 3) }
def d23 : St := { d22 with rs := upd d22.rs 1 (.moved 3), cop := upd d22.cop 1 none }
def d24 : St :=
  let s1 := healToBuf C d23 (fun r => r = d23.slot 0 1) (d23.cpu 0)
  { s1 with
    slot := upd d23.slot 0 (upd (d23.slot 0) 1 (d23.healR (d23.slot 0 1)))
    deep := upd d23.deep 0 (upd (d23.deep 0) 1 False) }
def p19 : DP := dpKeep d18 d19 dp18
def p20 : DP := dpKeep d19 d20 p19
def p21 : DP := dpKeep d20 d21 p20
def p22 : DP := dpKeep d21 d22 p21
def p23 : DP := dpKeep d22 d23 p22
def p24 : DP := dpKeep d23 d24 p23
def q24 : DP := dpNext d23 d24 p23

macro "dx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
  Witness.fwdR_eq, Witness.fwdOf_moved, Witness.fwdOf_untouched, Witness.fwdOf_pinned,
  Witness.fwdOf_ite, Witness.healR_null, Witness.healR_ptr', upd, init, C, D, alSt, ldSt,
  ckSt, ackSt, healToBuf, healToQ, trSt, chSt, pinSet, pushSet, isMark, colOf,
  Witness.good_null, Witness.good_ptr, Witness.healR_ite, Witness.good_ite, Witness.ite_eq',
  Witness.upd_upd_same, Witness.upd_upd_swap, Witness.w1, Witness.w2, Witness.w3, Witness.w4,
  Witness.w5, Witness.w6, Witness.w7, Witness.w8, Witness.w9, Witness.w10, Witness.w11,
  Witness.w12, Witness.w13, Witness.w14, Witness.w15, Witness.w16, Witness.w17, dpKeep, dpNext,
  dp0, d18, dp18, d19, d20, d21, d22, d23, d24, p19, p20, p21, p22, p23, p24, q24])

macro "dy" : tactic => `(tactic| (dx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem dpU_none (rb : Bool) (s s' : St) : dpU rb s s' dp0 = dp0 := by
  cases rb <;> rfl

theorem lift {s : St} (h : Reach C D s) : ReachD C D false (s, dp0) := by
  induction h with
  | init => exact .init
  | step _ hst ih =>
    have := ReachD.step ih (StepD.base dp0 hst)
    rwa [dpU_none] at this

theorem e17 : Witness.w17.slot 0 0 = .ptr 2 1 2 := by dx
theorem r18 : ReachD C D false (d18, dp0) := by
  have := ReachD.step (lift Witness.r17)
    (StepD.base (rb := false) dp0 (Step.ld Witness.w17 0 false 0 0 1 2 1 2 (by dx) (by dx)
      (by dx) e17))
  rwa [dpU_none] at this
theorem e18 : d18.slot 0 1 = .ptr 1 1 1 := by dy
theorem r18' : ReachD C D false (d18, dp18) :=
  .step r18 (StepD.dmk d18 dp0 0 1 0 1 1 1 (by dy) (by dx) e18)
theorem r19 : ReachD C D false (d19, p19) :=
  .step r18' (StepD.base dp18 (Step.h3 d18 (by dy) ⟨lt1 (by dy), lt1 (by dy)⟩))
theorem r20 : ReachD C D false (d20, p20) :=
  .step r19 (StepD.base p19 (Step.ck d19 0 (fun i => i = 1) (by dx) (by dy) (by dy) (by dy)
    (by dy) (by dy) (by dy) (lt1 (by dy))))
theorem r21 : ReachD C D false (d21, p21) :=
  .step r20 (StepD.base p20 (Step.h3c d20 (by dy) ⟨lt1 (by dy), lt1 (by dy)⟩))
theorem r22 : ReachD C D false (d22, p22) :=
  .step r21 (StepD.base p21 (Step.cpy d21 1 3 (by dy) (by dy) (by dy) (by dy) (by dy) (by dy)
    (by intro u; simp [C]; omega)))
theorem hrs22 : d22.rs 1 = .untouched := by dy
theorem r23 : ReachD C D false (d23, p23) := by
  have h := Step.ins (C := C) (D := D) d22 1 3 (by dy)
  rw [ite_eq_left hrs22] at h
  exact .step r22 (StepD.base p22 h)
theorem r24 : ReachD C D false (d24, p24) :=
  .step r23 (StepD.base p23 (Step.frT d23 0 1 (by dy) (by dy)))

/-- **Counterexample (derived pointers).** With derived pointers left as they are when their
base is forwarded, a reachable state has the base slot healed to the copy (address 3) while the
derived pointer still holds address 1, which is moved; the access through it is enabled (T1
fails). Rule V-3 rebuilds the pointer to 3 in the same step. -/
theorem stale_derived :
    ReachD C D false (d24, p24) ∧ d24.slot 0 1 = .ptr 3 2 1 ∧ p24 0 0 = some (1, 1) ∧
    d24.moved 1 ∧
    StepD C D false (d24, p24) { mu := fun y => y = 1 }
      (ldSt d24 0 false 1 0 2 (d24.slot 0 1),
       dpKeep d24 (ldSt d24 0 false 1 0 2 (d24.slot 0 1)) p24) ∧
    q24 0 0 = some (1, 3) :=
  ⟨r24, by dy, by dy, ⟨3, by dy⟩, StepD.dld d24 p24 0 false 0 1 1 0 2 (by dy) (by dy) (by dy)
    (by dy), by dy⟩

end

end CexDer
end Binman
