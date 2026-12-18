import Binman.Witness

/-!
# Non-vacuity of the field-by-field scan (design switch `fs`)

Design: F4, F5 and `fs` on. One thread, one CPU, each address its own region, two fields per
object. O = address 1, P = address 2, with P.f0 = P.f1 = O stored before the first cycle (so
both carry the colour of epoch 0).

In the first marking the collector scans P one field at a time. It reads the stale P.f0, but
before its heal the thread stores the (current) reference to O into P.f0: the heal
compare-and-swap fails and nothing is pushed. It reads the stale P.f1 and its heal succeeds:
P.f1 is healed and O is pushed. Then O is scanned, and the final round ends marking with both
objects marked.
-/

namespace Binman
namespace WitnessFS

open Classical
open Witness (ite_eq' healR_ite good_ite healR_null healR_ptr' good_null good_ptr upd_upd_same
  upd_upd_swap fwdR_eq fwdOf_moved fwdOf_untouched fwdOf_pinned fwdOf_ite lt1)

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 2, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true, fs := true }

theorem lt2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ u, u < 2 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0
  | 1, _ => exact h1

-- before the first cycle
def z1 : St := alSt C D init 0 1 1
def z2 : St := alSt C D z1 0 0 2
def z3 : St := { z2 with fld := upd z2.fld 2 (upd (z2.fld 2) 0 (z2.slot 0 1)) }
def z4 : St := { z3 with fld := upd z3.fld 2 (upd (z3.fld 2) 1 (z3.slot 0 1)) }
-- the first marking
def z5 : St := { z4 with ep := z4.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def z6 : St := ckSt C z5 0 (fun _ => False)
def z7 : St := { z6 with cp := .trace }
def z8 : St := { z7 with q := fun x => z7.q x ∨ z7.buf 0 x, buf := upd z7.buf 0 (fun _ => False) }
-- the scan of P
def z9 : St := if z8.mark 2 then { z8 with q := upd z8.q 2 False }
  else { z8 with sc := some 2, sd := fun _ => False }
def z10 : St := { z9 with cr := some (0, z9.fld 2 0) }
-- the thread stores the current reference to O into P.f0
def z11 : St := { z10 with fld := upd z10.fld 2 (upd (z10.fld 2) 0 (z10.slot 0 1)) }
def z12 : St := scC z11 2 0 (.ptr 1 0 1)
def z13 : St := { z12 with cr := some (1, z12.fld 2 1) }
def z14 : St := scC z13 2 1 (.ptr 1 0 1)
def z15 : St := { z14 with mark := upd z14.mark 2 True, q := upd z14.q 2 False, sc := none }
-- the scan of O
def z16 : St := if z15.mark 1 then { z15 with q := upd z15.q 1 False }
  else { z15 with sc := some 1, sd := fun _ => False }
def z17 : St := { z16 with cr := some (0, z16.fld 1 0) }
def z18 : St := scC z17 1 0 .null
def z19 : St := { z18 with cr := some (1, z18.fld 1 1) }
def z20 : St := scC z19 1 1 .null
def z21 : St := { z20 with mark := upd z20.mark 1 True, q := upd z20.q 1 False, sc := none }
-- the final round
def z22 : St := { z21 with rstage := 1, r0 := z21.cnt, rc0 := z21.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def z23 : St := { z22 with rbuf := upd z22.rbuf 0 True }
def z24 : St := { z23 with rstage := 2 }
def z25 : St := { z24 with rack := upd z24.rack 0 True }
def z26 : St := { z25 with cp := .ended, rstage := 0 }

macro "cz" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR_eq,
  fwdOf_moved, fwdOf_untouched, fwdOf_pinned, fwdOf_ite, healR_null, healR_ptr', upd, init, C, D,
  alSt, ckSt, ackSt, healToBuf, scC, pinSet, pushSet, isMark, colOf, good_null, good_ptr,
  healR_ite, good_ite, ite_eq', upd_upd_same, upd_upd_swap, z1, z2, z3, z4, z5, z6, z7, z8, z9,
  z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26])

macro "czz" : tactic => `(tactic| (cz <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : Reach C D z1 := .step .init (Step.al init 0 1 1 (by cz) (by cz) (by cz) (by intro u; simp [C]; omega))
theorem r2 : Reach C D z2 := .step r1 (Step.al z1 0 0 2 (by cz) (by cz) (by cz) (by intro u; simp [C]; omega))
theorem r3 : Reach C D z3 :=
  .step r2 (Step.st z2 0 false 0 0 1 2 0 2 (by cz) (by cz) (by cz) (by cz) (by cz))
theorem r4 : Reach C D z4 :=
  .step r3 (Step.st z3 0 false 0 1 1 2 0 2 (by cz) (by cz) (by cz) (by cz) (by cz))
theorem r5 : Reach C D z5 :=
  .step r4 (Step.h1 z4 (by cz) ⟨lt1 (by cz), lt1 (by cz)⟩ (by cz))
theorem r6 : Reach C D z6 :=
  .step r5 (Step.ck z5 0 (fun _ => False) (by cz) (by cz) (by cz) (by cz) (by cz) (by cz)
    (by cz) (lt1 (by cz)))
theorem r7 : Reach C D z7 := .step r6 (Step.h1c z6 (by cz) ⟨lt1 (by cz), lt1 (by cz)⟩)
theorem r8 : Reach C D z8 := .step r7 (Step.fl z7 0 (by cz))
theorem r9 : Reach C D z9 := .step r8 (Step.trM z8 2 rfl (by cz) (by cz) (by cz))
theorem r10 : Reach C D z10 := .step r9 (Step.trR z9 2 0 rfl (by cz) (by cz) (by cz) (by cz))
theorem r11 : Reach C D z11 :=
  .step r10 (Step.st z10 0 false 0 0 1 2 1 2 (by cz) (by cz) (by cz) (by cz) (by cz))
theorem hcr11 : z11.cr = some (0, .ptr 1 0 1) := by cz
theorem r12 : Reach C D z12 := .step r11 (Step.trC z11 2 0 (.ptr 1 0 1) rfl (by cz) hcr11)
theorem r13 : Reach C D z13 := .step r12 (Step.trR z12 2 1 rfl (by cz) (by cz) (by cz) (by cz))
theorem hcr13 : z13.cr = some (1, .ptr 1 0 1) := by cz
theorem r14 : Reach C D z14 := .step r13 (Step.trC z13 2 1 (.ptr 1 0 1) rfl (by cz) hcr13)
theorem r15 : Reach C D z15 := .step r14 (Step.trE z14 2 rfl (by cz) (lt2 (by cz) (by cz)) (by cz))
theorem r16 : Reach C D z16 := .step r15 (Step.trM z15 1 rfl (by cz) (by cz) (by cz))
theorem r17 : Reach C D z17 := .step r16 (Step.trR z16 1 0 rfl (by cz) (by cz) (by cz) (by cz))
theorem hcr17 : z17.cr = some (0, .null) := by cz
theorem r18 : Reach C D z18 := .step r17 (Step.trC z17 1 0 .null rfl (by cz) hcr17)
theorem r19 : Reach C D z19 := .step r18 (Step.trR z18 1 1 rfl (by cz) (by cz) (by cz) (by cz))
theorem hcr19 : z19.cr = some (1, .null) := by cz
theorem r20 : Reach C D z20 := .step r19 (Step.trC z19 1 1 .null rfl (by cz) hcr19)
theorem r21 : Reach C D z21 := .step r20 (Step.trE z20 1 rfl (by cz) (lt2 (by cz) (by cz)) (by cz))
theorem r22 : Reach C D z22 := .step r21 (Step.rS z21 (by cz) (by cz))
theorem r23 : Reach C D z23 := .step r22 (Step.rB5 z22 0 (by cz) (by cz) (by cz) (by cz))
theorem q23 : ∀ x, ¬ z23.q x := by
  intro x
  czz
theorem r24 : Reach C D z24 :=
  .step r23 (Step.rQ5 z23 (by cz) (by cz) (lt1 (by cz)) q23 (lt1 (by cz)))
theorem r25 : Reach C D z25 := .step r24 (Step.rA5 z24 0 (by cz) (by cz) (by cz) (by cz))
theorem r26 : Reach C D z26 :=
  .step r25 (Step.rE5 z25 (by cz) (by cz) (lt1 (by cz)) (lt1 (by cz)) (by cz) (by cz))

/-- **Witness S** (F4, F5 and the field-by-field scan on). During the scan of P the thread
stores into the field the collector has read: the collector's heal fails and pushes nothing;
the heal of the other stale field succeeds and pushes O; marking ends with both objects
marked. -/
theorem witnessS :
    -- the collector has read the stale P.f0 and the thread stores the current reference
    z10.cr = some (0, .ptr 1 0 1) ∧ z11.fld 2 0 = .ptr 1 1 1 ∧
    -- the heal compare-and-swap fails: P.f0 keeps the thread's value, nothing is pushed
    Step C D z11 { co := fun y => y = 2, hd := fun y => ∃ e o, Ref.ptr 1 0 1 = .ptr y e o ∧
        (Ref.ptr 1 0 1).good z11.ep = false } z12 ∧
    z12.fld 2 0 = .ptr 1 1 1 ∧ z12.ccnt = z11.ccnt ∧
    -- the heal of the stale P.f1 succeeds and pushes O
    z13.fld 2 1 = .ptr 1 0 1 ∧ z14.fld 2 1 = .ptr 1 1 1 ∧ z14.ccnt = z13.ccnt + 1 ∧
    -- marking ends with both objects marked
    Reach C D z26 ∧ z26.cp = .ended ∧ z26.mark 1 ∧ z26.mark 2 := by
  refine ⟨by cz, by cz, Step.trC z11 2 0 (.ptr 1 0 1) rfl (by cz) hcr11, by cz, by cz, by cz,
    by cz, by cz, r26, by cz, by cz, by cz⟩

end

end WitnessFS
end Binman
