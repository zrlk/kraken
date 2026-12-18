import Binman.CS
import Binman.Witness

/-!
# Witness: a compare-and-swap that succeeds after one heal

On witness A's run (`Binman/Witness.lean`), after the thread has loaded P.f0 and healed it to
the copy 3 of object 1 (slot 1 holds `.ptr 3 2 1`), P.f1 still holds the stale `.ptr 1 1 1` to
the same object. The thread compare-and-swaps P.f1, expecting slot 1, storing slot 0 (P):

1. the word compare fails (address 1 and colour M0 against address 3 and colour R), although
   both denote the same object (`csNo`);
2. the thread loads P.f1 into slot 2: the slow path finds the forwarding entry and the heal
   stores `.ptr 3 2 1` into P.f1 and slot 2;
3. the reference compare of slot 2 with slot 1 is equal (`eqr`), so the expected value is kept;
4. the retried word compare succeeds and P.f1 becomes P (`csOk`).

Second witness (`witnessCol`), a colour-only mismatch at the same address: in cycle 2's marking
(epoch 3, colour M1) P.f0 still holds `.ptr 3 2 1` (colour R) while the thread's slot 1, healed
at its checkpoint, holds `.ptr 3 3 1`. Same address and object, different words: the word
compare fails, one load heals P.f0 to `.ptr 3 3 1` (pushing 3), and the retry succeeds.
-/

namespace Binman
namespace WitnessCS

open Classical
open Witness (C D a22 a23 a24 a25 a26 a27 a28 a29 a30 ra25 ra30)

noncomputable section

def c1 : St := ldSt a25 0 false 2 1 2 (a25.slot 0 0)
def c2 : St := slSt C c1 0 false 2 1 2 (.ptr 2 2 2) 1 1 1
def c3 : St := hlSt c2 0 false 2 1 2 (.ptr 1 1 1) (.ptr 3 2 1)
def c4 : St := { c3 with fld := upd c3.fld 2 (upd (c3.fld 2) 1 (c3.slot 0 0)) }

def d1 : St := ldSt a30 0 false 2 0 2 (a30.slot 0 0)
def d2 : St := slSt C d1 0 false 2 0 2 (.ptr 2 3 2) 3 2 1
def d3 : St := hlSt d2 0 false 2 0 2 (.ptr 3 2 1) (.ptr 3 3 1)
def d4 : St := { d3 with fld := upd d3.fld 2 (upd (d3.fld 2) 0 (d3.slot 0 0)) }

macro "cz" : tactic => `(tactic| ((try simp only [c1, c2, c3, c4, d1, d2, d3, d4]) <;> cx <;>
  (try simp [Ref.word, Ref.sameMod, Ref.ident, colOf])))

theorem s25 : a25.slot 0 0 = .ptr 2 2 2 := by cz
theorem f25 : a25.fld 2 1 = .ptr 1 1 1 := by cz
theorem k25 : a25.slot 0 1 = .ptr 3 2 1 := by cz

theorem ra25c : ReachC C D a25 := ReachC.ofReach Witness.ra25

theorem no25 : StepC C D a25 { mu := fun y => y = 2 } a25 :=
  StepC.csNo a25 0 false 0 1 1 2 2 2 (by cz) (by cz) (by cz) s25
    (by rw [f25, k25]; simp [Ref.word, colOf])

theorem rc1 : ReachC C D c1 :=
  .step ra25c (.base (Step.ld a25 0 false 0 1 2 2 2 2 (by cz) (by cz) (by cz) s25))
theorem rc2 : ReachC C D c2 :=
  .step rc1 (.base (Step.sl c1 0 false 2 1 2 (.ptr 2 2 2) 1 1 1 (by cz)))
theorem rc3 : ReachC C D c3 :=
  .step rc2 (.base (Step.hl c2 0 false 2 1 2 (.ptr 2 2 2) (.ptr 1 1 1) (.ptr 3 2 1) (by cz)))

theorem s3 : c3.slot 0 0 = .ptr 2 2 2 := by cz
theorem j3 : c3.slot 0 2 = .ptr 3 2 1 := by cz
theorem k3 : c3.slot 0 1 = .ptr 3 2 1 := by cz
theorem f3 : c3.fld 2 1 = .ptr 3 2 1 := by cz

theorem eq3 : StepC C D c3 {} c3 := StepC.eqr c3 0 false 2 1 (by cz) (by cz) (by cz)

theorem rc4 : ReachC C D c4 :=
  .step rc3 (StepC.csOk c3 0 false 0 1 1 0 2 2 2 (by cz) (by cz) (by cz) (by cz) s3 (by decide)
    (by rw [f3, k3]))

/-- **Witness.** A compare-and-swap whose expected reference and field value denote the same
object with different words fails its word compare, heals the field through one load, compares
equal modulo colour, and succeeds on the retry. -/
theorem witnessCS :
    ReachC C D a25 ∧ a25.fld 2 1 = .ptr 1 1 1 ∧ a25.slot 0 1 = .ptr 3 2 1 ∧
    (a25.fld 2 1).word ≠ (a25.slot 0 1).word ∧ (a25.fld 2 1).ident = (a25.slot 0 1).ident ∧
    StepC C D a25 { mu := fun y => y = 2 } a25 ∧
    ReachC C D c3 ∧ c3.fld 2 1 = .ptr 3 2 1 ∧ (c3.slot 0 2).sameMod (c3.slot 0 1) = true ∧
    StepC C D c3 {} c3 ∧
    ReachC C D c4 ∧ c4.fld 2 1 = .ptr 2 2 2 := by
  refine ⟨ra25c, f25, k25, ?_, ?_, no25, rc3, f3, ?_, eq3, rc4, ?_⟩
  · rw [f25, k25]; simp [Ref.word, colOf]
  · rw [f25, k25]; rfl
  · rw [j3, k3]; rfl
  · show (upd c3.fld 2 (upd (c3.fld 2) 1 (c3.slot 0 0))) 2 1 = _
    rw [upd_same, upd_same, s3]

theorem s30 : a30.slot 0 0 = .ptr 2 3 2 := by cz
theorem f30 : a30.fld 2 0 = .ptr 3 2 1 := by cz
theorem k30 : a30.slot 0 1 = .ptr 3 3 1 := by cz

theorem ra30c : ReachC C D a30 := ReachC.ofReach Witness.ra30

theorem no30 : StepC C D a30 { mu := fun y => y = 2 } a30 :=
  StepC.csNo a30 0 false 0 0 1 2 3 2 (by cz) (by cz) (by cz) s30
    (by rw [f30, k30]; simp [Ref.word, colOf])

theorem rd1 : ReachC C D d1 :=
  .step ra30c (.base (Step.ld a30 0 false 0 0 2 2 3 2 (by cz) (by cz) (by cz) s30))
theorem rd2 : ReachC C D d2 :=
  .step rd1 (.base (Step.sl d1 0 false 2 0 2 (.ptr 2 3 2) 3 2 1 (by cz)))
theorem rd3 : ReachC C D d3 :=
  .step rd2 (.base (Step.hl d2 0 false 2 0 2 (.ptr 2 3 2) (.ptr 3 2 1) (.ptr 3 3 1) (by cz)))

theorem sd3 : d3.slot 0 0 = .ptr 2 3 2 := by cz
theorem jd3 : d3.slot 0 2 = .ptr 3 3 1 := by cz
theorem kd3 : d3.slot 0 1 = .ptr 3 3 1 := by cz
theorem fd3 : d3.fld 2 0 = .ptr 3 3 1 := by cz

theorem rd4 : ReachC C D d4 :=
  .step rd3 (StepC.csOk d3 0 false 0 0 1 0 2 3 2 (by cz) (by cz) (by cz) (by cz) sd3 (by decide)
    (by rw [fd3, kd3]))

/-- **Witness, colour only.** The field and the expected reference have the same address and
object but different colours; the word compare fails, one load heals the field, the reference
compare is equal, and the retry succeeds. -/
theorem witnessCol :
    ReachC C D a30 ∧ a30.fld 2 0 = .ptr 3 2 1 ∧ a30.slot 0 1 = .ptr 3 3 1 ∧
    (a30.fld 2 0).word ≠ (a30.slot 0 1).word ∧ (a30.fld 2 0).sameMod (a30.slot 0 1) = true ∧
    StepC C D a30 { mu := fun y => y = 2 } a30 ∧
    ReachC C D d3 ∧ d3.fld 2 0 = .ptr 3 3 1 ∧ (d3.slot 0 2).sameMod (d3.slot 0 1) = true ∧
    ReachC C D d4 ∧ d4.fld 2 0 = .ptr 2 3 2 := by
  refine ⟨ra30c, f30, k30, ?_, ?_, no30, rd3, fd3, ?_, rd4, ?_⟩
  · rw [f30, k30]; simp [Ref.word, colOf]
  · rw [f30, k30]; rfl
  · rw [jd3, kd3]; rfl
  · show (upd d3.fld 2 (upd (d3.fld 2) 0 (d3.slot 0 0))) 2 0 = _
    rw [upd_same, upd_same, sd3]

end

end WitnessCS
end Binman
