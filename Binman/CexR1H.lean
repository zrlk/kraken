import Binman.CexR1
import Binman.ThmR1

/-!
# Handler pins with separate handler slots

The two traces of `Binman/CexR1.lean` replayed in the system with separate handler slots
(`Binman/R1H.lean`): the thread uses slots 0 to 2 (0 to 4 in the second trace), the handler the
slots above. Both satisfy the rule at choose with the handlers' roots, and in both the handler
pins y. So the bound of `Binman/ThmR1.lean` is not zero in general: y became handler-reachable,
untouched, after choose, through a thread's store into a handler-reachable object.
-/

namespace Binman
namespace CexR1

open Classical

noncomputable section

/-- The handler's slots in the first trace. -/
def HSb : Nat → Prop := fun i => 3 ≤ i

theorem u1 : ReachS C D HSb s1 :=
  .step .init (StepS.al init 0 0 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega) (by simp [HSb]))
theorem u2 : ReachS C D HSb s2 :=
  .step u1 (StepS.al s1 0 1 2 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega) (by simp [HSb]))
theorem u3 : ReachS C D HSb s3 := .step u2 (StepS.rb s2 0 0 0 2 (by cx) (by cx) (by cx) (by simp [HSb]) (by simp [HSb]))
theorem u4 : ReachS C D HSb s4 :=
  .step u3 (StepS.h1 s3 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩ (by cx))
theorem u5 : ReachS C D HSb s5 :=
  .step u4 (StepS.ck s4 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt1 (by cx)))
theorem u6 : ReachS C D HSb s6 :=
  .step u5 (StepS.h1c s5 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩)
theorem u7 : ReachS C D HSb s7 := .step u6 (StepS.fl s6 0 (by cx))
theorem u8 : ReachS C D HSb s8 := .step u7 (StepS.tr s7 1 (by cx) (by cx) rfl (by cx))
theorem u9 : ReachS C D HSb s9 := .step u8 (StepS.tr s8 2 (by cx) (by cx; exact ⟨0, ⟨2, 1, by simp⟩, by simp⟩) rfl (by cx))
theorem u10 : ReachS C D HSb s10 := .step u9 (StepS.rS s9 (by cx) (by cx))
theorem u11 : ReachS C D HSb s11 :=
  .step u10 (StepS.rB5 s10 0 (by cx) (by cx) (by cx) (by cx))
theorem u12 : ReachS C D HSb s12 :=
  .step u11 (StepS.rQ5 s11 (by cx) (by cx) (lt1 (by cx)) q11 (lt1 (by cx)))
theorem u13 : ReachS C D HSb s13 :=
  .step u12 (StepS.rA5 s12 0 (by cx) (by cx) (by cx) (by cx))
theorem u14 : ReachS C D HSb s14 :=
  .step u13 (StepS.rE5 s13 (by cx) (by cx) (lt1 (by cx)) (lt1 (by cx)) (by cx) (by cx))

/-- At choose, only A is reachable from the handlers' roots. -/
theorem hr14S {a : Nat} (h : HRchS C HSb s15 a) : a = 1 := by
  induction h with
  | slot t i a e o ht h =>
    have ht0 : t = 0 := by simp [C] at ht; omega
    subst ht0
    simp only [HSb] at h
    cxa
    omega
  | cl c k a e o hc h =>
    have hc0 : c = 0 := by simp [C] at hc; omega
    subst hc0
    cxa
    omega
  | fld x f a e o _ h ih => subst ih; cxa
  | _ => first | simp_all | cxa

theorem u15 : ReachS C D HSb s15 :=
  .step u14 (StepS.ch s14 E (by cx) (by intro r _; cx)
    (by intro r hr u; simp [C, E] at hr ⊢; omega)
    (by intro a ha h; have := hr14S h; subst this; simp [C, E] at ha))
theorem u16 : ReachS C D HSb s16 :=
  .step u15 (StepS.st s15 0 false 0 0 1 1 1 1 (by cx) (by cx) (by cx) (by cx) (by cx) (by simp [Own, HSb]) (by simp [Own, HSb]))
theorem u17 : ReachS C D HSb s17 := .step u16 (StepS.nul s16 0 false 1 (by cx) (by cx) (by simp [Own, HSb]))
theorem u18 : ReachS C D HSb s18 :=
  .step u17 (StepS.h3 s17 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩)
theorem u19 : ReachS C D HSb s19 :=
  .step u18 (StepS.ck s18 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt1 (by cx)))
theorem u20 : ReachS C D HSb s20 := .step u19 (StepS.rc s19 0 0 3 (by cx) (by cx) (by simp [HSb]))
theorem u21 : ReachS C D HSb s21 :=
  .step u20 (StepS.ld s20 0 true 3 0 4 1 2 1 (by cx) (by cx) (by cx) (by cx) (by simp [Own, HSb]) (by simp [Own, HSb]))
theorem u22 : ReachS C D HSb s22 :=
  .step u21 (StepS.sl s21 0 true 1 0 4 (.ptr 1 2 1) 2 1 2 (by cx))

/-- **Handler pin with separate handler slots.** The guarded system with the handlers' roots
reaches the handler's slow path that pins the untouched evacuation-set object y. -/
theorem handler_pins_sep :
    ReachS C D HSb s21 ∧ s21.pc 0 true = .slow 1 0 4 (.ptr 1 2 1) (.ptr 2 1 2) ∧
      ¬ isMark s21.ep ∧ s21.ev (C.reg 2) ∧ s21.rs 2 = .untouched ∧
      ReachS C D HSb s22 ∧ s22.rs 2 = .pinned :=
  ⟨u21, by cx, by cx, by cx, rs21, u22, rs22⟩

end

namespace W

noncomputable section

/-- The handler's slots in the second trace. -/
def HSw : Nat → Prop := fun i => 5 ≤ i

theorem u1 : ReachS C D HSw s1 :=
  .step .init (StepS.al init 0 0 1 (by cw) (by cw) (by cw) (by intro u; simp [C]; omega) (by simp [HSw]))
theorem u2 : ReachS C D HSw s2 :=
  .step u1 (StepS.al s1 0 1 2 (by cw) (by cw) (by cw) (by intro u; simp [C]; omega) (by simp [HSw]))
theorem u3 : ReachS C D HSw s3 :=
  .step u2 (StepS.al s2 0 2 3 (by cw) (by cw) (by cw) (by intro u; simp [C]; omega) (by simp [HSw]))
theorem u4 : ReachS C D HSw s4 :=
  .step u3 (StepS.st s3 0 false 2 0 1 3 0 3 (by cw) (by cw) (by cw) (by cw) (by cw) (by simp [Own, HSw]) (by simp [Own, HSw]))
theorem u5 : ReachS C D HSw s5 := .step u4 (StepS.nul s4 0 false 1 (by cw) (by cw) (by simp [Own, HSw]))
theorem u6 : ReachS C D HSw s6 := .step u5 (StepS.rb s5 0 0 0 4 (by cw) (by cw) (by cw) (by simp [HSw]) (by simp [HSw]))
theorem u7 : ReachS C D HSw s7 :=
  .step u6 (StepS.h1 s6 (by cw) ⟨lt1 (by cw), lt1 (by cw)⟩ (by cw))
theorem u8 : ReachS C D HSw s8 :=
  .step u7 (StepS.ck s7 0 (fun _ => False) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)
    (by cw) (lt1 (by cw)))
theorem u9 : ReachS C D HSw s9 :=
  .step u8 (StepS.h1c s8 (by cw) ⟨lt1 (by cw), lt1 (by cw)⟩)
theorem u10 : ReachS C D HSw s10 := .step u9 (StepS.fl s9 0 (by cw))
theorem u11 : ReachS C D HSw s11 := .step u10 (StepS.tr s10 1 (by cw) (by cw) rfl (by cw))
theorem u12 : ReachS C D HSw s12 :=
  .step u11 (StepS.tr s11 3 (by cw) (by cw; exact ⟨0, ⟨3, 2, by simp⟩, by simp⟩) rfl (by cw))
theorem u13 : ReachS C D HSw s13 :=
  .step u12 (StepS.tr s12 2 (by cw) (by cw; exact Or.inr ⟨0, 2, 0, by simp⟩) rfl (by cw))
theorem u14 : ReachS C D HSw s14 := .step u13 (StepS.rS s13 (by cw) (by cw))
theorem u15 : ReachS C D HSw s15 :=
  .step u14 (StepS.rB5 s14 0 (by cw) (by cw) (by cw) (by cw))
theorem u16 : ReachS C D HSw s16 :=
  .step u15 (StepS.rQ5 s15 (by cw) (by cw) (lt1 (by cw)) q15 (lt1 (by cw)))
theorem u17 : ReachS C D HSw s17 :=
  .step u16 (StepS.rA5 s16 0 (by cw) (by cw) (by cw) (by cw))
theorem u18 : ReachS C D HSw s18 :=
  .step u17 (StepS.rE5 s17 (by cw) (by cw) (lt1 (by cw)) (lt1 (by cw)) (by cw) (by cw))

/-- At choose, only A is reachable from the handlers' roots. -/
theorem hr18S {a : Nat} (h : HRchS C HSw s19 a) : a = 1 := by
  induction h with
  | slot t i a e o ht h =>
    have ht0 : t = 0 := by simp [C] at ht; omega
    subst ht0
    simp only [HSw] at h
    cwa
    omega
  | cl c k a e o hc h =>
    have hc0 : c = 0 := by simp [C] at hc; omega
    subst hc0
    cwa
    omega
  | fld x f a e o _ h ih => subst ih; cwa
  | _ => first | simp_all | cwa

theorem u19 : ReachS C D HSw s19 :=
  .step u18 (StepS.ch s18 E (by cw) (by intro r _; cw)
    (by intro r hr u; simp [C, E] at hr ⊢; omega)
    (by intro a ha h; have := hr18S h; subst this; simp [C, E] at ha))
theorem u20 : ReachS C D HSw s20 :=
  .step u19 (StepS.h3 s19 (by cw) ⟨lt1 (by cw), lt1 (by cw)⟩)
theorem u21 : ReachS C D HSw s21 :=
  .step u20 (StepS.ck s20 0 (fun _ => False) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)
    (by cw) (lt1 (by cw)))
theorem u22 : ReachS C D HSw s22 :=
  .step u21 (StepS.st s21 0 false 0 0 2 1 2 1 (by cw) (by cw) (by cw) (by cw) (by cw) (by simp [Own, HSw]) (by simp [Own, HSw]))
theorem u23 : ReachS C D HSw s23 := .step u22 (StepS.rc s22 0 0 5 (by cw) (by cw) (by simp [HSw]))
theorem u24 : ReachS C D HSw s24 :=
  .step u23 (StepS.ld s23 0 true 5 0 6 1 2 1 (by cw) (by cw) (by cw) (by cw) (by simp [Own, HSw]) (by simp [Own, HSw]))
theorem u25 : ReachS C D HSw s25 :=
  .step u24 (StepS.ld s24 0 true 6 0 7 3 2 3 (by cw) (by cw) (by cw) (by cw) (by simp [Own, HSw]) (by simp [Own, HSw]))

/-- **Handler pin after every thread has flipped, with separate handler slots.** -/
theorem handler_pins_late_sep :
    ReachS C D HSw s25 ∧ s21.cp = .h3wait ∧ s21.seen 0 = s21.ep ∧
      s25.pc 0 true = .slow 3 0 7 (.ptr 3 2 3) (.ptr 2 1 2) ∧
      ¬ isMark s25.ep ∧ s25.ev (C.reg 2) ∧ s25.rs 2 = .untouched :=
  ⟨u25, by cw, by cw, by cw, by cw, by cw, rs25⟩

end

end W

end CexR1
end Binman
