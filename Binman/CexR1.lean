import Binman.R1

/-!
# Keeping handler-reachable regions out of the evacuation set does not stop handler pins

Design: F4 and F5 on, one thread, one CPU, each address its own region. A = address 1 (held in
a closure of CPU 0, so handler-reachable), y = address 2 (held by the thread only).

Trace: the thread allocates A and y and publishes A in closure 0 (`rb`). Cycle 1 marks both.
Choose picks the evacuation set {region of y}; the guard of `StepR` holds, since y is not
handler-reachable (A's fields are null). Then, between choose and H3, the thread (flipped to
the marking epoch, so its reference to y is good and the store has no barrier) stores y into
A.f0 and drops its own reference. H3 flips the thread; nothing pins y (no slot holds it, and
the closure names A). A handler then reads closure 0 and loads A.f0: the reference to y has
the marking colour, the slow path runs in the relocation epoch, and y is untouched in the
evacuation set, so the handler pins it.

No thread is unflipped at the store, and any thread holding a reference to an evacuation-set
object can open the window. Namespace `W` shows that the window does not close at H3: a stale
reference left in a field before choose becomes handler-reachable through a later store of a
good reference.
-/

namespace Binman
namespace CexR1

open Classical

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 1, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

def s1 : St := alSt C D init 0 0 1
def s2 : St := alSt C D s1 0 1 2
def s3 : St :=
  let c := s2.cpu 0
  let s1 := healToBuf C s2 (fun r => r = s2.slot 0 0 ∨ r = s2.cl c 0) c
  { s1 with
    cl := upd s2.cl c (upd (s2.cl c) 0 (s2.healR (s2.slot 0 0)))
    slot := upd s2.slot 0 (upd (s2.slot 0) 2 (s2.healR (s2.cl c 0))) }
def s4 : St := { s3 with ep := s3.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def s5 : St := ckSt C s4 0 (fun _ => False)
def s6 : St := { s5 with cp := .trace }
def s7 : St := { s6 with q := fun x => s6.q x ∨ s6.buf 0 x, buf := upd s6.buf 0 (fun _ => False) }
def s8 : St := trSt s7 1
def s9 : St := trSt s8 2
def s10 : St := { s9 with rstage := 1, r0 := s9.cnt, rc0 := s9.ccnt,
                          rack := fun _ => False, rbuf := fun _ => False }
def s11 : St := { s10 with rbuf := upd s10.rbuf 0 True }
def s12 : St := { s11 with rstage := 2 }
def s13 : St := { s12 with rack := upd s12.rack 0 True }
def s14 : St := { s13 with cp := .ended, rstage := 0 }
def E : Nat → Prop := fun r => r = 2
def s15 : St := chSt C s14 E
def s16 : St := { s15 with fld := upd s15.fld 1 (upd (s15.fld 1) 0 (s15.slot 0 1)) }
def s17 : St := { s16 with slot := upd s16.slot 0 (upd (s16.slot 0) 1 .null) }
def s18 : St := { s17 with ep := s17.ep + 1, cp := .h3wait, q := fun _ => False,
                           buf := fun _ _ => False }
def s19 : St := ckSt C s18 0 (fun _ => False)
def s20 : St := { s19 with slot := upd s19.slot 0 (upd (s19.slot 0) 3 (s19.cl (s19.cpu 0) 0)) }
def s21 : St := ldSt s20 0 true 1 0 4 (s20.slot 0 3)
def s22 : St := slSt C s21 0 true 1 0 4 (.ptr 1 2 1) 2 1 2

theorem lt1 {P : Nat → Prop} (h0 : P 0) : ∀ u, u < 1 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0

theorem hR_null (s : St) : s.healR .null = .null := rfl
theorem hR_ptr (s : St) (a e o : Nat) : s.healR (.ptr a e o) = .ptr (s.fwdA a) s.ep o := rfl
theorem hR_ite (s : St) (c : Prop) [Decidable c] (a b : Ref) :
    s.healR (if c then a else b) = if c then s.healR a else s.healR b := by split <;> rfl
theorem ite_eq' {α : Sort _} {c : Prop} [Decidable c] {a b x : α} :
    ((if c then a else b) = x) ↔ (c ∧ a = x) ∨ (¬ c ∧ b = x) := by
  by_cases h : c <;> simp [h]

macro "cx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  hR_null, hR_ptr, hR_ite, ite_eq', upd, init, C, D, E, alSt, ldSt, slSt, hlSt, ckSt, ackSt,
  healToBuf, healToQ, trSt, chSt, pinSet, pushSet, isMark, colOf, Ref.good, s1, s2, s3, s4, s5,
  s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22])

macro "cxa" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  hR_null, hR_ptr, hR_ite, ite_eq', upd, init, C, D, E, alSt, ldSt, slSt, hlSt, ckSt, ackSt,
  healToBuf, healToQ, trSt, chSt, pinSet, pushSet, isMark, colOf, Ref.good, s1, s2, s3, s4, s5,
  s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22] at *)

macro "nb" : tactic => `(tactic| (intro h; cxa))

theorem r1 : ReachR C D s1 :=
  .step .init (.base (Step.al init 0 0 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega)) (by nb))
theorem r2 : ReachR C D s2 :=
  .step r1 (.base (Step.al s1 0 1 2 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega)) (by nb))
theorem r3 : ReachR C D s3 := .step r2 (.base (Step.rb s2 0 0 0 2 (by cx) (by cx) (by cx)) (by nb))
theorem r4 : ReachR C D s4 :=
  .step r3 (.base (Step.h1 s3 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩ (by cx)) (by nb))
theorem r5 : ReachR C D s5 :=
  .step r4 (.base (Step.ck s4 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt1 (by cx))) (by nb))
theorem r6 : ReachR C D s6 :=
  .step r5 (.base (Step.h1c s5 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩) (by nb))
theorem r7 : ReachR C D s7 := .step r6 (.base (Step.fl s6 0 (by cx)) (by nb))
theorem r8 : ReachR C D s8 := .step r7 (.base (Step.tr s7 1 (by cx) (by cx) rfl (by cx)) (by nb))
theorem r9 : ReachR C D s9 := .step r8 (.base (Step.tr s8 2 (by cx) (by cx; exact ⟨0, ⟨2, 1, by simp⟩, by simp⟩) rfl (by cx)) (by nb))
theorem r10 : ReachR C D s10 := .step r9 (.base (Step.rS s9 (by cx) (by cx)) (by nb))
theorem r11 : ReachR C D s11 :=
  .step r10 (.base (Step.rB5 s10 0 (by cx) (by cx) (by cx) (by cx)) (by nb))
theorem q11 : ∀ x, ¬ s11.q x := by
  intro x; cx
  intro h2 h1
  refine ⟨fun h => h1 h.symm, ?_⟩
  intro a b c _ h
  rcases h with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
theorem r12 : ReachR C D s12 :=
  .step r11 (.base (Step.rQ5 s11 (by cx) (by cx) (lt1 (by cx)) q11 (lt1 (by cx))) (by nb))
theorem r13 : ReachR C D s13 :=
  .step r12 (.base (Step.rA5 s12 0 (by cx) (by cx) (by cx) (by cx)) (by nb))
theorem r14 : ReachR C D s14 :=
  .step r13 (.base (Step.rE5 s13 (by cx) (by cx) (lt1 (by cx)) (lt1 (by cx)) (by cx) (by cx))
    (by nb))

/-- At choose, only A is handler-reachable. -/
theorem hr14 {a : Nat} (h : HRch C s14 a) : a = 1 := by
  induction h with
  | cl c k a e o hc h =>
    have hc0 : c = 0 := by simp [C] at hc; omega
    subst hc0
    cxa
    omega
  | fld x f a e o _ h ih => subst ih; cxa
  | _ => simp_all

theorem r15 : ReachR C D s15 :=
  .step r14 (StepR.ch s14 E (by cx) (by intro r _; cx)
    (by intro r hr u; simp [C, E] at hr ⊢; omega)
    (by intro r hr a ha h; have := hr14 h; subst this; simp [C, E] at ha hr; omega))
theorem r16 : ReachR C D s16 :=
  .step r15 (.base (Step.st s15 0 false 0 0 1 1 1 1 (by cx) (by cx) (by cx) (by cx) (by cx)) (by nb))
theorem r17 : ReachR C D s17 := .step r16 (.base (Step.nul s16 0 false 1 (by cx) (by cx)) (by nb))
theorem r18 : ReachR C D s18 :=
  .step r17 (.base (Step.h3 s17 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩) (by nb))
theorem r19 : ReachR C D s19 :=
  .step r18 (.base (Step.ck s18 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt1 (by cx))) (by nb))
theorem r20 : ReachR C D s20 := .step r19 (.base (Step.rc s19 0 0 3 (by cx) (by cx)) (by nb))
theorem r21 : ReachR C D s21 :=
  .step r20 (.base (Step.ld s20 0 true 3 0 4 1 2 1 (by cx) (by cx) (by cx) (by cx)) (by nb))
theorem r22 : ReachR C D s22 :=
  .step r21 (.base (Step.sl s21 0 true 1 0 4 (.ptr 1 2 1) 2 1 2 (by cx)) (by nb))

theorem rs21 : s21.rs 2 = .untouched := by
  cx; intros; omega

theorem rs22 : s22.rs 2 = .pinned := by
  have hm : ¬ isMark s21.ep := by cx
  have he : s21.ev (C.reg 2) := by cx
  show (if ¬ isMark s21.ep ∧ s21.ev (C.reg 2) ∧ s21.rs 2 = .untouched then upd s21.rs 2 .pinned
    else s21.rs) 2 = .pinned
  split
  · simp [upd]
  · rename_i h; exact absurd ⟨hm, he, rs21⟩ h

/-- **Handler pin under the rule.** In the guarded system, a handler's slow path in the
relocation epoch meets the untouched evacuation-set object y and pins it. -/
theorem handler_pins :
    ReachR C D s21 ∧ s21.pc 0 true = .slow 1 0 4 (.ptr 1 2 1) (.ptr 2 1 2) ∧
      ¬ isMark s21.ep ∧ s21.ev (C.reg 2) ∧ s21.rs 2 = .untouched ∧
      ReachR C D s22 ∧ s22.rs 2 = .pinned :=
  ⟨r21, by cx, by cx, by cx, rs21, r22, rs22⟩

end

/-! ## The window does not close at H3

A = 1 (published in closure 0), y = 2 (evacuation set), B = 3 with B.f0 = y from before choose.
The thread drops its own reference to y before the cycle. After H3 has flipped the thread (its
slots name A and B only, so nothing is pinned), the thread stores B into A.f0: y becomes
handler-reachable through B, whose field still holds the stale marking-colour reference. The
handler loads A.f0 (good), then B.f0 (bad) and pins y. -/

namespace W

noncomputable section

def s1 : St := alSt C D init 0 0 1
def s2 : St := alSt C D s1 0 1 2
def s3 : St := alSt C D s2 0 2 3
def s4 : St := { s3 with fld := upd s3.fld 3 (upd (s3.fld 3) 0 (s3.slot 0 1)) }
def s5 : St := { s4 with slot := upd s4.slot 0 (upd (s4.slot 0) 1 .null) }
def s6 : St :=
  let c := s5.cpu 0
  let s1 := healToBuf C s5 (fun r => r = s5.slot 0 0 ∨ r = s5.cl c 0) c
  { s1 with
    cl := upd s5.cl c (upd (s5.cl c) 0 (s5.healR (s5.slot 0 0)))
    slot := upd s5.slot 0 (upd (s5.slot 0) 4 (s5.healR (s5.cl c 0))) }
def s7 : St := { s6 with ep := s6.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def s8 : St := ckSt C s7 0 (fun _ => False)
def s9 : St := { s8 with cp := .trace }
def s10 : St := { s9 with q := fun x => s9.q x ∨ s9.buf 0 x, buf := upd s9.buf 0 (fun _ => False) }
def s11 : St := trSt s10 1
def s12 : St := trSt s11 3
def s13 : St := trSt s12 2
def s14 : St := { s13 with rstage := 1, r0 := s13.cnt, rc0 := s13.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def s15 : St := { s14 with rbuf := upd s14.rbuf 0 True }
def s16 : St := { s15 with rstage := 2 }
def s17 : St := { s16 with rack := upd s16.rack 0 True }
def s18 : St := { s17 with cp := .ended, rstage := 0 }
def s19 : St := chSt C s18 E
def s20 : St := { s19 with ep := s19.ep + 1, cp := .h3wait, q := fun _ => False,
                           buf := fun _ _ => False }
def s21 : St := ckSt C s20 0 (fun _ => False)
def s22 : St := { s21 with fld := upd s21.fld 1 (upd (s21.fld 1) 0 (s21.slot 0 2)) }
def s23 : St := { s22 with slot := upd s22.slot 0 (upd (s22.slot 0) 5 (s22.cl (s22.cpu 0) 0)) }
def s24 : St := ldSt s23 0 true 1 0 6 (s23.slot 0 5)
def s25 : St := ldSt s24 0 true 3 0 7 (s24.slot 0 6)
def s26 : St := slSt C s25 0 true 3 0 7 (.ptr 3 2 3) 2 1 2

macro "cw" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  hR_null, hR_ptr, hR_ite, ite_eq', upd, init, C, D, E, alSt, ldSt, slSt, hlSt, ckSt, ackSt,
  healToBuf, healToQ, trSt, chSt, pinSet, pushSet, isMark, colOf, Ref.good, s1, s2, s3, s4, s5,
  s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24,
  s25, s26])

macro "cwa" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  hR_null, hR_ptr, hR_ite, ite_eq', upd, init, C, D, E, alSt, ldSt, slSt, hlSt, ckSt, ackSt,
  healToBuf, healToQ, trSt, chSt, pinSet, pushSet, isMark, colOf, Ref.good, s1, s2, s3, s4, s5,
  s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24,
  s25, s26] at *)

macro "nw" : tactic => `(tactic| (intro h; cwa))

theorem r1 : ReachR C D s1 :=
  .step .init (.base (Step.al init 0 0 1 (by cw) (by cw) (by cw) (by intro u; simp [C]; omega)) (by nw))
theorem r2 : ReachR C D s2 :=
  .step r1 (.base (Step.al s1 0 1 2 (by cw) (by cw) (by cw) (by intro u; simp [C]; omega)) (by nw))
theorem r3 : ReachR C D s3 :=
  .step r2 (.base (Step.al s2 0 2 3 (by cw) (by cw) (by cw) (by intro u; simp [C]; omega)) (by nw))
theorem r4 : ReachR C D s4 :=
  .step r3 (.base (Step.st s3 0 false 2 0 1 3 0 3 (by cw) (by cw) (by cw) (by cw) (by cw)) (by nw))
theorem r5 : ReachR C D s5 := .step r4 (.base (Step.nul s4 0 false 1 (by cw) (by cw)) (by nw))
theorem r6 : ReachR C D s6 := .step r5 (.base (Step.rb s5 0 0 0 4 (by cw) (by cw) (by cw)) (by nw))
theorem r7 : ReachR C D s7 :=
  .step r6 (.base (Step.h1 s6 (by cw) ⟨lt1 (by cw), lt1 (by cw)⟩ (by cw)) (by nw))
theorem r8 : ReachR C D s8 :=
  .step r7 (.base (Step.ck s7 0 (fun _ => False) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)
    (by cw) (lt1 (by cw))) (by nw))
theorem r9 : ReachR C D s9 :=
  .step r8 (.base (Step.h1c s8 (by cw) ⟨lt1 (by cw), lt1 (by cw)⟩) (by nw))
theorem r10 : ReachR C D s10 := .step r9 (.base (Step.fl s9 0 (by cw)) (by nw))
theorem r11 : ReachR C D s11 := .step r10 (.base (Step.tr s10 1 (by cw) (by cw) rfl (by cw)) (by nw))
theorem r12 : ReachR C D s12 :=
  .step r11 (.base (Step.tr s11 3 (by cw) (by cw; exact ⟨0, ⟨3, 2, by simp⟩, by simp⟩) rfl (by cw)) (by nw))
theorem r13 : ReachR C D s13 :=
  .step r12 (.base (Step.tr s12 2 (by cw) (by cw; exact Or.inr ⟨0, 2, 0, by simp⟩) rfl (by cw)) (by nw))
theorem r14 : ReachR C D s14 := .step r13 (.base (Step.rS s13 (by cw) (by cw)) (by nw))
theorem r15 : ReachR C D s15 :=
  .step r14 (.base (Step.rB5 s14 0 (by cw) (by cw) (by cw) (by cw)) (by nw))
theorem q15 : ∀ x, ¬ s15.q x := by
  intro x; cw
  intro h2
  refine ⟨fun h3 h1 => ⟨fun h => h1 h.symm, ?_⟩, ?_⟩
  · intro a b c _ _ h
    rcases h with ⟨_, h, _⟩ | ⟨_, ⟨_, h, _⟩ | ⟨_, _, h, _⟩⟩ <;> omega
  · intro a b c _ _ h; omega
theorem r16 : ReachR C D s16 :=
  .step r15 (.base (Step.rQ5 s15 (by cw) (by cw) (lt1 (by cw)) q15 (lt1 (by cw))) (by nw))
theorem r17 : ReachR C D s17 :=
  .step r16 (.base (Step.rA5 s16 0 (by cw) (by cw) (by cw) (by cw)) (by nw))
theorem r18 : ReachR C D s18 :=
  .step r17 (.base (Step.rE5 s17 (by cw) (by cw) (lt1 (by cw)) (lt1 (by cw)) (by cw) (by cw))
    (by nw))

theorem hr18 {a : Nat} (h : HRch C s18 a) : a = 1 := by
  induction h with
  | cl c k a e o hc h =>
    have hc0 : c = 0 := by simp [C] at hc; omega
    subst hc0
    cwa
    omega
  | fld x f a e o _ h ih => subst ih; cwa
  | _ => simp_all

theorem r19 : ReachR C D s19 :=
  .step r18 (StepR.ch s18 E (by cw) (by intro r _; cw)
    (by intro r hr u; simp [C, E] at hr ⊢; omega)
    (by intro r hr a ha h; have := hr18 h; subst this; simp [C, E] at ha hr; omega))
theorem r20 : ReachR C D s20 :=
  .step r19 (.base (Step.h3 s19 (by cw) ⟨lt1 (by cw), lt1 (by cw)⟩) (by nw))
theorem r21 : ReachR C D s21 :=
  .step r20 (.base (Step.ck s20 0 (fun _ => False) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)
    (by cw) (lt1 (by cw))) (by nw))
theorem r22 : ReachR C D s22 :=
  .step r21 (.base (Step.st s21 0 false 0 0 2 1 2 1 (by cw) (by cw) (by cw) (by cw) (by cw)) (by nw))
theorem r23 : ReachR C D s23 := .step r22 (.base (Step.rc s22 0 0 5 (by cw) (by cw)) (by nw))
theorem r24 : ReachR C D s24 :=
  .step r23 (.base (Step.ld s23 0 true 5 0 6 1 2 1 (by cw) (by cw) (by cw) (by cw)) (by nw))
theorem r25 : ReachR C D s25 :=
  .step r24 (.base (Step.ld s24 0 true 6 0 7 3 2 3 (by cw) (by cw) (by cw) (by cw)) (by nw))

theorem rs25 : s25.rs 2 = .untouched := by
  cw; intros; omega

/-- **Handler pin after every thread has flipped.** At the store, H3 has flipped the only
thread; the stored reference (to B) is good and not in the evacuation set. -/
theorem handler_pins_late :
    ReachR C D s25 ∧ s21.cp = .h3wait ∧ s21.seen 0 = s21.ep ∧
      s25.pc 0 true = .slow 3 0 7 (.ptr 3 2 3) (.ptr 2 1 2) ∧
      ¬ isMark s25.ep ∧ s25.ev (C.reg 2) ∧ s25.rs 2 = .untouched :=
  ⟨r25, by cw, by cw, by cw, by cw, by cw, rs25⟩

end

end W

end CexR1
end Binman
