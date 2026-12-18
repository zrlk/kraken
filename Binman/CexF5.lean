import Binman.CexF4

/-!
# Counterexample 2: the end-of-mark round as written loses an object (fix F5 needed)

Design: F4 on (window allocations grey), F5 off: the final round reads the counters, then
runs the wave (every thread at a safe point, every CPU acknowledges and flushes its buffer),
then observes the queue empty, then reads the counters again.

Trace: O = address 1 is shared by T and U, O.f0 = x (address 2), nothing else names x.
Marking starts; both threads flip; tracing starts. The round starts and T passes its safe
point. T then loads O.f0: the colour is bad for T's mask, T enters the slow path and has not
yet pushed. U clears O.f0. The collector traces O: nothing to push, no counter moves. The
rest of the wave, the observation and the counter check succeed: marking has ended while x is
held only inside T's load, unmarked. Choose frees x. T's slow path completes (its push goes
to a buffer nobody drains, its heal fails) and delivers x; T's next load reads freed memory.
-/

namespace Binman
namespace CexF5

open Classical
open CexF4 (C lt2)

noncomputable section

def D : Design := { f4 := true, f5 := false }

def s1 : St := { init with cpu := upd init.cpu 1 1 }
def s2 : St := alSt C D s1 1 0 1
def s3 : St := alSt C D s2 1 1 2
def s4 : St := { s3 with fld := upd s3.fld 1 (upd (s3.fld 1) 0 (s3.slot 1 1)) }
def s5 : St := { s4 with slot := upd s4.slot 1 (upd (s4.slot 1) 1 .null) }
def s6 : St :=
  let c := s5.cpu 1
  let s1 := healToBuf C s5 (fun r => r = s5.slot 1 0 ∨ r = s5.cl c 0) c
  { s1 with
    cl := upd s5.cl c (upd (s5.cl c) 0 (s5.healR (s5.slot 1 0)))
    slot := upd s5.slot 1 (upd (s5.slot 1) 2 (s5.healR (s5.cl c 0))) }
def s7 : St := { s6 with cpu := upd s6.cpu 0 1 }
def s8 : St := { s7 with slot := upd s7.slot 0 (upd (s7.slot 0) 0 (s7.cl (s7.cpu 0) 0)) }
def s9 : St := { s8 with cpu := upd s8.cpu 0 0 }
def s10 : St := { s9 with ep := s9.ep + 1, cp := .h1wait, mark := fun _ => False,
                          young := fun _ => False, rstage := 0 }
def s11 : St := ckSt C s10 0 (fun _ => False)
def s12 : St := ckSt C s11 1 (fun _ => False)
def s13 : St := { s12 with cp := .trace }
def s14 : St := { s13 with q := fun x => s13.q x ∨ s13.buf 0 x,
                           buf := upd s13.buf 0 (fun _ => False) }
def s15 : St := { s14 with q := fun x => s14.q x ∨ s14.buf 1 x,
                           buf := upd s14.buf 1 (fun _ => False) }
def s16 : St := { s15 with rstage := 1, r0 := s15.cnt, rc0 := s15.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def s17 : St := { s16 with rack := upd s16.rack 0 True }
def s18 : St := ldSt s17 0 false 1 0 1 (s17.slot 0 0)
def s19 : St := { s18 with fld := upd s18.fld 1 (upd (s18.fld 1) 0 (s18.slot 1 1)) }
def s20 : St := trSt s19 1
def s21 : St := { s20 with rack := upd s20.rack 1 True }
def s22 : St := { s21 with q := fun x => s21.q x ∨ s21.buf 0 x,
                           buf := upd s21.buf 0 (fun _ => False), rbuf := upd s21.rbuf 0 True }
def s23 : St := { s22 with q := fun x => s22.q x ∨ s22.buf 1 x,
                           buf := upd s22.buf 1 (fun _ => False), rbuf := upd s22.rbuf 1 True }
def s24 : St := { s23 with rstage := 2 }
def s25 : St := { s24 with cp := .ended, rstage := 0 }
def s26 : St := chSt C s25 (fun _ => False)
def s27 : St := slSt C s26 0 false 1 0 1 (.ptr 1 1 1) 2 0 2
def s28 : St := hlSt s27 0 false 1 0 1 (.ptr 2 0 2) (.ptr 2 1 2)
def s29 : St := ldSt s28 0 false 2 0 2 (s28.slot 0 1)

macro "cy" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  St.healR, upd, init, C, D, alSt, ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, trSt,
  chSt, pinSet, pushSet, isMark, colOf, Ref.good, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
  s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28,
  s29])

theorem r1 : Reach C D s1 :=
  .step .init (Step.mg init 1 1 (by cy) (by cy) (by cy) (lt2 (by cy) (by cy)))
theorem r2 : Reach C D s2 := .step r1 (Step.al s1 1 0 1 (by cy) (by cy) (by cy) (by intro u; simp [C]; omega))
theorem r3 : Reach C D s3 := .step r2 (Step.al s2 1 1 2 (by cy) (by cy) (by cy) (by intro u; simp [C]; omega))
theorem r4 : Reach C D s4 :=
  .step r3 (Step.st s3 1 false 0 0 1 1 0 1 (by cy) (by cy) (by cy) (by cy) (by cy))
theorem r5 : Reach C D s5 := .step r4 (Step.nul s4 1 false 1 (by cy) (by cy))
theorem r6 : Reach C D s6 := .step r5 (Step.rb s5 1 0 0 2 (by cy) (by cy) (by cy))
theorem r7 : Reach C D s7 :=
  .step r6 (Step.mg s6 0 1 (by cy) (by cy) (by cy) (lt2 (by cy) (by cy)))
theorem r8 : Reach C D s8 := .step r7 (Step.rc s7 0 0 0 (by cy) (by cy))
theorem r9 : Reach C D s9 :=
  .step r8 (Step.mg s8 0 0 (by cy) (by cy) (by cy) (lt2 (by cy) (by cy)))
theorem r10 : Reach C D s10 :=
  .step r9 (Step.h1 s9 (by cy) ⟨lt2 (by cy) (by cy), lt2 (by cy) (by cy)⟩ (by cy))
theorem r11 : Reach C D s11 :=
  .step r10 (Step.ck s10 0 (fun _ => False) (by cy) (by cy) (by cy) (by cy) (by cy) (by cy)
    (by cy) (lt2 (by cy) (by cy)))
theorem r12 : Reach C D s12 :=
  .step r11 (Step.ck s11 1 (fun _ => False) (by cy) (by cy) (by cy) (by cy) (by cy) (by cy)
    (by cy) (lt2 (by cy) (by cy)))
theorem r13 : Reach C D s13 :=
  .step r12 (Step.h1c s12 (by cy) ⟨lt2 (by cy) (by cy), lt2 (by cy) (by cy)⟩)
theorem r14 : Reach C D s14 := .step r13 (Step.fl s13 0 (by cy))
theorem r15 : Reach C D s15 := .step r14 (Step.fl s14 1 (by cy))
theorem r16 : Reach C D s16 := .step r15 (Step.rS s15 (by cy) (by cy))
theorem r17 : Reach C D s17 := .step r16 (Step.rA0 s16 0 (by cy) (by cy) (by cy) (by cy))
theorem r18 : Reach C D s18 :=
  .step r17 (Step.ld s17 0 false 0 0 1 1 1 1 (by cy) (by cy) (by cy) (by cy))
theorem r19 : Reach C D s19 :=
  .step r18 (Step.st s18 1 false 0 0 1 1 1 1 (by cy) (by cy) (by cy) (by cy) (by cy))
theorem r20 : Reach C D s20 :=
  .step r19 (Step.tr s19 1 (by cy) (by cy; exact Or.inl ⟨0, ⟨1, 0, by simp⟩, by decide⟩) rfl (by cy))
theorem r21 : Reach C D s21 := .step r20 (Step.rA0 s20 1 (by cy) (by cy) (by cy) (by cy))
theorem r22 : Reach C D s22 := .step r21 (Step.rB0 s21 0 (by cy) (by cy) (by cy))
theorem r23 : Reach C D s23 := .step r22 (Step.rB0 s22 1 (by cy) (by cy) (by cy))
theorem q23 : ∀ x, ¬ s23.q x := by
  intro x
  cy
  refine ⟨fun h1 => ⟨?_, ?_⟩, ?_⟩ <;> intro a b c <;> (repeat' split) <;> simp_all <;> intros <;> omega
theorem r24 : Reach C D s24 :=
  .step r23 (Step.rQ0 s23 (by cy) (by cy) (lt2 (by cy) (by cy)) (lt2 (by cy) (by cy)) q23
    (lt2 (by cy) (by cy)))
theorem r25 : Reach C D s25 :=
  .step r24 (Step.rE0 s24 (by cy) (by cy) (lt2 (by cy) (by cy))
    (by cy; intro x; (repeat' split) <;> simp_all) (by cy))
theorem r26 : Reach C D s26 := .step r25 (Step.ch s25 (fun _ => False) (by cy) (by cy) (by simp))
theorem r27 : Reach C D s27 := .step r26 (Step.sl s26 0 false 1 0 1 (.ptr 1 1 1) 2 0 2 (by cy))
theorem r28 : Reach C D s28 :=
  .step r27 (Step.hl s27 0 false 1 0 1 (.ptr 1 1 1) (.ptr 2 0 2) (.ptr 2 1 2) (by cy))

theorem rch25 : Rch C s25 2 := by
  have h : Rch C s25 (s25.fwdA 2) := RchG.pslow 0 false 1 0 1 (.ptr 1 1 1) 2 0 2 (by cy) (by cy)
  have e : s25.fwdA 2 = 2 := by cy
  rwa [e] at h

/-- **Counterexample 2.** With the end-of-mark round as written (wave, then observation;
F5 off), even with F4 on, a reachable state declares marking ended while object 2 is
reachable (held inside thread 0's load) and unmarked, not in a young region. -/
theorem lost_object :
    Reach C D s25 ∧ s25.cp = .ended ∧ Rch C s25 2 ∧ ¬ s25.mark 2 ∧ ¬ s25.young (C.reg 2) :=
  ⟨r25, by cy, rch25, by cy, by cy⟩

/-- **Counterexample 2, continued.** After choose has freed object 2, thread 0 completes its
load and then reads a field of object 2: a mutator access to freed memory (T1/T5 false). -/
theorem use_after_free :
    Reach C D s28 ∧ Step C D s28 { mu := fun y => y = 2 } s29 ∧ ¬ s28.live 2 :=
  ⟨r28, Step.ld s28 0 false 1 0 2 2 1 2 (by cy) (by cy) (by cy) (by cy), by cy⟩

end

end CexF5
end Binman
