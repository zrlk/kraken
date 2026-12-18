import Binman.Model

/-!
# Counterexample 1: black allocation in a ragged H1 loses an object (fix F4 needed)

Design: F4 off (allocations are black from the start of the cycle, as written), F5 on (the
corrected end-of-mark round; the loss does not depend on it). Two threads, two CPUs, each
address its own region. T = thread 0, U = thread 1; O = address 1, p = 2, N = 3.

Trace: U builds O with O.f0 = p and publishes O in a closure of CPU 1; T picks it up (as a
handler on CPU 1). Cycle 1 starts (H1). U, not yet flipped, loads p from O.f0 by its fast
path (`R` is still good for U). T flips, allocates N (black, colour `M0`) and stores it into
O.f1. U loads O.f1 (bad for U's mask: the slow path pushes N, which is already black), stores
p into N.f0 and clears O.f0, then flips. H1 completes; tracing finds O.f1 good and N black;
nothing ever scans N.f0. The round ends marking with p reachable (T → O → N → p) but unmarked
and not in a young region; choose then frees it.
-/

namespace Binman
namespace CexF4

open Classical

noncomputable section

def C : Cfg := { nt := 2, nc := 2, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := false, f5 := true }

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
def s11 : St := ldSt s10 1 false 1 0 3 (s10.slot 1 0)
def s12 : St := ckSt C s11 0 (fun _ => False)
def s13 : St := alSt C D s12 0 1 3
def s14 : St := { s13 with fld := upd s13.fld 1 (upd (s13.fld 1) 1 (s13.slot 0 1)) }
def s15 : St := ldSt s14 1 false 1 1 4 (s14.slot 1 0)
def s16 : St := slSt C s15 1 false 1 1 4 (.ptr 1 0 1) 3 1 3
def s17 : St := hlSt s16 1 false 1 1 4 (.ptr 3 1 3) (.ptr 3 1 3)
def s18 : St := { s17 with fld := upd s17.fld 3 (upd (s17.fld 3) 0 (s17.slot 1 3)) }
def s19 : St := { s18 with fld := upd s18.fld 1 (upd (s18.fld 1) 0 (s18.slot 1 5)) }
def s20 : St := { s19 with slot := upd s19.slot 1 (upd (s19.slot 1) 3 .null) }
def s21 : St := { s20 with slot := upd s20.slot 1 (upd (s20.slot 1) 4 .null) }
def s22 : St := ckSt C s21 1 (fun _ => False)
def s23 : St := { s22 with cp := .trace }
def s24 : St := { s23 with q := fun x => s23.q x ∨ s23.buf 0 x,
                           buf := upd s23.buf 0 (fun _ => False) }
def s25 : St := { s24 with q := fun x => s24.q x ∨ s24.buf 1 x,
                           buf := upd s24.buf 1 (fun _ => False) }
def s26 : St := trSt s25 1
def s27 : St := trSt s26 3
def s28 : St := { s27 with rstage := 1, r0 := s27.cnt, rc0 := s27.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def s29 : St := { s28 with rbuf := upd s28.rbuf 0 True }
def s30 : St := { s29 with rbuf := upd s29.rbuf 1 True }
def s31 : St := { s30 with rstage := 2 }
def s32 : St := { s31 with rack := upd s31.rack 0 True }
def s33 : St := { s32 with rack := upd s32.rack 1 True }
def s34 : St := { s33 with cp := .ended, rstage := 0 }
def s35 : St := chSt C s34 (fun _ => False)

theorem lt2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ u, u < 2 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0
  | 1, _ => exact h1

macro "cx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  St.healR, upd, init, C, D, alSt, ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, trSt,
  chSt, pinSet, pushSet, isMark, colOf, Ref.good, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
  s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28,
  s29, s30, s31, s32, s33, s34, s35])

theorem r1 : Reach C D s1 :=
  .step .init (Step.mg init 1 1 (by cx) (by cx) (by cx) (lt2 (by cx) (by cx)))
theorem r2 : Reach C D s2 := .step r1 (Step.al s1 1 0 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
theorem r3 : Reach C D s3 := .step r2 (Step.al s2 1 1 2 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
theorem r4 : Reach C D s4 :=
  .step r3 (Step.st s3 1 false 0 0 1 1 0 1 (by cx) (by cx) (by cx) (by cx) (by cx))
theorem r5 : Reach C D s5 := .step r4 (Step.nul s4 1 false 1 (by cx) (by cx))
theorem r6 : Reach C D s6 := .step r5 (Step.rb s5 1 0 0 2 (by cx) (by cx) (by cx))
theorem r7 : Reach C D s7 :=
  .step r6 (Step.mg s6 0 1 (by cx) (by cx) (by cx) (lt2 (by cx) (by cx)))
theorem r8 : Reach C D s8 := .step r7 (Step.rc s7 0 0 0 (by cx) (by cx))
theorem r9 : Reach C D s9 :=
  .step r8 (Step.mg s8 0 0 (by cx) (by cx) (by cx) (lt2 (by cx) (by cx)))
theorem r10 : Reach C D s10 :=
  .step r9 (Step.h1 s9 (by cx) ⟨lt2 (by cx) (by cx), lt2 (by cx) (by cx)⟩ (by cx))
theorem r11 : Reach C D s11 :=
  .step r10 (Step.ld s10 1 false 0 0 3 1 0 1 (by cx) (by cx) (by cx) (by cx))
theorem r12 : Reach C D s12 :=
  .step r11 (Step.ck s11 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt2 (by cx) (by cx)))
theorem r13 : Reach C D s13 := .step r12 (Step.al s12 0 1 3 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
theorem r14 : Reach C D s14 :=
  .step r13 (Step.st s13 0 false 0 1 1 1 1 1 (by cx) (by cx) (by cx) (by cx) (by cx))
theorem r15 : Reach C D s15 :=
  .step r14 (Step.ld s14 1 false 0 1 4 1 0 1 (by cx) (by cx) (by cx) (by cx))
theorem r16 : Reach C D s16 := .step r15 (Step.sl s15 1 false 1 1 4 (.ptr 1 0 1) 3 1 3 (by cx))
theorem r17 : Reach C D s17 :=
  .step r16 (Step.hl s16 1 false 1 1 4 (.ptr 1 0 1) (.ptr 3 1 3) (.ptr 3 1 3) (by cx))
theorem r18 : Reach C D s18 :=
  .step r17 (Step.st s17 1 false 4 0 3 3 1 3 (by cx) (by cx) (by cx) (by cx) (by cx))
theorem r19 : Reach C D s19 :=
  .step r18 (Step.st s18 1 false 0 0 5 1 0 1 (by cx) (by cx) (by cx) (by cx) (by cx))
theorem r20 : Reach C D s20 := .step r19 (Step.nul s19 1 false 3 (by cx) (by cx))
theorem r21 : Reach C D s21 := .step r20 (Step.nul s20 1 false 4 (by cx) (by cx))
theorem r22 : Reach C D s22 :=
  .step r21 (Step.ck s21 1 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt2 (by cx) (by cx)))
theorem r23 : Reach C D s23 :=
  .step r22 (Step.h1c s22 (by cx) ⟨lt2 (by cx) (by cx), lt2 (by cx) (by cx)⟩)
theorem r24 : Reach C D s24 := .step r23 (Step.fl s23 0 (by cx))
theorem r25 : Reach C D s25 := .step r24 (Step.fl s24 1 (by cx))
theorem r26 : Reach C D s26 :=
  .step r25 (Step.tr s25 1 (by cx) (by cx; exact Or.inl ⟨0, ⟨1, 0, by simp⟩, by decide⟩) rfl (by cx))
theorem r27 : Reach C D s27 := .step r26 (Step.tr s26 3 (by cx) (by cx) rfl (by cx))
theorem r28 : Reach C D s28 := .step r27 (Step.rS s27 (by cx) (by cx))
theorem r29 : Reach C D s29 := .step r28 (Step.rB5 s28 0 (by cx) (by cx) (by cx) (by cx))
theorem r30 : Reach C D s30 := .step r29 (Step.rB5 s29 1 (by cx) (by cx) (by cx) (by cx))
theorem q30 : ∀ x, ¬ s30.q x := by
  intro x
  cx
  intro h3
  refine ⟨fun h1 => ⟨?_, ⟨h3, ?_⟩, ?_⟩, ?_⟩ <;> intro a b c <;> (repeat' split) <;> simp_all <;> intros <;> omega
theorem r31 : Reach C D s31 :=
  .step r30 (Step.rQ5 s30 (by cx) (by cx) (lt2 (by cx) (by cx)) q30
    (lt2 (by cx) (by cx)))
theorem r32 : Reach C D s32 := .step r31 (Step.rA5 s31 0 (by cx) (by cx) (by cx) (by cx))
theorem r33 : Reach C D s33 := .step r32 (Step.rA5 s32 1 (by cx) (by cx) (by cx) (by cx))
theorem r34 : Reach C D s34 :=
  .step r33 (Step.rE5 s33 (by cx) (by cx) (lt2 (by cx) (by cx)) (lt2 (by cx) (by cx)) (by cx) (by cx))
theorem r35 : Reach C D s35 := .step r34 (Step.ch s34 (fun _ => False) (by cx) (by cx) (by simp))

theorem rch34 : Rch C s34 2 := by
  have h1 : Rch C s34 (s34.fwdA 1) := RchG.slot 0 0 1 1 1 (by cx) (by cx)
  have e1 : s34.fwdA 1 = 1 := by cx
  rw [e1] at h1
  have h3 : Rch C s34 (s34.fwdA 3) := RchG.fld 1 1 3 1 3 h1 (by cx)
  have e3 : s34.fwdA 3 = 3 := by cx
  rw [e3] at h3
  have h2 : Rch C s34 (s34.fwdA 2) := RchG.fld 3 0 2 0 2 h3 (by cx)
  have e2 : s34.fwdA 2 = 2 := by cx
  rwa [e2] at h2

/-- **Counterexample 1.** With black allocation from the start of the cycle (F4 off), and even
with the corrected round (F5 on), a reachable state declares marking ended while object 2 is
reachable, unmarked, and not in a young region: T2 and T4 are false. -/
theorem lost_object :
    Reach C D s34 ∧ s34.cp = .ended ∧ Rch C s34 2 ∧ ¬ s34.mark 2 ∧ ¬ s34.young (C.reg 2) :=
  ⟨r34, by cx, rch34, by cx, by cx⟩

theorem rch35 : Rch C s35 2 := by
  have h1 : Rch C s35 (s35.fwdA 1) := RchG.slot 0 0 1 1 1 (by cx) (by cx)
  have e1 : s35.fwdA 1 = 1 := by cx
  rw [e1] at h1
  have h3 : Rch C s35 (s35.fwdA 3) := RchG.fld 1 1 3 1 3 h1 (by cx)
  have e3 : s35.fwdA 3 = 3 := by cx
  rw [e3] at h3
  have h2 : Rch C s35 (s35.fwdA 2) := RchG.fld 3 0 2 0 2 h3 (by cx)
  have e2 : s35.fwdA 2 = 2 := by cx
  rwa [e2] at h2

/-- **Counterexample 1, continued.** After choose, the reachable object 2 has been freed. -/
theorem freed_reachable : Reach C D s35 ∧ Rch C s35 2 ∧ ¬ s35.live 2 :=
  ⟨r35, rch35, by cx⟩

end

end CexF4
end Binman
