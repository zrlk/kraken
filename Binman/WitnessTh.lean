import Binman.CexSp

/-!
# Non-vacuity of threads as collected objects

Design: F4 and F5 on. Two threads on one CPU, each address its own region, two fields per
object, thread `u`'s object at address `100 + u`. T = thread 0; U = thread 1; O = address 1.

Descriptor 1 starts exited. T allocates O and spawns U into descriptor 1; the spawn
allocates U's thread object (address 101, a fresh identity) and passes both as arguments; T drops O and keeps only U's `ThreadId`. U parks in `park`: its stack (its own
reference and O) moves into the fields of its object, and its slots are emptied. O is then
reachable only through T's `ThreadId` → U's object → its saved stack. A full mark reaches O
through that path (tracing U's object heals the saved stack); choose keeps both. T wakes U:
the stack is restored and healed, U is resumed and loads through O.
-/

namespace Binman
namespace WitnessTh

open Classical
open CexSp (lt2)

noncomputable section

def C : Cfg := { nt := 2, nc := 1, reg := id, nf := 2, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

theorem lt1 {P : Nat → Prop} (h0 : P 0) : ∀ u, u < 1 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0

def s1 : St := exSt init 1
def s3 : St := alSt C D s1 0 1 1
def s4 : St := spSt (alSt C D s3 0 0 101) 0 1 0 (fun i => i < 2) id
def s5 : St := { s4 with slot := upd s4.slot 0 (upd (s4.slot 0) 1 .null) }
def s6 : St := pkPSt C s5 1
-- the cycle
def s7 : St := { s6 with ep := s6.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def s8 : St := ckSt C s7 0 (fun _ => False)
def s9 : St :=
  let s1 := healToQ C s8 (fun r => ∃ i, s8.slot 1 i = r)
  { s1 with
    slot := upd s8.slot 1 (fun i => s8.healR (s8.slot 1 i))
    seen := upd s8.seen 1 s8.ep }
def s10 : St := { s9 with cp := .trace }
def s11 : St := { s10 with q := fun x => s10.q x ∨ s10.buf 0 x,
                           buf := upd s10.buf 0 (fun _ => False) }
def s12 : St := trSt s11 101
def s13 : St := trSt s12 1
def s14 : St := trSt s13 101
def s15 : St := { s14 with rstage := 1, r0 := s14.cnt, rc0 := s14.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def s16 : St := { s15 with rbuf := upd s15.rbuf 0 True }
def s17 : St := { s16 with rstage := 2 }
def s18 : St := { s17 with rack := upd s17.rack 0 True }
def s19 : St := { s18 with rack := upd s18.rack 1 True }
def s20 : St := { s19 with cp := .ended, rstage := 0 }
def s21 : St := chSt C s20 (fun _ => False)
-- the wake-up
def s22 : St := wkSt C s21 1
def s23 : St :=
  let s1 := { s22 with parked := upd s22.parked 1 False, cpu := upd s22.cpu 1 0 }
  if s22.seen 1 < s22.ep then ckSt C s1 1 (fun _ => False) else ackSt C s1 0
def s24 : St := ldSt s23 1 false 1 0 0 (s23.slot 1 1)

macro "cx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  St.healR, upd, init, C, D, alSt, ldSt, ckSt, ackSt, healToBuf, healToQ, trSt, chSt, pinSet,
  pushSet, isMark, colOf, Ref.good, spSt, exSt, pkPSt, wkSt, s1, s3, s4, s5, s6, s7, s8, s9, s10,
  s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24])

macro "cw" : tactic => `(tactic| (cx <;> first
  | exact ⟨0, 2, 0, by simp, by simp⟩
  | exact ⟨0, 2, 0, by simp⟩
  | exact .inr ⟨0, 1, 1, by simp, by simp⟩
  | exact ⟨0, 1, 1, by simp, by simp⟩
  | exact ⟨0, ⟨2, 0, by simp⟩, by decide⟩
  | exact .inr ⟨0, ⟨1, 1, by simp⟩, by decide⟩
  | exact ⟨0, ⟨1, 1, by simp⟩, by decide⟩))

macro "cy" : tactic => `(tactic| (cx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : Reach C D s1 := .step .init (Step.ex init 1 (by cx) (by cx))
theorem r3 : Reach C D s3 :=
  .step r1 (Step.al s1 0 1 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
theorem r4 : Reach C D s4 :=
  .step r3 (Step.sp s3 0 1 0 0 (fun i => i < 2) id (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (by cx))
theorem r5 : Reach C D s5 := .step r4 (Step.nul s4 0 false 1 (by cx) (by cx))
theorem r6 : Reach C D s6 :=
  .step r5 (Step.pkP s5 1 0 0 2 (by cy) (by cx) (by cy) (by cx))
theorem r7 : Reach C D s7 :=
  .step r6 (Step.h1 s6 (by cx) ⟨lt2 (by cx) (by cx), lt1 (by cx)⟩ (by cx))
theorem r8 : Reach C D s8 :=
  .step r7 (Step.ck s7 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt2 (by cx) (by cx)))
theorem r9 : Reach C D s9 := .step r8 (Step.scP s8 1 (by cx) (by cx) (by cx) (by cx))
theorem r10 : Reach C D s10 := .step r9 (Step.h1c s9 (by cx) ⟨lt2 (by cx) (by cx), lt1 (by cx)⟩)
theorem r11 : Reach C D s11 := .step r10 (Step.fl s10 0 (by cx))
theorem r12 : Reach C D s12 := .step r11 (Step.tr s11 101 (by cx) (by cw) rfl (by cx))
theorem r13 : Reach C D s13 := .step r12 (Step.tr s12 1 (by cx) (by cw) rfl (by cx))
theorem r14 : Reach C D s14 := .step r13 (Step.tr s13 101 (by cx) (by cw) rfl (by cx))
theorem r15 : Reach C D s15 := .step r14 (Step.rS s14 (by cx) (by cx))
theorem r16 : Reach C D s16 := .step r15 (Step.rB5 s15 0 (by cx) (by cx) (by cx) (by cy))
theorem q16 : ∀ x, ¬ s16.q x := by
  intro y h
  simp [upd, init, C, D, alSt, ckSt, ackSt, healToBuf, healToQ, trSt, pushSet, isMark, colOf,
    Ref.good, spSt, exSt, pkPSt, St.fwdA, fwdR, St.healR, s1, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    s12, s13, s14, s15, s16] at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases h3 with ⟨-, a, ⟨x, ⟨x1, i, hi⟩, -⟩, hy⟩ | ⟨a, ⟨x, x1, f, -, hf⟩, hy⟩
  · have ha : a = 1 ∨ a = 101 := by
      by_cases c1 : i = 1 <;> by_cases c0 : i = 0 <;> simp [c1, c0] at hi <;> omega
    rcases ha with rfl | rfl <;> split at hy <;>
      first
      | omega
      | (rename_i heq; revert heq; (repeat' split) <;> simp)
  · have ha : a = 1 ∨ a = 101 := by
      by_cases c2 : f < 2 <;> by_cases c1 : f = 1 <;> by_cases c0 : f = 0 <;>
        simp [c2, c1, c0] at hf <;> omega
    rcases ha with rfl | rfl <;> split at hy <;>
      first
      | omega
      | (rename_i heq; revert heq; (repeat' split) <;> simp)
theorem r17 : Reach C D s17 :=
  .step r16 (Step.rQ5 s16 (by cx) (by cx) (lt1 (by cx)) q16 (lt2 (by cy) (by cy)))
theorem r18 : Reach C D s18 := .step r17 (Step.rA5 s17 0 (by cx) (by cx) (by cx) (by cx))
theorem r19 : Reach C D s19 := .step r18 (Step.rA5 s18 1 (by cx) (by cx) (by cx) (by cx))
theorem r20 : Reach C D s20 :=
  .step r19 (Step.rE5 s19 (by cx) (by cx) (lt2 (by cx) (by cx)) (lt1 (by cy)) (by cy) (by cx))
theorem r21 : Reach C D s21 := .step r20 (Step.ch s20 (fun _ => False) (by cx) (by cx) (by simp))
theorem r22 : Reach C D s22 :=
  .step r21 (Step.wk s21 1 0 0 1 2 (by cx) (by cx) (by cx) (by cx) (by cx) (by cx))
theorem r23 : Reach C D s23 :=
  .step r22 (Step.res s22 1 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx)
    (lt2 (by cx) (by cx)) (by cx))

theorem rchO6 : Rch C s6 1 := by
  have h1 : Rch C s6 (s6.fwdA 101) := RchG.slot 0 0 101 0 2 (by cx) (by cx)
  have e1 : s6.fwdA 101 = 101 := by cx
  rw [e1] at h1
  have h2 : Rch C s6 (s6.fwdA 1) := RchG.fld 101 1 1 0 1 h1 (by cx)
  have e2 : s6.fwdA 1 = 1 := by cx
  rwa [e2] at h2

/-- **Witness (threads as objects)** (F4 and F5 on). After U parks, its slots are empty and
O is reachable only through T's `ThreadId` and U's saved stack; the mark reaches both, choose
keeps both, and after the wake-up U holds O again (healed) and loads through it. -/
theorem witnessTh :
    Reach C D s6 ∧ s6.parked 1 ∧ s6.sv 1 ∧ (∀ i, s6.slot 1 i = .null) ∧
      s6.fld 101 1 = .ptr 1 0 1 ∧ Rch C s6 1 ∧
    Reach C D s21 ∧ s21.cp = .chosen ∧ s21.mark 101 ∧ s21.mark 1 ∧ s21.live 101 ∧ s21.live 1 ∧
    Reach C D s23 ∧ ¬ s23.parked 1 ∧ s23.slot 1 1 = .ptr 1 1 1 ∧
      Step C D s23 { mu := fun y => y = 1 } s24 :=
  ⟨r6, by cx, by cx, by cx, by cx, rchO6, r21, by cx, by cx, by cx, by cx, by cx, r23, by cx,
    by cx, Step.ld s23 1 false 1 0 0 1 1 1 (by cx) (by cx) (by cx) (by cx)⟩

end

end WitnessTh
end Binman
