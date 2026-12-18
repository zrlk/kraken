import Binman.CexSp

/-!
# Non-vacuity of spawn: the interleaving of `CexSp` under the model's spawn rule

The same interleaving as `CexSp`, with the model's spawn step `sp`: the child's argument
word, copied from the unflipped parent, starts beyond the frontier; the child's entry heals it
(`frT`, a reload through the barrier), which pushes O; marking ends with O marked.
-/

namespace Binman
namespace WitnessSp

open Classical
open CexSp (C lt2)

noncomputable section

def D : Design := { f4 := true, f5 := true }

def s1 : St := alSt C D init 0 0 1
def s2 : St := exSt s1 1
def s3 : St := { s2 with ep := s2.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def s4 : St := ackSt C s3 1
def s5 : St := spSt (alSt C D s4 0 1 101) 0 1 1 (fun i => i = 0) id
def s6 : St := { s5 with slot := upd s5.slot 0 (upd (s5.slot 0) 0 .null) }
def s7 : St := ckSt C s6 0 (fun _ => False)
def s8 : St := { s7 with cp := .trace }
-- the child's entry reloads its argument through the barrier
def s9 : St :=
  let s1 := healToBuf C s8 (fun r => r = s8.slot 1 0) (s8.cpu 1)
  { s1 with
    slot := upd s8.slot 1 (upd (s8.slot 1) 0 (s8.healR (s8.slot 1 0)))
    deep := upd s8.deep 1 (upd (s8.deep 1) 0 False) }
def s10 : St := alSt C D s9 1 1 2
def s11 : St := { s10 with fld := upd s10.fld 2 (upd (s10.fld 2) 0 (s10.slot 1 0)) }
def s12 : St := { s11 with slot := upd s11.slot 1 (upd (s11.slot 1) 0 .null) }
def s13 : St := { s12 with q := fun x => s12.q x ∨ s12.buf 1 x, buf := upd s12.buf 1 (fun _ => False) }
def s13a : St := { s13 with q := fun x => s13.q x ∨ s13.buf 0 x,
                            buf := upd s13.buf 0 (fun _ => False) }
def s13b : St := trSt s13a 101
def s14 : St := trSt s13b 1
def s15 : St := { s14 with rstage := 1, r0 := s14.cnt, rc0 := s14.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def s16 : St := { s15 with rbuf := upd s15.rbuf 0 True }
def s17 : St := { s16 with rbuf := upd s16.rbuf 1 True }
def s18 : St := { s17 with rstage := 2 }
def s19 : St := { s18 with rack := upd s18.rack 0 True }
def s20 : St := { s19 with rack := upd s19.rack 1 True }
def s21 : St := { s20 with cp := .ended, rstage := 0 }

macro "cx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  St.healR, upd, init, C, D, alSt, ldSt, ckSt, ackSt, healToBuf, trSt, pinSet, pushSet,
  isMark, colOf, Ref.good, spSt, exSt, s13a, s13b, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
  s14, s15, s16, s17, s18, s19, s20, s21])

macro "cy" : tactic => `(tactic| (cx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : Reach C D s1 := .step .init (Step.al init 0 0 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
theorem r2 : Reach C D s2 := .step r1 (Step.ex s1 1 (by cx) (by cx))
theorem r3 : Reach C D s3 :=
  .step r2 (Step.h1 s2 (by cx) ⟨lt2 (by cx) (by cx), lt2 (by cx) (by cx)⟩ (by cx))
theorem r4 : Reach C D s4 := .step r3 (Step.cAck s3 1 (by cx) (lt2 (by cx) (by cx)))
theorem r5 : Reach C D s5 :=
  .step r4 (Step.sp s4 0 1 1 1 (fun i => i = 0) id (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (by cx))
theorem r6 : Reach C D s6 := .step r5 (Step.nul s5 0 false 0 (by cx) (by cx))
theorem r7 : Reach C D s7 :=
  .step r6 (Step.ck s6 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt2 (by cx) (by cx)))
theorem r8 : Reach C D s8 :=
  .step r7 (Step.h1c s7 (by cx) ⟨lt2 (by cx) (by cx), lt2 (by cx) (by cx)⟩)
theorem r9 : Reach C D s9 := .step r8 (Step.frT s8 1 0 (by cx) (by cx))
theorem r10 : Reach C D s10 := .step r9 (Step.al s9 1 1 2 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
theorem r11 : Reach C D s11 :=
  .step r10 (Step.st s10 1 false 1 0 0 2 1 3 (by cx) (by cx) (by cx) (by cx) (by cx))
theorem r12 : Reach C D s12 := .step r11 (Step.nul s11 1 false 0 (by cx) (by cx))
theorem r13 : Reach C D s13 := .step r12 (Step.fl s12 1 (by cx))
theorem r13a : Reach C D s13a := .step r13 (Step.fl s13 0 (by cx))
theorem r13b : Reach C D s13b := .step r13a (Step.tr s13a 101 (by cx) (by cy) rfl (by cx))
theorem r14 : Reach C D s14 := .step r13b (Step.tr s13b 1 (by cx) (by cy) rfl (by cx))
theorem r15 : Reach C D s15 := .step r14 (Step.rS s14 (by cx) (by cx))
theorem r16 : Reach C D s16 := .step r15 (Step.rB5 s15 0 (by cx) (by cx) (by cx) (by cy))
theorem r17 : Reach C D s17 := .step r16 (Step.rB5 s16 1 (by cx) (by cx) (by cx) (by cy))
theorem q17 : ∀ x, ¬ s17.q x := by
  intro x
  cy <;> (repeat' split at *) <;> simp_all
theorem r18 : Reach C D s18 :=
  .step r17 (Step.rQ5 s17 (by cx) (by cx) (lt2 (by cx) (by cx)) q17 (lt2 (by cy) (by cy)))
theorem r19 : Reach C D s19 := .step r18 (Step.rA5 s18 0 (by cx) (by cx) (by cx) (by cx))
theorem r20 : Reach C D s20 := .step r19 (Step.rA5 s19 1 (by cx) (by cx) (by cx) (by cx))
theorem r21 : Reach C D s21 :=
  .step r20 (Step.rE5 s20 (by cx) (by cx) (lt2 (by cx) (by cx)) (lt2 (by cy) (by cy))
    (by cy) (by cx))

/-- **Witness (spawn)** (F4 and F5 on). An unflipped parent spawns a child with a stale
argument; the argument starts deep; the child's entry heals it, pushing O; marking ends with
O reachable and marked (contrast `CexSp.lost_object`). -/
theorem witnessSp :
    Reach C D s5 ∧ s5.slot 1 0 = .ptr 1 0 1 ∧ s5.deep 1 0 ∧
    Reach C D s9 ∧ s9.slot 1 0 = .ptr 1 1 1 ∧ s9.buf 1 1 ∧
    Reach C D s21 ∧ s21.cp = .ended ∧ s21.fld 2 0 = .ptr 1 1 1 ∧ s21.mark 1 :=
  ⟨r5, by cx, by cx, r9, by cx, by cx, r21, by cx, by cx, by cx⟩

end

end WitnessSp
end Binman
