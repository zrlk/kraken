import Binman.XCap

/-!
# Naive drop on a full buffer loses an object

`StepKC 1 true`: capacity one entry per buffer; a push that reads a full buffer drops its entry
(nothing written, top unchanged) and is still counted. G1 and G2 are kept; F4 and F5 on. One
thread (thread 0) on CPU 0; A = 1, Y = 2.

The thread's checkpoint pushes `A` (its root), filling the thread buffer. Tracing starts. The
thread loads `A.f0 = Y` (bad colour), its slow path pushes `Y` into the full buffer, which drops
it, and its heal makes `A.f0` good, so nothing pushes `Y` again. The drain delivers `A` only,
tracing `A` finds every field good, the round's counters agree, and marking ends with `Y`
reachable from the thread's slot and unmarked: T2 is false (`lost_drop`). Choose frees `Y`
(`lost_drop_freed`). In the design (`StepKC 1 false`) the slow path's push is not enabled on the
full buffer; the thread first drains (`ovf`), and `Y` reaches the queue.
-/

namespace Binman
namespace CexCap

open Classical
open CexX (C D lt1 sl_buf trSt_q trSt_mark trSt_ccnt trSt_fld_ne)

noncomputable section

def PA : PX := ⟨0, 0, 1, fun x => x = 1, false⟩
def PY : PX := ⟨1, 1, 1, fun x => x = 2, false⟩

def Y0 : SX := SX.init
def Y1 : SX := { Y0 with s := alSt C D Y0.s 0 0 1 }
def Y2 : SX := { Y1 with s := alSt C D Y1.s 0 1 2 }
def Y3 : SX := { Y2 with s := { Y2.s with fld := upd Y2.s.fld 1 (upd (Y2.s.fld 1) 0 (Y2.s.slot 0 1)) } }
def Y4 : SX := { Y3 with s := { Y3.s with slot := upd Y3.s.slot 0 (upd (Y3.s.slot 0) 1 .null) } }
def Y5 : SX := { Y4 with s := { Y4.s with ep := Y4.s.ep + 1, cp := .h1wait, mark := fun _ => False,
                                          young := fun _ => False, rstage := 0 } }
def Y6 : SX := pushX true true Y5 (ckSt C Y5.s 0 (fun _ => False)) 0 false (fun x => x = 1) 1
def Y7 : SX := wrK 1 Y6 0 false PA
def Y8 : SX := bumpK 1 Y7 0 false { PA with w := true }
def Y9 : SX := { Y8 with s := { Y8.s with cp := .trace } }
def Y10 : SX := { Y9 with s := ldSt Y9.s 0 false 1 0 1 (Y9.s.slot 0 0) }
def Y11 : SX :=
  pushX true true Y10 (slSt C Y10.s 0 false 1 0 1 (.ptr 1 1 1) 2 0 2) 0 false (fun x => x = 2) 1
def Y12 : SX := wrK 1 Y11 0 false PY
def Y13 : SX := bumpK 1 Y12 0 false { PY with w := true }
def Y14 : SX := { Y13 with s := hlSt Y13.s 0 false 1 0 1 (.ptr 2 0 2) (.ptr 2 1 2) }
def Y15 : SX := flX Y14 0
def Y16 : SX := { Y15 with s := trSt Y15.s 1 }
def Y17 : SX := rSX Y16
def Y18 : SX := rB5X Y17 0
def Y19 : SX := { Y18 with s := { Y18.s with rstage := 2 } }
def Y20 : SX := { Y19 with s := { Y19.s with rack := upd Y19.s.rack 0 True } }
def Y21 : SX := rE5X Y20
def Y22 : SX := { Y21 with s := chSt C Y21.s (fun _ => False) }

syntax "cw" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| cw $[$loc]?) => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, init, SX.init, SX.idle, SX.vis, SX.cnv, C, D, alSt, ldSt, slSt,
    hlSt, ckSt, ackSt, healToBuf, healToQ, chSt, pinSet, pushSet, isMark, colOf, Ref.good,
    obsFree, pushX, wrX, bumpX, wrK, bumpK, flX, rSX, rB5X, rE5X, PA, PY, Y0, Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8, Y9, Y10, Y11, Y12, Y13, Y14, Y15, Y16, Y17, Y18, Y19, Y20, Y21, Y22] $[$loc]?)

theorem r1 (dr : Bool) : ReachKC C D 1 dr Y1 :=
  .step .init (StepKC.quiet (Step.al _ 0 0 1 (by cw) (by cw) (by cw) (by intro u; simp [C]; omega))
    (by cw) (by cw) (by cw))
theorem r2 (dr : Bool) : ReachKC C D 1 dr Y2 :=
  .step (r1 dr) (StepKC.quiet (Step.al _ 0 1 2 (by cw) (by cw) (by cw) (by intro u; simp [C]; omega))
    (by cw) (by cw) (by cw))
theorem r3 (dr : Bool) : ReachKC C D 1 dr Y3 :=
  .step (r2 dr) (StepKC.quiet (Step.st _ 0 false 0 0 1 1 0 1 (by cw) (by cw) (by cw) (by cw) (by cw))
    rfl rfl (by cw))
theorem r4 (dr : Bool) : ReachKC C D 1 dr Y4 :=
  .step (r3 dr) (StepKC.quiet (Step.nul _ 0 false 1 (by cw) (by cw)) rfl rfl (by cw))
theorem r5 (dr : Bool) : ReachKC C D 1 dr Y5 :=
  .step (r4 dr) (StepKC.quiet (Step.h1 _ (by cw) ⟨lt1 (by cw), lt1 (by cw)⟩ (by cw)) rfl rfl (by cw))
theorem r6 (dr : Bool) : ReachKC C D 1 dr Y6 := by
  refine .step (r5 dr) (StepKC.push 0 false (fun x => x = 1) 1
    (Step.ck _ 0 (fun _ => False) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)
      (lt1 (by cw))) (by cw) (by cw) ?_ ?_ ?_ (by cw) (fun _ => by cw))
  · intro c' hc'; cw; split <;> simp [upd, hc']
  · intro x
    cw
    constructor
    · rintro ⟨e, ⟨o, i, h⟩, -⟩
      by_cases h0 : i = 0 <;> simp_all
    · rintro rfl; exact ⟨0, ⟨1, 0, by simp⟩, by decide⟩
  · cw
    rw [if_pos ⟨1, 0, ⟨1, 0, by simp⟩, by decide⟩]; simp [upd]
theorem r7 (dr : Bool) : ReachKC C D 1 dr Y7 := .step (r6 dr) (StepKC.wr Y6 0 false PA (by cw) (by cw))
theorem r8 (dr : Bool) : ReachKC C D 1 dr Y8 :=
  .step (r7 dr) (StepKC.bump Y7 0 false { PA with w := true } (by cw) (by cw))
theorem r9 (dr : Bool) : ReachKC C D 1 dr Y9 :=
  .step (r8 dr) (StepKC.quiet (Step.h1c _ (by cw) ⟨lt1 (by cw), lt1 (by cw)⟩) rfl rfl (by cw))
theorem r10 (dr : Bool) : ReachKC C D 1 dr Y10 :=
  .step (r9 dr) (StepKC.quiet (Step.ld _ 0 false 0 0 1 1 1 1 (by cw) (by cw) (by cw) (by cw))
    (by cw) (by cw) (by cw))
/-- the slow path pushes `Y` into the full thread buffer (`top = 1 = K`) -/
theorem r11 : ReachKC C D 1 true Y11 :=
  .step (r10 true) (StepKC.push 0 false (fun x => x = 2) 1
    (Step.sl _ 0 false 1 0 1 (.ptr 1 1 1) 2 0 2 (by cw)) (by cw) (by cw)
    (fun c' hc' => by cw; simp [hc']) (sl_buf (by cw) (by cw) (by cw)) (by cw) (by cw)
    (fun h => by cases h))
theorem full10 : Y10.top 0 false = 1 := by cw
theorem r12 : ReachKC C D 1 true Y12 := .step r11 (StepKC.wr Y11 0 false PY (by cw) (by cw))
theorem r13 : ReachKC C D 1 true Y13 :=
  .step r12 (StepKC.bump Y12 0 false { PY with w := true } (by cw) (by cw))
theorem r14 : ReachKC C D 1 true Y14 :=
  .step r13 (StepKC.quiet (Step.hl _ 0 false 1 0 1 (.ptr 1 1 1) (.ptr 2 0 2) (.ptr 2 1 2) (by cw))
    rfl rfl (by cw))
theorem r15 : ReachKC C D 1 true Y15 := .step r14 (StepKC.fl Y14 0 (by cw) (by cw))

theorem vis14 (x : Nat) : Y14.vis 0 x ↔ x = 1 := by
  constructor
  · rintro ⟨k, i, hi, hx⟩
    cases k
    · have : i = 0 := by cw at hi; omega
      subst this; cw at hx; exact hx
    · cw at hi
  · rintro rfl; exact ⟨false, 0, by cw, by cw⟩

theorem q15 (x : Nat) : Y15.s.q x ↔ x = 1 := by
  rw [← vis14]; show Y14.s.q x ∨ Y14.vis 0 x ↔ Y14.vis 0 x
  have : ¬ Y14.s.q x := by cw
  simp [this]

theorem fld15 (f : Nat) : (Y15.s.fld 1 f).good Y15.s.ep = true := by
  rcases (by omega : f = 0 ∨ f ≠ 0) with rfl | h0
  · cw
  · cw <;> simp [h0]

theorem q16 (x : Nat) : ¬ Y16.s.q x := by
  show ¬ (trSt Y15.s 1).q x
  rw [trSt_q _ _ (by cw) fld15, q15]; omega

theorem mark16 (y : Nat) : Y16.s.mark y ↔ y = 1 := by
  show (trSt Y15.s 1).mark y ↔ _
  rw [trSt_mark]; cw

theorem r16 : ReachKC C D 1 true Y16 :=
  .step r15 (StepKC.quiet (Step.tr _ 1 (by cw) ((q15 1).2 rfl) rfl (by cw)) (by cw) (by cw) (by cw))
theorem r17 : ReachKC C D 1 true Y17 := .step r16 (StepKC.rS Y16 (by cw) (by cw))
theorem r18 : ReachKC C D 1 true Y18 :=
  .step r17 (StepKC.rB5 Y17 0 rfl (by cw) (by cw) (by cw) (by cw) (by cw))
theorem r19 : ReachKC C D 1 true Y19 :=
  .step r18 (StepKC.quiet (Step.rQ5 _ rfl (by cw) (lt1 (by cw)) (fun x => q16 x) (lt1 (by cw)))
    rfl rfl (by cw))
theorem r20 : ReachKC C D 1 true Y20 :=
  .step r19 (StepKC.quiet (Step.rA5 _ 0 rfl (by cw) (by cw) (Or.inr ⟨by cw, by cw⟩))
    rfl rfl (by cw))
theorem r21 : ReachKC C D 1 true Y21 :=
  .step r20 (StepKC.rE5 Y20 rfl (by cw) (lt1 (by cw)) (lt1 ⟨by cw, by cw⟩) (by cw) (by cw))
theorem r22 : ReachKC C D 1 true Y22 :=
  .step r21 (StepKC.quiet (Step.ch _ (fun _ => False) (by cw) (by simp) (by simp)) rfl rfl (by cw))

theorem rchY (S : SX) (hs : S.s.slot 0 1 = .ptr 2 1 2) (hr : S.s.rs 2 = .untouched) :
    Rch C S.s 2 := by
  have h := RchG.slot (C := C) (sl := S.s.slot) (cl' := S.s.cl) (pc' := S.s.pc) (q' := S.s.q)
    (bf := S.s.buf) (fl := S.s.fld) (rs' := S.s.rs) 0 1 2 1 2 (by simp [C]) hs
  simpa [fwdR, hr] using h

/-- **Naive drop.** With capacity one and a full buffer dropping the entry (G1 and G2 kept), a
reachable state ends marking while `Y` (address 2) is reachable from the thread's slot,
unmarked and not in a young region: T2 is false. -/
theorem lost_drop : ReachKC C D 1 true Y21 ∧ Y21.s.cp = .ended ∧ Rch C Y21.s 2 ∧
    ¬ Y21.s.mark 2 ∧ ¬ Y21.s.young (C.reg 2) := by
  refine ⟨r21, by cw, rchY _ (by cw) (by cw), ?_, by cw⟩
  show ¬ Y16.s.mark 2
  rw [mark16]; omega

/-- **Naive drop, continued.** Choose frees the reachable object `Y`. -/
theorem lost_drop_freed : ReachKC C D 1 true Y22 ∧ Rch C Y22.s 2 ∧ ¬ Y22.s.live 2 := by
  refine ⟨r22, rchY _ (by cw) (by cw), ?_⟩
  have hm : ¬ Y16.s.mark 2 := by rw [mark16]; omega
  show ¬ (Y21.s.live 2 ∧ _)
  rintro ⟨-, h⟩
  apply h
  refine ⟨by cw, ?_⟩
  intro a ha
  have : a = 2 := ha
  subst this; exact hm

/-- T2 fails for the naive drop. -/
theorem T2_fails_drop : ¬ ∀ S, ReachKC C D 1 true S →
    (S.s.cp = .ended ∨ S.s.cp = .chosen) → ∀ x, Rch C S.s x → S.s.mark x := by
  intro h
  obtain ⟨hr, hc, hy, hm, -⟩ := lost_drop
  exact hm (h _ hr (Or.inl hc) 2 hy)

/-- In the design the same push is not enabled on the full buffer. -/
theorem design_blocks : ¬ (Y10.top 0 false < 1) := by rw [full10]; omega

/-! ## The design on the same run: fail over to draining -/

def Z11 : SX := flX Y10 0
def Z12 : SX :=
  pushX true true Z11 (slSt C Z11.s 0 false 1 0 1 (.ptr 1 1 1) 2 0 2) 0 false (fun x => x = 2) 1
def Z13 : SX := wrK 1 Z12 0 false ⟨0, 1, 1, fun x => x = 2, false⟩
def Z14 : SX := bumpK 1 Z13 0 false ⟨0, 1, 1, fun x => x = 2, true⟩
def Z15 : SX := { Z14 with s := hlSt Z14.s 0 false 1 0 1 (.ptr 2 0 2) (.ptr 2 1 2) }
def Z16 : SX := flX Z15 0

syntax "cu" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| cu $[$loc]?) => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, init, SX.init, SX.idle, SX.vis, SX.cnv, C, D, alSt, ldSt, slSt,
    hlSt, ckSt, ackSt, healToBuf, healToQ, chSt, pinSet, pushSet, isMark, colOf, Ref.good,
    obsFree, pushX, wrX, bumpX, wrK, bumpK, flX, rSX, rB5X, rE5X, PA, PY, Y0, Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8, Y9, Y10, Y11, Y12, Y13, Y14, Y15, Y16, Y17, Y18, Y19, Y20, Y21, Y22, Z11, Z12, Z13, Z14, Z15, Z16] $[$loc]?)

/-- the thread finds its buffer full and drains it (G2 holds: no push in flight) -/
theorem z11 : ReachKC C D 1 false Z11 := .step (r10 false) (StepKC.ovf Y10 0 false (by cu) (by cu) (by cu))
theorem z12 : ReachKC C D 1 false Z12 :=
  .step z11 (StepKC.push 0 false (fun x => x = 2) 1
    (Step.sl _ 0 false 1 0 1 (.ptr 1 1 1) 2 0 2 (by cu)) (by cu) (by cu)
    (fun c' hc' => by cu; simp [hc']) (sl_buf (by cu) (by cu) (by cu)) (by cu) (by cu)
    (fun _ => by cu))
theorem z13 : ReachKC C D 1 false Z13 := .step z12 (StepKC.wr Z12 0 false _ (by cu) (by cu))
theorem z14 : ReachKC C D 1 false Z14 := .step z13 (StepKC.bump Z13 0 false _ (by cu) (by cu))
theorem z15 : ReachKC C D 1 false Z15 :=
  .step z14 (StepKC.quiet (Step.hl _ 0 false 1 0 1 (.ptr 1 1 1) (.ptr 2 0 2) (.ptr 2 1 2) (by cu))
    rfl rfl (by cu))
theorem z16 : ReachKC C D 1 false Z16 := .step z15 (StepKC.fl Z15 0 (by cu) (by cu))

theorem visY10 (x : Nat) : Y10.vis 0 x ↔ x = 1 := by
  constructor
  · rintro ⟨k, i, hi, hx⟩
    cases k
    · have : i = 0 := by cu at hi; omega
      subst this; cu at hx; exact hx
    · cu at hi
  · rintro rfl; exact ⟨false, 0, by cu, by cu⟩

theorem visZ15 (x : Nat) : Z15.vis 0 x ↔ x = 2 := by
  constructor
  · rintro ⟨k, i, hi, hx⟩
    cases k
    · have : i = 0 := by cu at hi; omega
      subst this; cu at hx; exact hx
    · cu at hi
  · rintro rfl; exact ⟨false, 0, by cu, by cu⟩

/-- **Design witness.** On the run of `lost_drop`, the design drains the full buffer first
(`ovf`), and both `A` and `Y` reach the collector's queue. -/
theorem failover : ReachKC C D 1 false Z16 ∧ Z16.s.q 1 ∧ Z16.s.q 2 := by
  refine ⟨z16, ?_, ?_⟩
  · show (Z15.s.q 1 ∨ Z15.vis 0 1)
    left
    show (Z11.s.q 1)
    show Y10.s.q 1 ∨ Y10.vis 0 1
    exact Or.inr ((visY10 1).2 rfl)
  · show (Z15.s.q 2 ∨ Z15.vis 0 2)
    exact Or.inr ((visZ15 2).2 rfl)

end

end CexCap
end Binman
