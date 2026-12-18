import Binman.CexX

/-!
# Witness: an interleaved push in the design

The schedule of `CexX.lost_entry`, in the design (`StepX true true`: separate buffers and
counters). The thread reads its buffer's top for its push of `X` (address 3); its handler
interrupts it and pushes `Y` (address 2) completely, into the handler buffer; the thread then
writes and bumps. Between the thread's read and its bump, its entry is in the ghost buffer but
not visible (`hidden`), and G2 keeps the drain away (`not_idle`). After the bump both entries
are visible and the drain puts both into the queue (`witnessX`).
-/

namespace Binman
namespace WitnessX

open Classical
open CexX (C D lt1 P1 P2 sl_buf)

noncomputable section

def P3 : PX := ⟨0, 0, 1, fun x => x = 2, false⟩

def V0 : SX := SX.init
def V1 : SX := { V0 with s := alSt C D V0.s 0 0 1 }
def V2 : SX := { V1 with s := alSt C D V1.s 0 1 2 }
def V3 : SX := { V2 with s := { V2.s with fld := upd V2.s.fld 1 (upd (V2.s.fld 1) 0 (V2.s.slot 0 1)) } }
def V4 : SX := { V3 with s := alSt C D V3.s 0 1 3 }
def V5 : SX := { V4 with s := { V4.s with fld := upd V4.s.fld 1 (upd (V4.s.fld 1) 1 (V4.s.slot 0 1)) } }
def V6 : SX := { V5 with s := { V5.s with slot := upd V5.s.slot 0 (upd (V5.s.slot 0) 1 .null) } }
def V7 : SX := { V6 with s := { V6.s with ep := V6.s.ep + 1, cp := .h1wait, mark := fun _ => False,
                                          young := fun _ => False, rstage := 0 } }
def V8 : SX := pushX true true V7 (ckSt C V7.s 0 (fun _ => False)) 0 false (fun x => x = 1) 1
def V9 : SX := wrX true V8 0 false P1
def V10 : SX := bumpX true true V9 0 false { P1 with w := true }
def V11 : SX := { V10 with s := { V10.s with cp := .trace } }
def V12 : SX := { V11 with s := ldSt V11.s 0 false 1 1 1 (V11.s.slot 0 0) }
def V13 : SX :=
  pushX true true V12 (slSt C V12.s 0 false 1 1 1 (.ptr 1 1 1) 3 0 3) 0 false (fun x => x = 3) 1
def V14 : SX := { V13 with s := ldSt V13.s 0 true 1 0 2 (V13.s.slot 0 0) }
def V15 : SX :=
  pushX true true V14 (slSt C V14.s 0 true 1 0 2 (.ptr 1 1 1) 2 0 2) 0 true (fun x => x = 2) 1
def V16 : SX := wrX true V15 0 true P3
def V17 : SX := bumpX true true V16 0 true { P3 with w := true }
def V18 : SX := { V17 with s := hlSt V17.s 0 true 1 0 2 (.ptr 2 0 2) (.ptr 2 1 2) }
def V19 : SX := wrX true V18 0 false P2
def V20 : SX := bumpX true true V19 0 false { P2 with w := true }
def V21 : SX := { V20 with s := hlSt V20.s 0 false 1 1 1 (.ptr 3 0 3) (.ptr 3 1 3) }
def V22 : SX := flX V21 0

syntax "cv" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| cv $[$loc]?) => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, init, SX.init, SX.idle, SX.vis, SX.cnv, C, D, alSt, ldSt, slSt,
    hlSt, ckSt, ackSt, healToBuf, healToQ, pinSet, pushSet, isMark, colOf, Ref.good,
    obsFree, pushX, wrX, bumpX, flX, P1, P2, P3, V0, V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11, V12, V13, V14, V15, V16, V17, V18, V19, V20, V21, V22] $[$loc]?)

theorem v1 : ReachX C D true true V1 :=
  .step .init (StepX.quiet (Step.al _ 0 0 1 (by cv) (by cv) (by cv) (by intro u; simp [C]; omega))
    (by cv) (by cv) (by cv))
theorem v2 : ReachX C D true true V2 :=
  .step v1 (StepX.quiet (Step.al _ 0 1 2 (by cv) (by cv) (by cv) (by intro u; simp [C]; omega))
    (by cv) (by cv) (by cv))
theorem v3 : ReachX C D true true V3 :=
  .step v2 (StepX.quiet (Step.st _ 0 false 0 0 1 1 0 1 (by cv) (by cv) (by cv) (by cv) (by cv))
    rfl rfl (by cv))
theorem v4 : ReachX C D true true V4 :=
  .step v3 (StepX.quiet (Step.al _ 0 1 3 (by cv) (by cv) (by cv) (by intro u; simp [C]; omega))
    (by cv) (by cv) (by cv))
theorem v5 : ReachX C D true true V5 :=
  .step v4 (StepX.quiet (Step.st _ 0 false 0 1 1 1 0 1 (by cv) (by cv) (by cv) (by cv) (by cv))
    rfl rfl (by cv))
theorem v6 : ReachX C D true true V6 :=
  .step v5 (StepX.quiet (Step.nul _ 0 false 1 (by cv) (by cv)) rfl rfl (by cv))
theorem v7 : ReachX C D true true V7 :=
  .step v6 (StepX.quiet (Step.h1 _ (by cv) ⟨lt1 (by cv), lt1 (by cv)⟩ (by cv)) rfl rfl (by cv))
theorem v8 : ReachX C D true true V8 := by
  refine .step v7 (StepX.push 0 false (fun x => x = 1) 1
    (Step.ck _ 0 (fun _ => False) (by cv) (by cv) (by cv) (by cv) (by cv) (by cv) (by cv)
      (lt1 (by cv))) (by cv) (by cv) ?_ ?_ ?_ (by cv))
  · intro c' hc'; cv; split <;> simp [upd, hc']
  · intro x
    cv
    constructor
    · rintro ⟨e, ⟨o, i, h⟩, -⟩
      by_cases h1 : i = 1 <;> by_cases h0 : i = 0 <;> simp_all
    · rintro rfl; exact ⟨0, ⟨1, 0, by simp⟩, by decide⟩
  · cv
    rw [if_pos ⟨1, 0, ⟨1, 0, by simp⟩, by decide⟩]; simp [upd]
theorem v9 : ReachX C D true true V9 := .step v8 (StepX.wr V8 0 false P1 (by cv) (by cv))
theorem v10 : ReachX C D true true V10 :=
  .step v9 (StepX.bump V9 0 false { P1 with w := true } (by cv) (by cv))
theorem v11 : ReachX C D true true V11 :=
  .step v10 (StepX.quiet (Step.h1c _ (by cv) ⟨lt1 (by cv), lt1 (by cv)⟩) rfl rfl (by cv))
theorem v12 : ReachX C D true true V12 :=
  .step v11 (StepX.quiet (Step.ld _ 0 false 0 1 1 1 1 1 (by cv) (by cv) (by cv) (by cv))
    (by cv) (by cv) (by cv))
theorem v13 : ReachX C D true true V13 :=
  .step v12 (StepX.push 0 false (fun x => x = 3) 1
    (Step.sl _ 0 false 1 1 1 (.ptr 1 1 1) 3 0 3 (by cv)) (by cv) (by cv)
    (fun c' hc' => by cv; simp [hc']) (sl_buf (by cv) (by cv) (by cv)) (by cv) (by cv))
theorem v14 : ReachX C D true true V14 :=
  .step v13 (StepX.quiet (Step.ld _ 0 true 0 0 2 1 1 1 (by cv) (by cv) (by cv) (by cv))
    (by cv) (by cv) (by cv))
theorem v15 : ReachX C D true true V15 :=
  .step v14 (StepX.push 0 true (fun x => x = 2) 1
    (Step.sl _ 0 true 1 0 2 (.ptr 1 1 1) 2 0 2 (by cv)) (by cv) (by cv)
    (fun c' hc' => by cv; simp [hc']) (sl_buf (by cv) (by cv) (by cv)) (by cv) (by cv))
theorem v16 : ReachX C D true true V16 := .step v15 (StepX.wr V15 0 true P3 (by cv) (by cv))
theorem v17 : ReachX C D true true V17 :=
  .step v16 (StepX.bump V16 0 true { P3 with w := true } (by cv) (by cv))
theorem v18 : ReachX C D true true V18 :=
  .step v17 (StepX.quiet (Step.hl _ 0 true 1 0 2 (.ptr 1 1 1) (.ptr 2 0 2) (.ptr 2 1 2) (by cv))
    rfl rfl (by cv))
theorem v19 : ReachX C D true true V19 := .step v18 (StepX.wr V18 0 false P2 (by cv) (by cv))
theorem v20 : ReachX C D true true V20 :=
  .step v19 (StepX.bump V19 0 false { P2 with w := true } (by cv) (by cv))
theorem v21 : ReachX C D true true V21 :=
  .step v20 (StepX.quiet (Step.hl _ 0 false 1 1 1 (.ptr 1 1 1) (.ptr 3 0 3) (.ptr 3 1 3) (by cv))
    rfl rfl (by cv))
theorem v22 : ReachX C D true true V22 := .step v21 (StepX.fl V21 0 (by cv) (by cv))

/-- After the handler's complete push, the thread's entry `X` is counted in the ghost buffer but
not visible, and the thread's push is still in flight. -/
theorem hidden : V18.s.buf 0 3 ∧ ¬ V18.vis 0 3 ∧ V18.vis 0 2 ∧ V18.pf 0 false = some P2 := by
  refine ⟨by cv, ?_, ⟨true, 0, by cv, by cv⟩, by cv⟩
  rintro ⟨k, i, hi, hx⟩
  cases k
  · have : i = 0 := by cv at hi; omega
    subst this; cv at hx
  · have : i = 0 := by cv at hi; omega
    subst this; cv at hx

/-- G2 keeps the drain, the observation and the end of the round away from CPU 0 then. -/
theorem not_idle : ¬ V18.idle 0 := by cv

theorem vis21 (x : Nat) : V21.vis 0 x ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
  constructor
  · rintro ⟨k, i, hi, hx⟩
    cases k
    · have : i = 0 ∨ i = 1 := by cv at hi; omega
      rcases this with rfl | rfl <;> (cv at hx; omega)
    · have : i = 0 := by cv at hi; omega
      subst this; cv at hx; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨false, 0, by cv, by cv⟩
    · exact ⟨true, 0, by cv, by cv⟩
    · exact ⟨false, 1, by cv, by cv⟩

/-- **Witness.** In the design, the interleaved push of the lost-entry schedule loses nothing:
both the thread's entry `X` and its handler's entry `Y` reach the collector's queue. -/
theorem witnessX : ReachX C D true true V22 ∧ (∀ x, V22.s.q x ↔ x = 1 ∨ x = 2 ∨ x = 3) := by
  refine ⟨v22, fun x => ?_⟩
  rw [← vis21]; show V21.s.q x ∨ V21.vis 0 x ↔ V21.vis 0 x
  have : ¬ V21.s.q x := by cv
  simp [this]

end

end WitnessX
end Binman
