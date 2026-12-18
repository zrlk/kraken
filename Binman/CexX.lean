import Binman.XBuf

/-!
# Shared mark buffers or shared counters lose marking work

Two relaxations of the design in `Binman/XBuf.lean`, with every guard (G1, G2) kept:

* `StepX false true`: one buffer per CPU, shared by thread and handler context (separate
  counters). **Lost entry** (`lost_entry`): the thread reads the top index `k` of the buffer for
  its push of `X`. Its handler interrupts it, pushes `Y` at `k`, sets the top to `k + 1`, and heals
  the field it loaded (now good, so `Y` is never pushed again). The thread resumes, writes `X` at
  `k` (overwriting `Y`) and sets the top to `k + 1`. The drain sees only `X`. The round ends with
  `Y` reachable (from a slot, and from a marked object through a good reference) and unmarked:
  T2 is false. Choose then frees it.
* `StepX true false`: one counter per CPU, shared (separate buffers). **Lost count**
  (`lost_count`): the thread reads the counter `n` for its push of `X`. Its handler pushes `Y1`
  and `Y2` (counter `n + 2`). The round starts and reads `n + 2`. The thread writes back `n + 1`.
  The thread loads `Z` (bad colour) and its handler clears the field it came from. The buffers
  are drained, traced and observed empty. The thread's slow path pushes `Z` (counter `n + 2`,
  equal to the round's). The counters compare equal and the round ends with `Z` in a buffer,
  never traced: `Z` is reachable from the thread's slot and unmarked. T2 is false; choose frees
  `Z`.

Design: F4 and F5 on. One thread (thread 0) on CPU 0; a handler is its second context. Each
address is its own region. A = 1 holds the references.
-/

namespace Binman
namespace CexX

open Classical

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

theorem lt1 {P : Nat → Prop} (h0 : P 0) : ∀ u, u < 1 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0

/-! ## Lost entry: a shared buffer -/

def P1 : PX := ⟨0, 0, 1, fun x => x = 1, false⟩
def P2 : PX := ⟨1, 1, 1, fun x => x = 3, false⟩
def P3 : PX := ⟨1, 0, 1, fun x => x = 2, false⟩

def X0 : SX := SX.init
def X1 : SX := { X0 with s := alSt C D X0.s 0 0 1 }
def X2 : SX := { X1 with s := alSt C D X1.s 0 1 2 }
def X3 : SX := { X2 with s := { X2.s with fld := upd X2.s.fld 1 (upd (X2.s.fld 1) 0 (X2.s.slot 0 1)) } }
def X4 : SX := { X3 with s := alSt C D X3.s 0 1 3 }
def X5 : SX := { X4 with s := { X4.s with fld := upd X4.s.fld 1 (upd (X4.s.fld 1) 1 (X4.s.slot 0 1)) } }
def X6 : SX := { X5 with s := { X5.s with slot := upd X5.s.slot 0 (upd (X5.s.slot 0) 1 .null) } }
def X7 : SX := { X6 with s := { X6.s with ep := X6.s.ep + 1, cp := .h1wait, mark := fun _ => False,
                                          young := fun _ => False, rstage := 0 } }
def X8 : SX := pushX false true X7 (ckSt C X7.s 0 (fun _ => False)) 0 false (fun x => x = 1) 1
def X9 : SX := wrX false X8 0 false P1
def X10 : SX := bumpX false true X9 0 false { P1 with w := true }
def X11 : SX := { X10 with s := { X10.s with cp := .trace } }
def X12 : SX := { X11 with s := ldSt X11.s 0 false 1 1 1 (X11.s.slot 0 0) }
def X13 : SX :=
  pushX false true X12 (slSt C X12.s 0 false 1 1 1 (.ptr 1 1 1) 3 0 3) 0 false (fun x => x = 3) 1
def X14 : SX := { X13 with s := ldSt X13.s 0 true 1 0 2 (X13.s.slot 0 0) }
def X15 : SX :=
  pushX false true X14 (slSt C X14.s 0 true 1 0 2 (.ptr 1 1 1) 2 0 2) 0 true (fun x => x = 2) 1
def X16 : SX := wrX false X15 0 true P3
def X17 : SX := bumpX false true X16 0 true { P3 with w := true }
def X18 : SX := { X17 with s := hlSt X17.s 0 true 1 0 2 (.ptr 2 0 2) (.ptr 2 1 2) }
def X19 : SX := wrX false X18 0 false P2
def X20 : SX := bumpX false true X19 0 false { P2 with w := true }
def X21 : SX := { X20 with s := hlSt X20.s 0 false 1 1 1 (.ptr 3 0 3) (.ptr 3 1 3) }
def X22 : SX := flX X21 0
def X23 : SX := { X22 with s := trSt X22.s 1 }
def X24 : SX := { X23 with s := trSt X23.s 3 }
def X25 : SX := rSX X24
def X26 : SX := rB5X X25 0
def X27 : SX := { X26 with s := { X26.s with rstage := 2 } }
def X28 : SX := { X27 with s := { X27.s with rack := upd X27.s.rack 0 True } }
def X29 : SX := rE5X X28
def X30 : SX := { X29 with s := chSt C X29.s (fun _ => False) }

section trs
variable (s : St) (x : Nat)
@[simp] theorem trSt_ep : (trSt s x).ep = s.ep := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_cp : (trSt s x).cp = s.cp := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_live : (trSt s x).live = s.live := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_young : (trSt s x).young = s.young := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_buf : (trSt s x).buf = s.buf := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_cnt : (trSt s x).cnt = s.cnt := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_rs : (trSt s x).rs = s.rs := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_ev : (trSt s x).ev = s.ev := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_seen : (trSt s x).seen = s.seen := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_parked : (trSt s x).parked = s.parked := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_cpu : (trSt s x).cpu = s.cpu := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_slot : (trSt s x).slot = s.slot := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_deep : (trSt s x).deep = s.deep := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_pc : (trSt s x).pc = s.pc := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_cseen : (trSt s x).cseen = s.cseen := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_rstage : (trSt s x).rstage = s.rstage := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_r0 : (trSt s x).r0 = s.r0 := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_rc0 : (trSt s x).rc0 = s.rc0 := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_rack : (trSt s x).rack = s.rack := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_rbuf : (trSt s x).rbuf = s.rbuf := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_sc : (trSt s x).sc = s.sc := by unfold trSt; dsimp only; split <;> rfl
@[simp] theorem trSt_cop : (trSt s x).cop = s.cop := by unfold trSt; dsimp only; split <;> rfl
theorem trSt_mark (y : Nat) : (trSt s x).mark y ↔ s.mark y ∨ y = x := by
  unfold trSt; dsimp only; split
  · rename_i h; constructor
    · exact Or.inl
    · rintro (h' | rfl)
      · exact h'
      · exact h
  · by_cases hy : y = x <;> simp [upd, hy]
/-- Tracing an unmarked object with no field of a bad colour only marks it and dequeues it. -/
theorem trSt_q (hm : ¬ s.mark x) (hg : ∀ f, (s.fld x f).good s.ep = true) (y : Nat) :
    (trSt s x).q y ↔ y ≠ x ∧ s.q y := by
  unfold trSt; dsimp only; simp only [hm, ↓reduceIte]
  simp only [pushSet]
  constructor
  · rintro (h | ⟨-, a, e, o, ⟨f, hf, -⟩, -⟩)
    · exact h
    · rw [hg f] at hf; cases hf
  · exact Or.inl
theorem trSt_ccnt (hm : ¬ s.mark x) (hg : ∀ f, (s.fld x f).good s.ep = true) :
    (trSt s x).ccnt = s.ccnt := by
  unfold trSt; dsimp only; simp only [hm, ↓reduceIte]
  have hn : ¬ ∃ f, Ref.good s.ep (s.fld x f) = false := by
    rintro ⟨f, hf⟩; rw [hg f] at hf; cases hf
  simp only [hn, ↓reduceIte]
theorem trSt_fld_ne {y : Nat} (h : y ≠ x) : (trSt s x).fld y = s.fld y := by
  unfold trSt; dsimp only; split
  · rfl
  · simp [upd, h]
end trs

syntax "cx" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| cx $[$loc]?) => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, init, SX.init, SX.idle, SX.vis, SX.cnv, C, D, alSt, ldSt, slSt,
    hlSt, ckSt, ackSt, healToBuf, healToQ, chSt, pinSet, pushSet, isMark, colOf, Ref.good,
    obsFree, pushX, wrX, bumpX, flX, rSX, rB5X, rE5X, P1, P2, P3,
    X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15, X16, X17, X18, X19,
    X20, X21, X22, X23, X24, X25, X26, X27, X28, X29, X30] $[$loc]?)
syntax "cxa" : tactic
macro_rules
  | `(tactic| cxa) => `(tactic| simp_all [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, init, SX.init, SX.idle, SX.vis, SX.cnv, C, D, alSt, ldSt, slSt,
    hlSt, ckSt, ackSt, healToBuf, healToQ, chSt, pinSet, pushSet, isMark, colOf, Ref.good,
    obsFree, pushX, wrX, bumpX, flX, rSX, rB5X, rE5X, P1, P2, P3,
    X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15, X16, X17, X18, X19,
    X20, X21, X22, X23, X24, X25, X26, X27, X28, X29, X30])

/-- The ghost buffer after a slow-path push. -/
theorem sl_buf {s : St} {t : Nat} {h : Bool} {a f j : Nat} {sr : Ref} {x e o c y : Nat}
    (hm : isMark s.ep) (hc : s.cpu t = c) (hy : s.fwdA x = y) (z : Nat) :
    (slSt C s t h a f j sr x e o).buf c z ↔ s.buf c z ∨ z = y := by
  subst hc hy; by_cases hz : z = s.fwdA x <;> simp [slSt, hm, upd, hz]

theorem slot7 : X7.s.slot 0 = fun i => if i = 0 then .ptr 1 0 1 else .null := by
  funext i; cx; split <;> simp_all

theorem r1 : ReachX C D false true X1 :=
  .step .init (StepX.quiet (Step.al _ 0 0 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
    (by cx) (by cx) (by cx))
theorem r2 : ReachX C D false true X2 :=
  .step r1 (StepX.quiet (Step.al _ 0 1 2 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
    (by cx) (by cx) (by cx))
theorem r3 : ReachX C D false true X3 :=
  .step r2 (StepX.quiet (Step.st _ 0 false 0 0 1 1 0 1 (by cx) (by cx) (by cx) (by cx) (by cx))
    rfl rfl (by cx))
theorem r4 : ReachX C D false true X4 :=
  .step r3 (StepX.quiet (Step.al _ 0 1 3 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
    (by cx) (by cx) (by cx))
theorem r5 : ReachX C D false true X5 :=
  .step r4 (StepX.quiet (Step.st _ 0 false 0 1 1 1 0 1 (by cx) (by cx) (by cx) (by cx) (by cx))
    rfl rfl (by cx))
theorem r6 : ReachX C D false true X6 :=
  .step r5 (StepX.quiet (Step.nul _ 0 false 1 (by cx) (by cx)) rfl rfl (by cx))
theorem r7 : ReachX C D false true X7 :=
  .step r6 (StepX.quiet (Step.h1 _ (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩ (by cx)) rfl rfl (by cx))
theorem r8 : ReachX C D false true X8 := by
  refine .step r7 (StepX.push 0 false (fun x => x = 1) 1
    (Step.ck _ 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
      (lt1 (by cx))) (by cx) (by cx) ?_ ?_ ?_ (by cx))
  · intro c' hc'; cx; split <;> simp [upd, hc']
  · intro x
    cx
    constructor
    · rintro ⟨e, ⟨o, i, h⟩, -⟩
      by_cases h1 : i = 1 <;> by_cases h0 : i = 0 <;> simp_all
    · rintro rfl; exact ⟨0, ⟨1, 0, by simp⟩, by decide⟩
  · cx
    rw [if_pos ⟨1, 0, ⟨1, 0, by simp⟩, by decide⟩]; simp [upd]

theorem r9 : ReachX C D false true X9 := .step r8 (StepX.wr X8 0 false P1 (by cx) (by cx))
theorem r10 : ReachX C D false true X10 :=
  .step r9 (StepX.bump X9 0 false { P1 with w := true } (by cx) (by cx))
theorem r11 : ReachX C D false true X11 :=
  .step r10 (StepX.quiet (Step.h1c _ (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩) rfl rfl (by cx))
theorem r12 : ReachX C D false true X12 :=
  .step r11 (StepX.quiet (Step.ld _ 0 false 0 1 1 1 1 1 (by cx) (by cx) (by cx) (by cx))
    (by cx) (by cx) (by cx))
theorem r13 : ReachX C D false true X13 :=
  .step r12 (StepX.push 0 false (fun x => x = 3) 1
    (Step.sl _ 0 false 1 1 1 (.ptr 1 1 1) 3 0 3 (by cx)) (by cx) (by cx)
    (fun c' hc' => by cx; simp [hc']) (sl_buf (by cx) (by cx) (by cx)) (by cx) (by cx))
theorem r14 : ReachX C D false true X14 :=
  .step r13 (StepX.quiet (Step.ld _ 0 true 0 0 2 1 1 1 (by cx) (by cx) (by cx) (by cx))
    (by cx) (by cx) (by cx))
theorem r15 : ReachX C D false true X15 :=
  .step r14 (StepX.push 0 true (fun x => x = 2) 1
    (Step.sl _ 0 true 1 0 2 (.ptr 1 1 1) 2 0 2 (by cx)) (by cx) (by cx)
    (fun c' hc' => by cx; simp [hc']) (sl_buf (by cx) (by cx) (by cx)) (by cx) (by cx))
theorem r16 : ReachX C D false true X16 := .step r15 (StepX.wr X15 0 true P3 (by cx) (by cx))
theorem r17 : ReachX C D false true X17 :=
  .step r16 (StepX.bump X16 0 true { P3 with w := true } (by cx) (by cx))
theorem r18 : ReachX C D false true X18 :=
  .step r17 (StepX.quiet (Step.hl _ 0 true 1 0 2 (.ptr 1 1 1) (.ptr 2 0 2) (.ptr 2 1 2) (by cx))
    rfl rfl (by cx))
theorem r19 : ReachX C D false true X19 := .step r18 (StepX.wr X18 0 false P2 (by cx) (by cx))
theorem r20 : ReachX C D false true X20 :=
  .step r19 (StepX.bump X19 0 false { P2 with w := true } (by cx) (by cx))
theorem r21 : ReachX C D false true X21 :=
  .step r20 (StepX.quiet (Step.hl _ 0 false 1 1 1 (.ptr 1 1 1) (.ptr 3 0 3) (.ptr 3 1 3) (by cx))
    rfl rfl (by cx))
theorem r22 : ReachX C D false true X22 := .step r21 (StepX.fl X21 0 (by cx) (by cx))

/-- After the thread's write the shared buffer holds `A` and `X`; `Y` was overwritten. -/
theorem vis21 (x : Nat) : X21.vis 0 x ↔ x = 1 ∨ x = 3 := by
  constructor
  · rintro ⟨k, i, hi, hx⟩
    cases k
    · have : i = 0 ∨ i = 1 := by cx at hi; omega
      rcases this with rfl | rfl
      · cx at hx; exact Or.inl hx
      · cx at hx; exact Or.inr hx
    · cx at hi
  · rintro (rfl | rfl)
    · exact ⟨false, 0, by cx, by cx⟩
    · exact ⟨false, 1, by cx, by cx⟩

theorem q22 (x : Nat) : X22.s.q x ↔ x = 1 ∨ x = 3 := by
  rw [← vis21]; show X21.s.q x ∨ X21.vis 0 x ↔ X21.vis 0 x
  have : ¬ X21.s.q x := by cx
  simp [this]

theorem r23 : ReachX C D false true X23 :=
  .step r22 (StepX.quiet (Step.tr _ 1 (by cx) ((q22 1).2 (Or.inl rfl)) rfl (by cx))
    (by cx) (by cx) (by cx))

theorem fld22 (f : Nat) : (X22.s.fld 1 f).good X22.s.ep = true := by
  rcases (by omega : f = 0 ∨ f = 1 ∨ (f ≠ 0 ∧ f ≠ 1)) with rfl | rfl | ⟨h0, h1⟩
  · cx
  · cx
  · cx <;> simp [h0, h1]

theorem q23 (x : Nat) : X23.s.q x ↔ x = 3 := by
  show (trSt X22.s 1).q x ↔ _
  rw [trSt_q _ _ (by cx) fld22, q22]; omega

theorem fld23 (f : Nat) : (X23.s.fld 3 f).good X23.s.ep = true := by
  show ((trSt X22.s 1).fld 3 f).good (trSt X22.s 1).ep = true
  have hm : ¬ X22.s.mark 1 := by cx
  rw [trSt_fld_ne _ _ (by decide : (3:Nat) ≠ 1), trSt_ep]; cx

theorem mark23 : ¬ X23.s.mark 3 := by
  show ¬ (trSt X22.s 1).mark 3
  rw [trSt_mark]; cx

theorem r24 : ReachX C D false true X24 :=
  .step r23 (StepX.quiet (Step.tr _ 3 (by cx) ((q23 3).2 rfl) rfl (by cx))
    (by cx) (by cx) (by cx))

theorem q24 (x : Nat) : ¬ X24.s.q x := by
  show ¬ (trSt X23.s 3).q x
  rw [trSt_q _ _ mark23 fld23, q23]; omega

theorem ccnt24 : X24.s.ccnt = X22.s.ccnt := by
  show (trSt X23.s 3).ccnt = _
  rw [trSt_ccnt _ _ mark23 fld23]
  show (trSt X22.s 1).ccnt = _
  rw [trSt_ccnt _ _ (by cx) fld22]

theorem mark24 (y : Nat) : X24.s.mark y ↔ y = 1 ∨ y = 3 := by
  show (trSt X23.s 3).mark y ↔ _
  rw [trSt_mark]; show (trSt X22.s 1).mark y ∨ y = 3 ↔ _
  rw [trSt_mark]; cx

theorem r25 : ReachX C D false true X25 := .step r24 (StepX.rS X24 (by cx) (by cx))
theorem r26 : ReachX C D false true X26 :=
  .step r25 (StepX.rB5 X25 0 rfl (by cx) (by cx) (by cx) (by cx) (by cx))
theorem r27 : ReachX C D false true X27 :=
  .step r26 (StepX.quiet (Step.rQ5 _ rfl (by cx) (lt1 (by cx)) (fun x => q24 x) (lt1 (by cx)))
    rfl rfl (by cx))
theorem r28 : ReachX C D false true X28 :=
  .step r27 (StepX.quiet (Step.rA5 _ 0 rfl (by cx) (by cx) (Or.inr ⟨by cx, by cx⟩))
    rfl rfl (by cx))
theorem r29 : ReachX C D false true X29 :=
  .step r28 (StepX.rE5 X28 rfl (by cx) (lt1 (by cx)) (lt1 ⟨by cx, by cx⟩) rfl (by cx))
theorem r30 : ReachX C D false true X30 :=
  .step r29 (StepX.quiet (Step.ch _ (fun _ => False) (by cx) (by simp) (by simp)) rfl rfl (by cx))

theorem rchY (S : SX) (hs : S.s.slot 0 2 = .ptr 2 1 2) (hr : S.s.rs 2 = .untouched) :
    Rch C S.s 2 := by
  have h := RchG.slot (C := C) (sl := S.s.slot) (cl' := S.s.cl) (pc' := S.s.pc) (q' := S.s.q)
    (bf := S.s.buf) (fl := S.s.fld) (rs' := S.s.rs) 0 2 2 1 2 (by simp [C]) hs
  simpa [fwdR, hr] using h

/-- **Lost entry.** With one buffer per CPU shared by a thread and its handler (separate
counters, G1 and G2 kept), a reachable state ends marking while `Y` (address 2) is reachable
from the handler's slot, unmarked and not in a young region: T2 is false. -/
theorem lost_entry : ReachX C D false true X29 ∧ X29.s.cp = .ended ∧ Rch C X29.s 2 ∧
    ¬ X29.s.mark 2 ∧ ¬ X29.s.young (C.reg 2) := by
  refine ⟨r29, by cx, rchY _ (by cx) (by cx), ?_, by cx⟩
  show ¬ X24.s.mark 2
  rw [mark24]; omega

/-- **Lost entry, continued.** Choose frees the reachable object `Y`. -/
theorem lost_entry_freed : ReachX C D false true X30 ∧ Rch C X30.s 2 ∧ ¬ X30.s.live 2 := by
  refine ⟨r30, rchY _ (by cx) (by cx), ?_⟩
  have hm : ¬ X24.s.mark 2 := by rw [mark24]; omega
  show ¬ (X29.s.live 2 ∧ _)
  rintro ⟨-, h⟩
  apply h
  refine ⟨by cx, ?_⟩
  intro a ha
  have : a = 2 := ha
  subst this; exact hm

/-- T2 fails for the shared buffer. -/
theorem T2_fails_shared_buf : ¬ ∀ S, ReachX C D false true S →
    (S.s.cp = .ended ∨ S.s.cp = .chosen) → ∀ x, Rch C S.s x → S.s.mark x := by
  intro h
  obtain ⟨hr, hc, hy, hm, -⟩ := lost_entry
  exact hm (h _ hr (Or.inl hc) 2 hy)

/-! ## Lost count: a shared counter -/

def Q1 : PX := ⟨0, 0, 1, fun x => x = 1, false⟩
def Q2 : PX := ⟨1, 1, 1, fun x => x = 2, false⟩
def Q3 : PX := ⟨0, 1, 1, fun x => x = 3, false⟩
def Q4 : PX := ⟨1, 2, 1, fun x => x = 4, false⟩
def Q5 : PX := ⟨0, 2, 1, fun x => x = 5, false⟩

def W0 : SX := SX.init
def W1 : SX := { W0 with s := alSt C D W0.s 0 0 1 }
def W2 : SX := { W1 with s := alSt C D W1.s 0 1 2 }
def W3 : SX := { W2 with s := { W2.s with fld := upd W2.s.fld 1 (upd (W2.s.fld 1) 0 (W2.s.slot 0 1)) } }
def W4 : SX := { W3 with s := alSt C D W3.s 0 1 3 }
def W5 : SX := { W4 with s := { W4.s with fld := upd W4.s.fld 1 (upd (W4.s.fld 1) 1 (W4.s.slot 0 1)) } }
def W6 : SX := { W5 with s := alSt C D W5.s 0 1 4 }
def W7 : SX := { W6 with s := { W6.s with fld := upd W6.s.fld 1 (upd (W6.s.fld 1) 2 (W6.s.slot 0 1)) } }
def W8 : SX := { W7 with s := alSt C D W7.s 0 1 5 }
def W9 : SX := { W8 with s := { W8.s with fld := upd W8.s.fld 1 (upd (W8.s.fld 1) 3 (W8.s.slot 0 1)) } }
def W10 : SX := { W9 with s := { W9.s with slot := upd W9.s.slot 0 (upd (W9.s.slot 0) 1 .null) } }
def W11 : SX := { W10 with s := { W10.s with ep := W10.s.ep + 1, cp := .h1wait, mark := fun _ => False,
                                             young := fun _ => False, rstage := 0 } }
def W12 : SX := pushX true false W11 (ckSt C W11.s 0 (fun _ => False)) 0 false (fun x => x = 1) 1
def W13 : SX := wrX true W12 0 false Q1
def W14 : SX := bumpX true false W13 0 false { Q1 with w := true }
def W15 : SX := { W14 with s := { W14.s with cp := .trace } }
def W16 : SX := { W15 with s := ldSt W15.s 0 false 1 0 1 (W15.s.slot 0 0) }
def W17 : SX :=
  pushX true false W16 (slSt C W16.s 0 false 1 0 1 (.ptr 1 1 1) 2 0 2) 0 false (fun x => x = 2) 1
def W18 : SX := { W17 with s := ldSt W17.s 0 true 1 1 2 (W17.s.slot 0 0) }
def W19 : SX :=
  pushX true false W18 (slSt C W18.s 0 true 1 1 2 (.ptr 1 1 1) 3 0 3) 0 true (fun x => x = 3) 1
def W20 : SX := wrX true W19 0 true Q3
def W21 : SX := bumpX true false W20 0 true { Q3 with w := true }
def W22 : SX := { W21 with s := hlSt W21.s 0 true 1 1 2 (.ptr 3 0 3) (.ptr 3 1 3) }
def W23 : SX := { W22 with s := ldSt W22.s 0 true 1 2 3 (W22.s.slot 0 0) }
def W24 : SX :=
  pushX true false W23 (slSt C W23.s 0 true 1 2 3 (.ptr 1 1 1) 4 0 4) 0 true (fun x => x = 4) 1
def W25 : SX := wrX true W24 0 true Q4
def W26 : SX := bumpX true false W25 0 true { Q4 with w := true }
def W27 : SX := { W26 with s := hlSt W26.s 0 true 1 2 3 (.ptr 4 0 4) (.ptr 4 1 4) }
def W28 : SX := rSX W27
def W29 : SX := wrX true W28 0 false Q2
def W30 : SX := bumpX true false W29 0 false { Q2 with w := true }
def W31 : SX := { W30 with s := hlSt W30.s 0 false 1 0 1 (.ptr 2 0 2) (.ptr 2 1 2) }
def W32 : SX := { W31 with s := ldSt W31.s 0 false 1 3 4 (W31.s.slot 0 0) }
def W33 : SX := { W32 with s := { W32.s with fld := upd W32.s.fld 1 (upd (W32.s.fld 1) 3 (W32.s.slot 0 5)) } }
def W34 : SX := flX W33 0
def W35 : SX := { W34 with s := trSt W34.s 1 }
def W36 : SX := { W35 with s := trSt W35.s 2 }
def W37 : SX := { W36 with s := trSt W36.s 3 }
def W38 : SX := { W37 with s := trSt W37.s 4 }
def W39 : SX := rB5X W38 0
def W40 : SX := { W39 with s := { W39.s with rstage := 2 } }
def W41 : SX :=
  pushX true false W40 (slSt C W40.s 0 false 1 3 4 (.ptr 1 1 1) 5 0 5) 0 false (fun x => x = 5) 1
def W42 : SX := wrX true W41 0 false Q5
def W43 : SX := bumpX true false W42 0 false { Q5 with w := true }
def W44 : SX := { W43 with s := hlSt W43.s 0 false 1 3 4 (.ptr 5 0 5) (.ptr 5 1 5) }
def W45 : SX := { W44 with s := { W44.s with rack := upd W44.s.rack 0 True } }
def W46 : SX := rE5X W45
def W47 : SX := { W46 with s := chSt C W46.s (fun _ => False) }

syntax "cy" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| cy $[$loc]?) => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, init, SX.init, SX.idle, SX.vis, SX.cnv, C, D, alSt, ldSt, slSt,
    hlSt, ckSt, ackSt, healToBuf, healToQ, chSt, pinSet, pushSet, isMark, colOf, Ref.good,
    obsFree, pushX, wrX, bumpX, flX, rSX, rB5X, rE5X, Q1, Q2, Q3, Q4, Q5, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, W32, W33, W34, W35, W36, W37, W38, W39, W40, W41, W42, W43, W44, W45, W46, W47] $[$loc]?)
syntax "cya" : tactic
macro_rules
  | `(tactic| cya) => `(tactic| simp_all [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, init, SX.init, SX.idle, SX.vis, SX.cnv, C, D, alSt, ldSt, slSt,
    hlSt, ckSt, ackSt, healToBuf, healToQ, chSt, pinSet, pushSet, isMark, colOf, Ref.good,
    obsFree, pushX, wrX, bumpX, flX, rSX, rB5X, rE5X, Q1, Q2, Q3, Q4, Q5, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, W32, W33, W34, W35, W36, W37, W38, W39, W40, W41, W42, W43, W44, W45, W46, W47])

theorem w1 : ReachX C D true false W1 :=
  .step .init (StepX.quiet (Step.al _ 0 0 1 (by cy) (by cy) (by cy) (by intro u; simp [C]; omega))
    (by cy) (by cy) (by cy))
theorem w2 : ReachX C D true false W2 :=
  .step w1 (StepX.quiet (Step.al _ 0 1 2 (by cy) (by cy) (by cy) (by intro u; simp [C]; omega))
    (by cy) (by cy) (by cy))
theorem w3 : ReachX C D true false W3 :=
  .step w2 (StepX.quiet (Step.st _ 0 false 0 0 1 1 0 1 (by cy) (by cy) (by cy) (by cy) (by cy))
    rfl rfl (by cy))
theorem w4 : ReachX C D true false W4 :=
  .step w3 (StepX.quiet (Step.al _ 0 1 3 (by cy) (by cy) (by cy) (by intro u; simp [C]; omega))
    (by cy) (by cy) (by cy))
theorem w5 : ReachX C D true false W5 :=
  .step w4 (StepX.quiet (Step.st _ 0 false 0 1 1 1 0 1 (by cy) (by cy) (by cy) (by cy) (by cy))
    rfl rfl (by cy))
theorem w6 : ReachX C D true false W6 :=
  .step w5 (StepX.quiet (Step.al _ 0 1 4 (by cy) (by cy) (by cy) (by intro u; simp [C]; omega))
    (by cy) (by cy) (by cy))
theorem w7 : ReachX C D true false W7 :=
  .step w6 (StepX.quiet (Step.st _ 0 false 0 2 1 1 0 1 (by cy) (by cy) (by cy) (by cy) (by cy))
    rfl rfl (by cy))
theorem w8 : ReachX C D true false W8 :=
  .step w7 (StepX.quiet (Step.al _ 0 1 5 (by cy) (by cy) (by cy) (by intro u; simp [C]; omega))
    (by cy) (by cy) (by cy))
theorem w9 : ReachX C D true false W9 :=
  .step w8 (StepX.quiet (Step.st _ 0 false 0 3 1 1 0 1 (by cy) (by cy) (by cy) (by cy) (by cy))
    rfl rfl (by cy))
theorem w10 : ReachX C D true false W10 :=
  .step w9 (StepX.quiet (Step.nul _ 0 false 1 (by cy) (by cy)) rfl rfl (by cy))
theorem w11 : ReachX C D true false W11 :=
  .step w10 (StepX.quiet (Step.h1 _ (by cy) ⟨lt1 (by cy), lt1 (by cy)⟩ (by cy)) rfl rfl (by cy))
theorem w12 : ReachX C D true false W12 := by
  refine .step w11 (StepX.push 0 false (fun x => x = 1) 1
    (Step.ck _ 0 (fun _ => False) (by cy) (by cy) (by cy) (by cy) (by cy) (by cy) (by cy)
      (lt1 (by cy))) (by cy) (by cy) ?_ ?_ ?_ (by cy))
  · intro c' hc'; cy; split <;> simp [upd, hc']
  · intro x
    cy
    constructor
    · rintro ⟨e, ⟨o, i, h⟩, -⟩
      by_cases h1 : i = 1 <;> by_cases h0 : i = 0 <;> simp_all
    · rintro rfl; exact ⟨0, ⟨1, 0, by simp⟩, by decide⟩
  · cy
    rw [if_pos ⟨1, 0, ⟨1, 0, by simp⟩, by decide⟩]; simp [upd]
theorem w13 : ReachX C D true false W13 := .step w12 (StepX.wr W12 0 false Q1 (by cy) (by cy))
theorem w14 : ReachX C D true false W14 :=
  .step w13 (StepX.bump W13 0 false { Q1 with w := true } (by cy) (by cy))
theorem w15 : ReachX C D true false W15 :=
  .step w14 (StepX.quiet (Step.h1c _ (by cy) ⟨lt1 (by cy), lt1 (by cy)⟩) rfl rfl (by cy))
theorem w16 : ReachX C D true false W16 :=
  .step w15 (StepX.quiet (Step.ld _ 0 false 0 0 1 1 1 1 (by cy) (by cy) (by cy) (by cy))
    (by cy) (by cy) (by cy))
theorem w17 : ReachX C D true false W17 :=
  .step w16 (StepX.push 0 false (fun x => x = 2) 1
    (Step.sl _ 0 false 1 0 1 (.ptr 1 1 1) 2 0 2 (by cy)) (by cy) (by cy)
    (fun c' hc' => by cy; simp [hc']) (sl_buf (by cy) (by cy) (by cy)) (by cy) (by cy))
theorem w18 : ReachX C D true false W18 :=
  .step w17 (StepX.quiet (Step.ld _ 0 true 0 1 2 1 1 1 (by cy) (by cy) (by cy) (by cy))
    (by cy) (by cy) (by cy))
theorem w19 : ReachX C D true false W19 :=
  .step w18 (StepX.push 0 true (fun x => x = 3) 1
    (Step.sl _ 0 true 1 1 2 (.ptr 1 1 1) 3 0 3 (by cy)) (by cy) (by cy)
    (fun c' hc' => by cy; simp [hc']) (sl_buf (by cy) (by cy) (by cy)) (by cy) (by cy))
theorem w20 : ReachX C D true false W20 := .step w19 (StepX.wr W19 0 true Q3 (by cy) (by cy))
theorem w21 : ReachX C D true false W21 :=
  .step w20 (StepX.bump W20 0 true { Q3 with w := true } (by cy) (by cy))
theorem w22 : ReachX C D true false W22 :=
  .step w21 (StepX.quiet (Step.hl _ 0 true 1 1 2 (.ptr 1 1 1) (.ptr 3 0 3) (.ptr 3 1 3) (by cy))
    rfl rfl (by cy))
theorem w23 : ReachX C D true false W23 :=
  .step w22 (StepX.quiet (Step.ld _ 0 true 0 2 3 1 1 1 (by cy) (by cy) (by cy) (by cy))
    (by cy) (by cy) (by cy))
theorem w24 : ReachX C D true false W24 :=
  .step w23 (StepX.push 0 true (fun x => x = 4) 1
    (Step.sl _ 0 true 1 2 3 (.ptr 1 1 1) 4 0 4 (by cy)) (by cy) (by cy)
    (fun c' hc' => by cy; simp [hc']) (sl_buf (by cy) (by cy) (by cy)) (by cy) (by cy))
theorem w25 : ReachX C D true false W25 := .step w24 (StepX.wr W24 0 true Q4 (by cy) (by cy))
theorem w26 : ReachX C D true false W26 :=
  .step w25 (StepX.bump W25 0 true { Q4 with w := true } (by cy) (by cy))
theorem w27 : ReachX C D true false W27 :=
  .step w26 (StepX.quiet (Step.hl _ 0 true 1 2 3 (.ptr 1 1 1) (.ptr 4 0 4) (.ptr 4 1 4) (by cy))
    rfl rfl (by cy))
theorem w28 : ReachX C D true false W28 := .step w27 (StepX.rS W27 (by cy) (by cy))
theorem w29 : ReachX C D true false W29 := .step w28 (StepX.wr W28 0 false Q2 (by cy) (by cy))
theorem w30 : ReachX C D true false W30 :=
  .step w29 (StepX.bump W29 0 false { Q2 with w := true } (by cy) (by cy))
theorem w31 : ReachX C D true false W31 :=
  .step w30 (StepX.quiet (Step.hl _ 0 false 1 0 1 (.ptr 1 1 1) (.ptr 2 0 2) (.ptr 2 1 2) (by cy))
    rfl rfl (by cy))
theorem w32 : ReachX C D true false W32 :=
  .step w31 (StepX.quiet (Step.ld _ 0 false 0 3 4 1 1 1 (by cy) (by cy) (by cy) (by cy))
    (by cy) (by cy) (by cy))
theorem w33 : ReachX C D true false W33 :=
  .step w32 (StepX.quiet (Step.st _ 0 true 0 3 5 1 1 1 (by cy) (by cy) (by cy) (by cy) (by cy))
    rfl rfl (by cy))
theorem w34 : ReachX C D true false W34 := .step w33 (StepX.fl W33 0 (by cy) (by cy))

/-- The drain sees `A` and `X` in the thread buffer, `Y1` and `Y2` in the handler buffer. -/
theorem vis33 (x : Nat) : W33.vis 0 x ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  constructor
  · rintro ⟨k, i, hi, hx⟩
    have : i = 0 ∨ i = 1 := by cases k <;> (cy at hi; omega)
    cases k <;> rcases this with rfl | rfl <;> (cy at hx; omega)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨false, 0, by cy, by cy⟩
    · exact ⟨false, 1, by cy, by cy⟩
    · exact ⟨true, 0, by cy, by cy⟩
    · exact ⟨true, 1, by cy, by cy⟩

theorem q34 (x : Nat) : W34.s.q x ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  rw [← vis33]; show W33.s.q x ∨ W33.vis 0 x ↔ W33.vis 0 x
  have : ¬ W33.s.q x := by cy
  simp [this]

theorem fld34 (f : Nat) : (W34.s.fld 1 f).good W34.s.ep = true := by
  rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ (f ≠ 0 ∧ f ≠ 1 ∧ f ≠ 2 ∧ f ≠ 3)) with
    rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3⟩
  · cy
  · cy
  · cy
  · cy
  · cy <;> simp [h0, h1, h2, h3]

theorem nul34 (y f : Nat) (hy : y ≠ 1) : W34.s.fld y f = .null := by cy <;> simp [hy]

theorem mark34 (y : Nat) : ¬ W34.s.mark y := by cy

theorem q35 (x : Nat) : W35.s.q x ↔ x = 2 ∨ x = 3 ∨ x = 4 := by
  show (trSt W34.s 1).q x ↔ _
  rw [trSt_q _ _ (mark34 1) fld34, q34]; omega
theorem mark35 (y : Nat) : W35.s.mark y ↔ y = 1 := by
  show (trSt W34.s 1).mark y ↔ _
  rw [trSt_mark]; simp [mark34]
theorem nul35 (y f : Nat) (hy : y ≠ 1) : W35.s.fld y f = .null := by
  show (trSt W34.s 1).fld y f = _
  rw [trSt_fld_ne _ _ hy]; exact nul34 y f hy

theorem q36 (x : Nat) : W36.s.q x ↔ x = 3 ∨ x = 4 := by
  show (trSt W35.s 2).q x ↔ _
  rw [trSt_q _ _ (by rw [mark35]; omega) (fun f => by rw [nul35 2 f (by omega)]; rfl), q35]
  omega
theorem mark36 (y : Nat) : W36.s.mark y ↔ y = 1 ∨ y = 2 := by
  show (trSt W35.s 2).mark y ↔ _
  rw [trSt_mark, mark35]
theorem nul36 (y f : Nat) (hy : y ≠ 1) (hy2 : y ≠ 2) : W36.s.fld y f = .null := by
  show (trSt W35.s 2).fld y f = _
  rw [trSt_fld_ne _ _ hy2]; exact nul35 y f hy

theorem q37 (x : Nat) : W37.s.q x ↔ x = 4 := by
  show (trSt W36.s 3).q x ↔ _
  rw [trSt_q _ _ (by rw [mark36]; omega) (fun f => by rw [nul36 3 f (by omega) (by omega)]; rfl),
    q36]
  omega
theorem mark37 (y : Nat) : W37.s.mark y ↔ y = 1 ∨ y = 2 ∨ y = 3 := by
  show (trSt W36.s 3).mark y ↔ _
  rw [trSt_mark, mark36]; omega
theorem nul37 (f : Nat) : W37.s.fld 4 f = .null := by
  show (trSt W36.s 3).fld 4 f = _
  rw [trSt_fld_ne _ _ (by omega)]; exact nul36 4 f (by omega) (by omega)

theorem q38 (x : Nat) : ¬ W38.s.q x := by
  show ¬ (trSt W37.s 4).q x
  rw [trSt_q _ _ (by rw [mark37]; omega) (fun f => by rw [nul37 f]; rfl), q37]; omega
theorem mark38 (y : Nat) : W38.s.mark y ↔ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by
  show (trSt W37.s 4).mark y ↔ _
  rw [trSt_mark, mark37]; omega

theorem ccnt38 : W38.s.ccnt = W34.s.ccnt := by
  show (trSt W37.s 4).ccnt = _
  rw [trSt_ccnt _ _ (by rw [mark37]; omega) (fun f => by rw [nul37 f]; rfl)]
  show (trSt W36.s 3).ccnt = _
  rw [trSt_ccnt _ _ (by rw [mark36]; omega)
    (fun f => by rw [nul36 3 f (by omega) (by omega)]; rfl)]
  show (trSt W35.s 2).ccnt = _
  rw [trSt_ccnt _ _ (by rw [mark35]; omega) (fun f => by rw [nul35 2 f (by omega)]; rfl)]
  show (trSt W34.s 1).ccnt = _
  rw [trSt_ccnt _ _ (mark34 1) fld34]

/-! Facts about `W34`, so that the later steps do not unfold the whole run. -/
theorem W34_ep : W34.s.ep = 1 := by cy
theorem W34_cp : W34.s.cp = .trace := by cy
theorem W34_rstage : W34.s.rstage = 1 := by cy
theorem W34_pf0 : W34.pf 0 false = none := by cy
theorem W34_pf1 : W34.pf 0 true = none := by cy
theorem W34_top (k : Bool) : W34.top 0 k = 0 := by cy
theorem W34_cn0 : W34.cn 0 false = 2 := by cy
theorem W34_cn1 : W34.cn 0 true = 0 := by cy
theorem W34_r0x : W34.r0x 0 = 3 := by cy
theorem W34_seen : W34.s.seen 0 = 1 := by cy
theorem W34_deep (i : Nat) : ¬ W34.s.deep 0 i := by cy
theorem W34_pc0 : W34.s.pc 0 false = .slow 1 3 4 (.ptr 1 1 1) (.ptr 5 0 5) := by cy
theorem W34_pc1 : W34.s.pc 0 true = .idle := by cy
theorem W34_cpu : W34.s.cpu 0 = 0 := by cy
theorem W34_rs (a : Nat) : W34.s.rs a = .untouched := by cy
theorem W34_young (r : Nat) : ¬ W34.s.young r := by cy
theorem W34_live5 : W34.s.live 5 := by cy
theorem W34_ccnt : W34.s.ccnt = 0 := by cy
theorem W34_rc0 : W34.s.rc0 = 0 := by cy
theorem W34_sc : W34.s.sc = none := by cy

syntax "cz" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| cz $[$loc]?) => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, SX.idle, SX.vis, SX.cnv, C, D, slSt, hlSt, chSt, isMark, colOf,
    Ref.good, obsFree, pushX, wrX, bumpX, rB5X, rE5X, Q5, W34_ep, W34_cp, W34_rstage, W34_pf0,
    W34_pf1, W34_top, W34_cn0, W34_cn1, W34_r0x, W34_seen, W34_deep, W34_pc0, W34_pc1, W34_cpu,
    W34_rs, W34_young, W34_live5, W34_ccnt, W34_rc0, W34_sc, W35, W36, W37, W38, W39, W40, W41, W42, W43, W44, W45, W46, W47] $[$loc]?)

theorem w35 : ReachX C D true false W35 :=
  .step w34 (StepX.quiet (Step.tr _ 1 (by cz) ((q34 1).2 (Or.inl rfl)) rfl (by cz))
    (by cz) (by cz) (by cz))
theorem w36 : ReachX C D true false W36 :=
  .step w35 (StepX.quiet (Step.tr _ 2 (by cz) ((q35 2).2 (Or.inl rfl)) rfl (by cz))
    (by cz) (by cz) (by cz))
theorem w37 : ReachX C D true false W37 :=
  .step w36 (StepX.quiet (Step.tr _ 3 (by cz) ((q36 3).2 (Or.inl rfl)) rfl (by cz))
    (by cz) (by cz) (by cz))
theorem w38 : ReachX C D true false W38 :=
  .step w37 (StepX.quiet (Step.tr _ 4 (by cz) ((q37 4).2 rfl) rfl (by cz))
    (by cz) (by cz) (by cz))
theorem w39 : ReachX C D true false W39 :=
  .step w38 (StepX.rB5 W38 0 rfl (by cz) (by cz) (by cz) (by cz) (by cz))
theorem w40 : ReachX C D true false W40 :=
  .step w39 (StepX.quiet (Step.rQ5 _ rfl (by cz) (lt1 (by cz)) (fun x => q38 x) (lt1 (by cz)))
    rfl rfl (by cz))
theorem w41 : ReachX C D true false W41 :=
  .step w40 (StepX.push 0 false (fun x => x = 5) 1
    (Step.sl _ 0 false 1 3 4 (.ptr 1 1 1) 5 0 5 (by cz)) (by cz) (by cz)
    (fun c' hc' => by cz; simp [hc']) (sl_buf (by cz) (by cz) (by cz)) (by cz) (by cz))
theorem w42 : ReachX C D true false W42 := .step w41 (StepX.wr W41 0 false Q5 (by cz) (by cz))
theorem w43 : ReachX C D true false W43 :=
  .step w42 (StepX.bump W42 0 false { Q5 with w := true } (by cz) (by cz))
theorem w44 : ReachX C D true false W44 :=
  .step w43 (StepX.quiet (Step.hl _ 0 false 1 3 4 (.ptr 1 1 1) (.ptr 5 0 5) (.ptr 5 1 5) (by cz))
    rfl rfl (by cz))
theorem w45 : ReachX C D true false W45 :=
  .step w44 (StepX.quiet (Step.rA5 _ 0 rfl (by cz) (by cz) (Or.inr ⟨by cz, by cz⟩))
    rfl rfl (by cz))
theorem w46 : ReachX C D true false W46 := by
  refine .step w45 (StepX.rE5 W45 rfl (by cz) (lt1 (by cz)) (lt1 ⟨by cz, by cz⟩) ?_ (by cz))
  have e : W45.s.ccnt = W38.s.ccnt := by
    simp only [W45, W44, W43, W42, W41, W40, W39, hlSt, bumpX, wrX, pushX, slSt, rB5X]
  have e2 : W45.s.rc0 = 0 := by cz
  rw [e, ccnt38, W34_ccnt, e2]
theorem w47 : ReachX C D true false W47 :=
  .step w46 (StepX.quiet (Step.ch _ (fun _ => False) (by cz) (by simp) (by simp)) rfl rfl (by cz))

theorem rchZ (S : SX) (hs : S.s.slot 0 4 = .ptr 5 1 5) (hr : S.s.rs 5 = .untouched) :
    Rch C S.s 5 := by
  have h := RchG.slot (C := C) (sl := S.s.slot) (cl' := S.s.cl) (pc' := S.s.pc) (q' := S.s.q)
    (bf := S.s.buf) (fl := S.s.fld) (rs' := S.s.rs) 0 4 5 1 5 (by simp [C]) hs
  simpa [fwdR, hr] using h

/-- **Lost count.** With one counter per CPU shared by a thread and its handler (separate
buffers, G1 and G2 kept), a reachable state ends marking while `Z` (address 5) sits in the
thread's buffer, never traced, reachable from the thread's slot, unmarked and not in a young
region: T2 is false. -/
theorem lost_count : ReachX C D true false W46 ∧ W46.s.cp = .ended ∧ W46.vis 0 5 ∧
    Rch C W46.s 5 ∧ ¬ W46.s.mark 5 ∧ ¬ W46.s.young (C.reg 5) := by
  refine ⟨w46, by cz, ⟨false, 0, by cz, by cz⟩, rchZ _ (by cz) (by cz), ?_, by cz⟩
  show ¬ W38.s.mark 5
  rw [mark38]; omega

/-- **Lost count, continued.** Choose frees the reachable object `Z`. -/
theorem lost_count_freed : ReachX C D true false W47 ∧ Rch C W47.s 5 ∧ ¬ W47.s.live 5 := by
  refine ⟨w47, rchZ _ (by cz) (by cz), ?_⟩
  have hm : ¬ W38.s.mark 5 := by rw [mark38]; omega
  show ¬ (W46.s.live 5 ∧ _)
  rintro ⟨-, h⟩
  apply h
  refine ⟨by cz, ?_⟩
  intro a ha
  have : a = 5 := ha
  subst this; exact hm

/-- T2 fails for the shared counter. -/
theorem T2_fails_shared_cnt : ¬ ∀ S, ReachX C D true false S →
    (S.s.cp = .ended ∨ S.s.cp = .chosen) → ∀ x, Rch C S.s x → S.s.mark x := by
  intro h
  obtain ⟨hr, hc, -, hz, hm, -⟩ := lost_count
  exact hm (h _ hr (Or.inl hc) 5 hz)

end

end CexX
end Binman
