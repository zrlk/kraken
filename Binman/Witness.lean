import Binman.Theorems

/-!
# Non-vacuity: the fixed design runs two full cycles with relocation

Design: F4 and F5 on (the design the theorems are about). One thread, one CPU, each address its
own region. O = address 1, P = address 2 (P.f0 = P.f1 = O), copy target 3.

Cycle 1 marks P and O, chooses region 1 for evacuation, copies O to 3 and installs the
forwarding entry. The thread then loads P.f0 (a stale reference to address 1): the slow path
finds the forwarding entry, the heal stores the address of the copy, and the thread reads
through the copy. Cycle 2 marks: tracing P heals the other stale reference P.f1 through the
forwarding entry; nothing reaches address 1; choose frees region 1.

Second witness (same cycle-1 prefix up to the copy): the thread loads P.f0 between the copy and
the install; the slow path pins O; the install loses and discards the copy.
-/

namespace Binman
namespace Witness

open Classical

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

-- before the first cycle
def w1 : St := alSt C D init 0 1 1
def w2 : St := alSt C D w1 0 0 2
def w3 : St := { w2 with fld := upd w2.fld 2 (upd (w2.fld 2) 0 (w2.slot 0 1)) }
def w4 : St := { w3 with fld := upd w3.fld 2 (upd (w3.fld 2) 1 (w3.slot 0 1)) }
def w5 : St := { w4 with slot := upd w4.slot 0 (upd (w4.slot 0) 1 .null) }
-- cycle 1: marking
def w6 : St := { w5 with ep := w5.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def w7 : St := ckSt C w6 0 (fun _ => False)
def w8 : St := { w7 with cp := .trace }
def w9 : St := { w8 with q := fun x => w8.q x ∨ w8.buf 0 x, buf := upd w8.buf 0 (fun _ => False) }
def w10 : St := trSt w9 2
def w11 : St := trSt w10 1
def w12 : St := { w11 with rstage := 1, r0 := w11.cnt, rc0 := w11.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def w13 : St := { w12 with rbuf := upd w12.rbuf 0 True }
def w14 : St := { w13 with rstage := 2 }
def w15 : St := { w14 with rack := upd w14.rack 0 True }
def w16 : St := { w15 with cp := .ended, rstage := 0 }
-- cycle 1: relocation
def w17 : St := chSt C w16 (fun r => r = 1)
def w18 : St := { w17 with ep := w17.ep + 1, cp := .h3wait, q := fun _ => False,
                           buf := fun _ _ => False }
def w19 : St := ckSt C w18 0 (fun _ => False)
def w20 : St := { w19 with cp := .copy }
def w21 : St := { w20 with live := upd w20.live 3 True, fld := upd w20.fld 3 (w20.fld 1),
                           oid := upd w20.oid 3 (w20.oid 1), mark := upd w20.mark 3 True,
                           cop := upd w20.cop 1 (some 3) }
-- witness A: the install wins
def a22 : St := { w21 with rs := upd w21.rs 1 (.moved 3), cop := upd w21.cop 1 none }
def a23 : St := ldSt a22 0 false 2 0 1 (a22.slot 0 0)
def a24 : St := slSt C a23 0 false 2 0 1 (.ptr 2 2 2) 1 1 1
def a25 : St := hlSt a24 0 false 2 0 1 (.ptr 1 1 1) (.ptr 3 2 1)
def a26 : St := ldSt a25 0 false 3 0 2 (a25.slot 0 1)
def a27 : St := { a26 with cp := .done }
-- cycle 2
def a28 : St := { a27 with ep := a27.ep + 1, cp := .h1wait, mark := fun _ => False,
                           young := fun _ => False, rstage := 0 }
def a29 : St := ckSt C a28 0 (fun _ => False)
def a30 : St := { a29 with cp := .trace }
def a31 : St := { a30 with q := fun x => a30.q x ∨ a30.buf 0 x, buf := upd a30.buf 0 (fun _ => False) }
def a32 : St := trSt a31 2
def a33 : St := trSt a32 3
def a34 : St := { a33 with rstage := 1, r0 := a33.cnt, rc0 := a33.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def a35 : St := { a34 with rbuf := upd a34.rbuf 0 True }
def a36 : St := { a35 with rstage := 2 }
def a37 : St := { a36 with rack := upd a36.rack 0 True }
def a38 : St := { a37 with cp := .ended, rstage := 0 }
def a39 : St := chSt C a38 (fun _ => False)
-- witness B: a mutator pins between copy and install
def b22 : St := ldSt w21 0 false 2 0 1 (w21.slot 0 0)
def b23 : St := slSt C b22 0 false 2 0 1 (.ptr 2 2 2) 1 1 1
def b24 : St := hlSt b23 0 false 2 0 1 (.ptr 1 1 1) (.ptr 1 2 1)
def b25 : St := { b24 with live := upd b24.live 3 False, cop := upd b24.cop 1 none }

theorem ite_eq' {α : Sort _} {P : Prop} [Decidable P] {a b c : α} :
    ((if P then a else b) = c) ↔ (P ∧ a = c) ∨ (¬ P ∧ b = c) := by
  by_cases h : P <;> simp [h]

theorem healR_ite {s : St} {P : Prop} [Decidable P] {a b : Ref} :
    s.healR (if P then a else b) = if P then s.healR a else s.healR b := by
  by_cases h : P <;> simp [h]

theorem good_ite {m : Nat} {P : Prop} [Decidable P] {a b : Ref} :
    (if P then a else b).good m = if P then a.good m else b.good m := by
  by_cases h : P <;> simp [h]

theorem healR_null {s : St} : s.healR .null = .null := rfl
theorem healR_ptr' {s : St} {a e o : Nat} : s.healR (.ptr a e o) = .ptr (s.fwdA a) s.ep o := rfl
theorem good_null {m : Nat} : Ref.null.good m = true := rfl
theorem good_ptr {m a e o : Nat} : (Ref.ptr a e o).good m = (colOf e == colOf m) := rfl

theorem upd_upd_same {α β : Sort _} [DecidableEq α] {f : α → β} {a : α} {v w : β} :
    upd (upd f a v) a w = upd f a w := by
  funext x; unfold upd; by_cases h : x = a <;> simp [h]

theorem upd_upd_swap {α β : Sort _} [DecidableEq α] {f : α → β} {a b : α} {v w u : β}
    (h : a ≠ b) : upd (upd (upd f a v) b w) a u = upd (upd f a u) b w := by
  funext x; unfold upd; by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp_all

/-- The forwarding lookup on one header value. -/
def fwdOf : RS → Nat → Nat
  | .moved b, _ => b
  | _, a => a

theorem fwdR_eq {rs : Nat → RS} {a : Nat} : fwdR rs a = fwdOf (rs a) a := by
  unfold fwdR fwdOf; cases rs a <;> rfl

theorem fwdOf_moved {a b : Nat} : fwdOf (.moved b) a = b := rfl
theorem fwdOf_untouched {a : Nat} : fwdOf .untouched a = a := rfl
theorem fwdOf_pinned {a : Nat} : fwdOf .pinned a = a := rfl
theorem fwdOf_ite {P : Prop} [Decidable P] {x y : RS} {a : Nat} :
    fwdOf (if P then x else y) a = if P then fwdOf x a else fwdOf y a := by
  by_cases h : P <;> simp [h]

theorem lt1 {P : Nat → Prop} (h0 : P 0) : ∀ u, u < 1 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0

macro "cx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR_eq, fwdOf_moved, fwdOf_untouched, fwdOf_pinned, fwdOf_ite,
  healR_null, healR_ptr', upd, init, C, D, alSt, ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, trSt,
  chSt, pinSet, pushSet, isMark, colOf, good_null, good_ptr, healR_ite, good_ite, ite_eq', upd_upd_same, upd_upd_swap, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10,
  w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, a22, a23, a24, a25, a26, a27, a28,
  a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, b22, b23, b24, b25])

macro "cy" : tactic => `(tactic| (cx <;> (repeat' (first | apply And.intro | intro)) <;> (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : Reach C D w1 := .step .init (Step.al init 0 1 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
theorem r2 : Reach C D w2 := .step r1 (Step.al w1 0 0 2 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
theorem r3 : Reach C D w3 :=
  .step r2 (Step.st w2 0 false 0 0 1 2 0 2 (by cx) (by cx) (by cx) (by cx) (by cx))
theorem r4 : Reach C D w4 :=
  .step r3 (Step.st w3 0 false 0 1 1 2 0 2 (by cx) (by cx) (by cx) (by cx) (by cx))
theorem r5 : Reach C D w5 := .step r4 (Step.nul w4 0 false 1 (by cx) (by cx))
theorem r6 : Reach C D w6 :=
  .step r5 (Step.h1 w5 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩ (by cx))
theorem r7 : Reach C D w7 :=
  .step r6 (Step.ck w6 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt1 (by cx)))
theorem r8 : Reach C D w8 := .step r7 (Step.h1c w7 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩)
theorem r9 : Reach C D w9 := .step r8 (Step.fl w8 0 (by cx))
theorem r10 : Reach C D w10 := .step r9 (Step.tr w9 2 (by cx) (by cx) rfl (by cx))
theorem r11 : Reach C D w11 := .step r10 (Step.tr w10 1 (by cx) (by cx; exact ⟨0, 1, .inl ⟨rfl, rfl⟩⟩) rfl (by cx))
theorem r12 : Reach C D w12 := .step r11 (Step.rS w11 (by cx) (by cx))
theorem r13 : Reach C D w13 := .step r12 (Step.rB5 w12 0 (by cx) (by cx) (by cx) (by cx))
theorem q13 : ∀ x, ¬ w13.q x := by
  intro x
  cy
theorem r14 : Reach C D w14 :=
  .step r13 (Step.rQ5 w13 (by cx) (by cx) (lt1 (by cx)) q13 (lt1 (by cx)))
theorem r15 : Reach C D w15 := .step r14 (Step.rA5 w14 0 (by cx) (by cx) (by cx) (by cx))
theorem r16 : Reach C D w16 :=
  .step r15 (Step.rE5 w15 (by cx) (by cx) (lt1 (by cx)) (lt1 (by cx)) (by cx) (by cx))
theorem r17 : Reach C D w17 := .step r16 (Step.ch w16 (fun r => r = 1) (by cx) (by cx)
  (by intro r hr u; subst hr; simp [C]; omega))
theorem r18 : Reach C D w18 := .step r17 (Step.h3 w17 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩)
theorem r19 : Reach C D w19 :=
  .step r18 (Step.ck w18 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt1 (by cx)))
theorem r20 : Reach C D w20 := .step r19 (Step.h3c w19 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩)
theorem r21 : Reach C D w21 :=
  .step r20 (Step.cpy w20 1 3 (by cx) (by cx) (by cx) (by cy) (by cx) (by cx)
    (by intro u; simp [C]; omega))

-- witness A
theorem hrs21 : w21.rs 1 = .untouched := by cy
theorem ra22 : Reach C D a22 := by
  have h := Step.ins (C := C) (D := D) w21 1 3 (by cx)
  rw [ite_eq_left hrs21] at h
  exact .step r21 h
theorem ra23 : Reach C D a23 :=
  .step ra22 (Step.ld a22 0 false 0 0 1 2 2 2 (by cx) (by cx) (by cx) (by cx))
theorem ra24 : Reach C D a24 := .step ra23 (Step.sl a23 0 false 2 0 1 (.ptr 2 2 2) 1 1 1 (by cx))
theorem ra25 : Reach C D a25 :=
  .step ra24 (Step.hl a24 0 false 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) (.ptr 3 2 1) (by cx))
theorem ra26 : Reach C D a26 :=
  .step ra25 (Step.ld a25 0 false 1 0 2 3 2 1 (by cx) (by cx) (by cx) (by cx))
theorem ra27 : Reach C D a27 := .step ra26 (Step.rd a26 (by cx) (by cy) (by cy))
theorem ra28 : Reach C D a28 :=
  .step ra27 (Step.h1 a27 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩ (by cy))
theorem ra29 : Reach C D a29 :=
  .step ra28 (Step.ck a28 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt1 (by cx)))
theorem ra30 : Reach C D a30 := .step ra29 (Step.h1c a29 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩)
theorem ra31 : Reach C D a31 := .step ra30 (Step.fl a30 0 (by cx))
theorem ra32 : Reach C D a32 := .step ra31 (Step.tr a31 2 (by cx) (by cx; exact ⟨2, ⟨2, ⟨2, 0, by decide⟩, by decide⟩, by decide⟩) rfl (by cx))
theorem ra33 : Reach C D a33 := .step ra32 (Step.tr a32 3 (by cx) (by cx; exact .inl ⟨3, ⟨2, ⟨1, 1, by decide⟩, by decide⟩, by decide⟩) rfl (by cx))
theorem ra34 : Reach C D a34 := .step ra33 (Step.rS a33 (by cx) (by cx))
theorem ra35 : Reach C D a35 := .step ra34 (Step.rB5 a34 0 (by cx) (by cx) (by cx) (by cx))
theorem qa35 : ∀ x, ¬ a35.q x := by
  intro x
  cy
theorem ra36 : Reach C D a36 :=
  .step ra35 (Step.rQ5 a35 (by cx) (by cx) (lt1 (by cx)) qa35 (lt1 (by cx)))
theorem ra37 : Reach C D a37 := .step ra36 (Step.rA5 a36 0 (by cx) (by cx) (by cx) (by cx))
theorem ra38 : Reach C D a38 :=
  .step ra37 (Step.rE5 a37 (by cx) (by cx) (lt1 (by cx)) (lt1 (by cx)) (by cx) (by cx))
theorem ra39 : Reach C D a39 := .step ra38 (Step.ch a38 (fun _ => False) (by cx) (by cx) (by simp))
-- witness B
theorem rb22 : Reach C D b22 :=
  .step r21 (Step.ld w21 0 false 0 0 1 2 2 2 (by cx) (by cx) (by cx) (by cx))
theorem rb23 : Reach C D b23 := .step rb22 (Step.sl b22 0 false 2 0 1 (.ptr 2 2 2) 1 1 1 (by cx))
theorem rb24 : Reach C D b24 :=
  .step rb23 (Step.hl b23 0 false 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) (.ptr 1 2 1) (by cx))
theorem hrs24 : b24.rs 1 = .pinned := by cy
theorem rb25 : Reach C D b25 := by
  have h := Step.ins (C := C) (D := D) b24 1 3 (by cx)
  rw [ite_eq_right (by rw [hrs24]; simp)] at h
  exact .step rb24 h

/-- **Witness A** (F4 and F5 on). Two full cycles: in cycle 1 object 1 is copied to 3 and the
forwarding entry installed; the thread then loads a stale reference to 1, heals it to 3, and
reads through the copy; in cycle 2 tracing P heals the other stale reference P.f1 through the
forwarding entry; cycle 2's choose frees the old address 1. -/
theorem witnessA :
    -- cycle 1: the copy is installed
    Reach C D a22 ∧ a22.rs 1 = .moved 3 ∧
    -- the thread heals its stale reference to the copy and then uses the copy
    Step C D a24 { mu := fun y => y = 2 } a25 ∧ a25.slot 0 1 = .ptr 3 2 1 ∧
    Step C D a25 { mu := fun y => y = 3 } a26 ∧
    -- cycle 2: tracing heals a stale field through the header of the old address
    a31.ep = 3 ∧ a31.fld 2 1 = .ptr 1 1 1 ∧ a31.rs 1 = .moved 3 ∧
    Step C D a31 { co := fun y => y = 2, hd := fun y => (¬ a31.mark 2 ∧ ∃ f a e o,
        a31.fld 2 f = .ptr a e o ∧ (a31.fld 2 f).good a31.ep = false ∧ y = a) } a32 ∧
    a32.fld 2 1 = .ptr 3 3 1 ∧
    -- cycle 2's choose frees the old address
    Reach C D a39 ∧ a39.cp = .chosen ∧ a38.live 1 ∧ ¬ a39.live 1 ∧ a39.live 3 ∧ a39.live 2 := by
  refine ⟨ra22, by cx, ?_, by cx, ?_, by cx, by cx, by cx, ?_, by cx, ra39, by cx, by cx, by cx,
    by cx, by cx⟩
  · exact Step.hl a24 0 false 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) (.ptr 3 2 1) (by cx)
  · exact Step.ld a25 0 false 1 0 2 3 2 1 (by cx) (by cx) (by cx) (by cx)
  · exact Step.tr a31 2 (by cx) (by cx; exact ⟨2, ⟨2, ⟨2, 0, by decide⟩, by decide⟩, by decide⟩) rfl (by cx)

/-- **Witness B** (F4 and F5 on). Between the collector's copy of 1 and its install, the thread
loads a stale reference to 1; its slow path pins 1; the install loses and discards the copy 3;
the thread keeps using the original. -/
theorem witnessB :
    Reach C D w21 ∧ w21.cop 1 = some 3 ∧ w21.rs 1 = .untouched ∧
    Reach C D b23 ∧ b23.rs 1 = .pinned ∧
    Reach C D b25 ∧ b25.rs 1 = .pinned ∧ b25.cop 1 = none ∧ ¬ b25.live 3 ∧ b25.live 1 ∧
    b25.slot 0 1 = .ptr 1 2 1 ∧ b25.fld 2 0 = .ptr 1 2 1 :=
  ⟨r21, by cx, hrs21, rb23, by cy, rb25, hrs24, by cx, by cx, by cx, by cx, by cx⟩

end

end Witness
end Binman
