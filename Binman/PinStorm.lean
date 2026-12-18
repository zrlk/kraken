import Binman.PinSrc
import Binman.Witness

/-!
# Variant (a) has no bound on pins after the H3 handshake

`load_pins`: in a relocation epoch, a thread that loads a stale reference to an untouched
object of the evacuation set pins it, whatever the phase (so also after `cp = copy`): one pin
per object loaded, and pins stay until the next choose. `PinStorm.storm`: a concrete run of the
fixed design (F4, F5) in which one thread, after the H3 handshake completes, loads the three
objects of the evacuation set through one object and pins all three; nothing is moved.
-/

namespace Binman

open Classical

section
variable {C : Cfg} {D : Design}

/-- A load of a stale reference to an untouched object of the evacuation set, in a relocation
epoch, pins it (two steps: the load and its slow path); no other header changes. -/
theorem load_pins {s : St} {t i f j a e o x e' o' : Nat} (hc : s.ctxOK C t false)
    (hi : ¬ s.deep t i) (hj : ¬ s.deep t j) (hs : s.slot t i = .ptr a e o)
    (hf : s.fld a f = .ptr x e' o') (hbad : (Ref.ptr x e' o').good (s.seen t) = false)
    (hnm : ¬ isMark s.ep) (hev : s.ev (C.reg x)) (hu : s.rs x = .untouched) :
    ∃ s1 s2, Step C D s { mu := fun y => y = a } s1 ∧ Step C D s1 { hd := fun y => y = x } s2 ∧
      s2.rs x = .pinned ∧ (∀ y, y ≠ x → s2.rs y = s.rs y) ∧ s2.cp = s.cp := by
  have h1 := Step.ld (D := D) s t false i f j a e o hc hi hj hs
  rw [hs] at h1
  have hpc : (ldSt s t false a f j (.ptr a e o)).pc t false = .slow a f j (.ptr a e o) (.ptr x e' o') := by
    simp only [ldSt, hf, hbad]; simp
  have h2 := Step.sl (C := C) (D := D) _ t false a f j _ x e' o' hpc
  refine ⟨_, _, h1, h2, ?_, ?_, ?_⟩
  · simp only [slSt, ldSt, hf, hbad]; simp [hnm, hev, hu]
  · intro y hy
    simp only [slSt, ldSt, hf, hbad]; simp [hnm, hev, hu, upd, hy]
  · simp only [slSt, ldSt, hf, hbad]; simp

end

namespace PinStorm

open Witness

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

-- before the first cycle: objects 1, 3, 4 and P = 2 with P.f0 = 1, P.f1 = 3, P.f2 = 4
def p1 : St := alSt C D init 0 1 1
def p2 : St := alSt C D p1 0 2 3
def p3 : St := alSt C D p2 0 3 4
def p4 : St := alSt C D p3 0 0 2
def p5 : St := { p4 with fld := upd p4.fld 2 (upd (p4.fld 2) 0 (p4.slot 0 1)) }
def p6 : St := { p5 with fld := upd p5.fld 2 (upd (p5.fld 2) 1 (p5.slot 0 2)) }
def p7 : St := { p6 with fld := upd p6.fld 2 (upd (p6.fld 2) 2 (p6.slot 0 3)) }
def p8 : St := { p7 with slot := upd p7.slot 0 (upd (p7.slot 0) 1 .null) }
def p9 : St := { p8 with slot := upd p8.slot 0 (upd (p8.slot 0) 2 .null) }
def p10 : St := { p9 with slot := upd p9.slot 0 (upd (p9.slot 0) 3 .null) }
-- cycle 1: marking
def p11 : St := { p10 with ep := p10.ep + 1, cp := .h1wait, mark := fun _ => False,
                           young := fun _ => False, rstage := 0 }
def p12 : St := ckSt C p11 0 (fun _ => False)
def p13 : St := { p12 with cp := .trace }
def p14 : St := { p13 with q := fun x => p13.q x ∨ p13.buf 0 x,
                           buf := upd p13.buf 0 (fun _ => False) }
def p15 : St := trSt p14 2
def p16 : St := trSt p15 1
def p17 : St := trSt p16 3
def p18 : St := trSt p17 4
def p19 : St := { p18 with rstage := 1, r0 := p18.cnt, rc0 := p18.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def p20 : St := { p19 with rbuf := upd p19.rbuf 0 True }
def p21 : St := { p20 with rstage := 2 }
def p22 : St := { p21 with rack := upd p21.rack 0 True }
def p23 : St := { p22 with cp := .ended, rstage := 0 }
-- cycle 1: choose {1, 3, 4}, H3, copy phase
def p24 : St := chSt C p23 (fun r => r = 1 ∨ r = 3 ∨ r = 4)
def p25 : St := { p24 with ep := p24.ep + 1, cp := .h3wait, q := fun _ => False,
                           buf := fun _ _ => False }
def p26 : St := ckSt C p25 0 (fun _ => False)
def p27 : St := { p26 with cp := .copy }
-- the storm: load P.f0, P.f1, P.f2
def p28 : St := ldSt p27 0 false 2 0 1 (p27.slot 0 0)
def p29 : St := slSt C p28 0 false 2 0 1 (.ptr 2 2 4) 1 1 1
def p30 : St := hlSt p29 0 false 2 0 1 (.ptr 1 1 1) (.ptr 1 2 1)
def p31 : St := ldSt p30 0 false 2 1 2 (p30.slot 0 0)
def p32 : St := slSt C p31 0 false 2 1 2 (.ptr 2 2 4) 3 1 2
def p33 : St := hlSt p32 0 false 2 1 2 (.ptr 3 1 2) (.ptr 3 2 2)
def p34 : St := ldSt p33 0 false 2 2 3 (p33.slot 0 0)
def p35 : St := slSt C p34 0 false 2 2 3 (.ptr 2 2 4) 4 1 3
def p36 : St := hlSt p35 0 false 2 2 3 (.ptr 4 1 3) (.ptr 4 2 3)

theorem ite_app {α β : Sort _} {P : Prop} [Decidable P] {f g : α → β} {a : α} :
    (if P then f else g) a = if P then f a else g a := by by_cases h : P <;> simp [h]

macro "px" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
  fwdR_eq, fwdOf_moved, fwdOf_untouched, fwdOf_pinned, fwdOf_ite, healR_null, healR_ptr', upd,
  init, C, D, alSt, ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, trSt, chSt, pinSet,
  pushSet, isMark, colOf, good_null, good_ptr, healR_ite, good_ite, ite_eq', upd_upd_same,
  upd_upd_swap, ite_app, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18,
  p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36])

macro "py" : tactic => `(tactic| (px <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

macro "qx" o:term:max f:term:max : tactic => `(tactic| (px <;> first
  | exact ⟨0, $o, $f, by decide⟩ | exact .inl ⟨0, $o, $f, by decide⟩ | exact .inr ⟨0, $o, $f, by decide⟩
  | exact ⟨0, $o, .inr ⟨$f, by decide⟩⟩ | exact ⟨0, $o, .inl ⟨rfl, rfl⟩⟩
  | exact .inr ⟨0, $o, .inl ⟨rfl, rfl⟩⟩
  | exact .inl (.inl ⟨0, $o, $f, by decide⟩) | exact .inl (.inr ⟨0, $o, $f, by decide⟩)
  | exact .inr (.inl ⟨0, $o, $f, by decide⟩) | exact .inr (.inr ⟨0, $o, $f, by decide⟩)
  | exact ⟨0, ⟨$o, $f, by decide⟩, by decide⟩ | exact .inl ⟨0, ⟨$o, $f, by decide⟩, by decide⟩
  | exact .inr ⟨0, ⟨$o, $f, by decide⟩, by decide⟩
  | exact .inl (.inl ⟨0, ⟨$o, $f, by decide⟩, by decide⟩)
  | exact .inl (.inr ⟨0, ⟨$o, $f, by decide⟩, by decide⟩)
  | exact .inr (.inl ⟨0, ⟨$o, $f, by decide⟩, by decide⟩)
  | exact .inr (.inr ⟨0, ⟨$o, $f, by decide⟩, by decide⟩)))

theorem nt {u : Nat} (h : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) : ∀ v, C.tid v ≠ u := by
  intro v; simp [C]; omega

theorem r1 : Reach C D p1 := .step .init (Step.al init 0 1 1 (by px) (by px) (by px) (nt (by omega)))
theorem r2 : Reach C D p2 := .step r1 (Step.al p1 0 2 3 (by px) (by px) (by px) (nt (by omega)))
theorem r3 : Reach C D p3 := .step r2 (Step.al p2 0 3 4 (by px) (by px) (by px) (nt (by omega)))
theorem r4 : Reach C D p4 := .step r3 (Step.al p3 0 0 2 (by px) (by px) (by px) (nt (by omega)))
theorem r5 : Reach C D p5 :=
  .step r4 (Step.st p4 0 false 0 0 1 2 0 4 (by px) (by px) (by px) (by px) (by px))
theorem r6 : Reach C D p6 :=
  .step r5 (Step.st p5 0 false 0 1 2 2 0 4 (by px) (by px) (by px) (by px) (by px))
theorem r7 : Reach C D p7 :=
  .step r6 (Step.st p6 0 false 0 2 3 2 0 4 (by px) (by px) (by px) (by px) (by px))
theorem r8 : Reach C D p8 := .step r7 (Step.nul p7 0 false 1 (by px) (by px))
theorem r9 : Reach C D p9 := .step r8 (Step.nul p8 0 false 2 (by px) (by px))
theorem r10 : Reach C D p10 := .step r9 (Step.nul p9 0 false 3 (by px) (by px))
theorem r11 : Reach C D p11 :=
  .step r10 (Step.h1 p10 (by px) ⟨lt1 (by px), lt1 (by px)⟩ (by px))
theorem r12 : Reach C D p12 :=
  .step r11 (Step.ck p11 0 (fun _ => False) (by px) (by px) (by px) (by px) (by px) (by px)
    (by px) (lt1 (by px)))
theorem r13 : Reach C D p13 := .step r12 (Step.h1c p12 (by px) ⟨lt1 (by px), lt1 (by px)⟩)
theorem r14 : Reach C D p14 := .step r13 (Step.fl p13 0 (by px))
theorem r15 : Reach C D p15 := .step r14 (Step.tr p14 2 (by px) (by qx 4 0) rfl (by px))
theorem r16 : Reach C D p16 := .step r15 (Step.tr p15 1 (by px) (by qx 1 0) rfl (by px))
theorem r17 : Reach C D p17 := .step r16 (Step.tr p16 3 (by px) (by qx 2 1) rfl (by px))
theorem r18 : Reach C D p18 := .step r17 (Step.tr p17 4 (by px) (by qx 3 2) rfl (by px))
theorem r19 : Reach C D p19 := .step r18 (Step.rS p18 (by px) (by px))
theorem r20 : Reach C D p20 := .step r19 (Step.rB5 p19 0 (by px) (by px) (by px) (by py))
theorem q20 : ∀ x, ¬ p20.q x := by
  intro x
  py
theorem r21 : Reach C D p21 :=
  .step r20 (Step.rQ5 p20 (by px) (by px) (lt1 (by px)) q20 (lt1 (by px)))
theorem r22 : Reach C D p22 := .step r21 (Step.rA5 p21 0 (by px) (by px) (by px) (by px))
theorem r23 : Reach C D p23 :=
  .step r22 (Step.rE5 p22 (by px) (by px) (lt1 (by px)) (lt1 (by px)) (by px) (by px))
theorem r24 : Reach C D p24 := .step r23 (Step.ch p23 (fun r => r = 1 ∨ r = 3 ∨ r = 4) (by px)
  (by py) (by intro r hr u; simp [C]; omega))
theorem r25 : Reach C D p25 := .step r24 (Step.h3 p24 (by px) ⟨lt1 (by px), lt1 (by px)⟩)
theorem r26 : Reach C D p26 :=
  .step r25 (Step.ck p25 0 (fun _ => False) (by px) (by px) (by px) (by px) (by px) (by px)
    (by px) (lt1 (by px)))
theorem r27 : Reach C D p27 := .step r26 (Step.h3c p26 (by px) ⟨lt1 (by px), lt1 (by px)⟩)
theorem r28 : Reach C D p28 :=
  .step r27 (Step.ld p27 0 false 0 0 1 2 2 4 (by px) (by px) (by px) (by py))
theorem r29 : Reach C D p29 := .step r28 (Step.sl p28 0 false 2 0 1 (.ptr 2 2 4) 1 1 1 (by py))
theorem r30 : Reach C D p30 :=
  .step r29 (Step.hl p29 0 false 2 0 1 (.ptr 2 2 4) (.ptr 1 1 1) (.ptr 1 2 1) (by py))
theorem r31 : Reach C D p31 :=
  .step r30 (Step.ld p30 0 false 0 1 2 2 2 4 (by px) (by px) (by px) (by py))
theorem r32 : Reach C D p32 := .step r31 (Step.sl p31 0 false 2 1 2 (.ptr 2 2 4) 3 1 2 (by py))
theorem r33 : Reach C D p33 :=
  .step r32 (Step.hl p32 0 false 2 1 2 (.ptr 2 2 4) (.ptr 3 1 2) (.ptr 3 2 2) (by py))
theorem r34 : Reach C D p34 :=
  .step r33 (Step.ld p33 0 false 0 2 3 2 2 4 (by px) (by px) (by px) (by py))
theorem r35 : Reach C D p35 := .step r34 (Step.sl p34 0 false 2 2 3 (.ptr 2 2 4) 4 1 3 (by py))
theorem r36 : Reach C D p36 :=
  .step r35 (Step.hl p35 0 false 2 2 3 (.ptr 2 2 4) (.ptr 4 1 3) (.ptr 4 2 3) (by py))

/-- **Pin storm** (variant (a), F4 and F5). After the H3 handshake completes (`cp = copy`) and
before anything is copied, one thread loads the three objects of the evacuation set through P;
each load pins its object. All three regions are held for the cycle. -/
theorem storm :
    Reach C D p27 ∧ p27.cp = .copy ∧ p27.ev 1 ∧ p27.ev 3 ∧ p27.ev 4 ∧
    p27.rs 1 = .untouched ∧ p27.rs 3 = .untouched ∧ p27.rs 4 = .untouched ∧
    Reach C D p36 ∧ p36.cp = .copy ∧
    p36.rs 1 = .pinned ∧ p36.rs 3 = .pinned ∧ p36.rs 4 = .pinned :=
  ⟨r27, by px, by px, by px, by px, by py, by py, by py, r36, by px, by py, by py, by py⟩

end

end PinStorm
end Binman
