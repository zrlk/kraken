import Binman.DevThm

/-!
# Non-vacuity witnesses for the device-buffer model (the sweep checks the stamp)

One thread, one CPU, one device buffer at address 1, lend-table entry 0.

* `witnessLend`: create, lend, a device write, take back: the thread holds the buffer again,
  with the device's value in it.
* `witnessSweep`: create, drop the reference, one full marking (H1, the thread's checkpoint,
  the final round with fix F5), choose: the record's region is freed and the sweep then frees the
  buffer's pages.
-/

namespace Binman.DevWitness

open Binman Classical

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 1, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }
def X : DCfg C := { dev := fun a => a = 1, lt := fun k => k = 0, alone := fun _ _ _ h => h,
                    stamp := true }

theorem frame_eq {h h' : St} (hl : h'.live = h.live) (he : h'.ev = h.ev) (hc : h'.cl = h.cl)
    (hf : h'.fld = h.fld) (hev : ∀ a, ¬ h.ev a) : Frame C X h h' :=
  ⟨fun _ _ x => by rw [hl] at x; exact x, fun a _ => by rw [he]; exact hev _,
   fun c k _ => .inl (by rw [hc]), fun a _ => by rw [hf]⟩

/-- Create buffer 1 into slot 0 of thread 0. -/
def w1 : DSt :=
  { dinit with h := alSt C D dinit.h 0 0 1, dlive := upd dinit.dlive 1 True,
               lent := upd dinit.lent 1 none, last := upd dinit.last 1 (cyc dinit.h.ep),
               dat := upd dinit.dat 1 (fun _ => 0) }

theorem ctx0 (s : DSt) (hs : s.h.parked = init.parked) (hc : s.h.cpu = init.cpu)
    (hseen : s.h.seen = s.h.cseen) (hpc : s.h.pc = init.pc) :
    s.h.ctxOK C 0 false := by
  simp [St.ctxOK, St.runs, hs, hc, hseen, hpc, init, C]

theorem r1 : DReach C D X w1 :=
  DReach.step DReach.init (DStep.dnew dinit 0 0 1 (ctx0 dinit rfl rfl rfl rfl)
    (by simp [dinit, init]) (by simp [St.avail, dinit, init]) rfl (fun h => h) (fun u => by simp [C]; omega))

theorem w1_slot : w1.h.slot 0 0 = .ptr 1 0 1 := by simp [w1, alSt, upd, dinit, init]

/-! ## Lend, device write, take back -/

def w2 : DSt :=
  { w1 with h := rbH C w1.h 0 0 0, lent := upd w1.lent 1 (some (w1.h.cpu 0, 0)),
            last := upd w1.last 1 (cyc w1.h.ep),
            tok := upd w1.tok 0 (upd (w1.tok 0) 0 (some (w1.h.cpu 0, 0))) }

theorem r2 : DReach C D X w2 :=
  DReach.step r1 (DStep.lend w1 0 0 0 0 1 0 1 (ctx0 w1 rfl rfl rfl rfl)
    (by simp [w1, alSt, dinit, init]) rfl w1_slot rfl (by simp [w1, alSt, dinit, init])
    (by simp [w1, upd, dinit]))

def w3 : DSt := { w2 with dat := upd w2.dat 1 (upd (w2.dat 1) 5 42) }

theorem r3 : DReach C D X w3 :=
  DReach.step r2 (DStep.dwr w2 1 5 42 (by simp [w2, upd]))

theorem w3_cl : w3.h.cl (w3.h.cpu 0) 0 = .ptr 1 0 1 := by
  simp [w3, w2, rbH, healToBuf, pinSet, upd, w1_slot, St.healR, St.fwdA, fwdR, w1, alSt, dinit, init]

def w4 : DSt :=
  { w3 with h := rbH C w3.h 0 0 0, lent := upd w3.lent 1 none,
            last := upd w3.last 1 (cyc w3.h.ep),
            tok := upd w3.tok 0 (upd (w3.tok 0) 0 none) }

theorem r4 : DReach C D X w4 :=
  DReach.step r3 (DStep.take w3 0 0 0 0 1 0 1 (ctx0 w3 rfl rfl rfl rfl)
    (by simp [w3, w2, rbH, healToBuf, w1, alSt, dinit, init]) rfl
    (by simp [w3, w2, rbH, healToBuf, pinSet, upd, St.healR, w1, alSt, dinit, init])
    (by simp [w3, w2, rbH, healToBuf, pinSet, upd]) w3_cl)

/-- **Witness A**: lend, a device write and a take-back happen; the thread holds the buffer again
with the device's value in it, and it is no longer lent. -/
theorem witnessLend : DReach C D X w4 ∧ w4.h.slot 0 0 = .ptr 1 0 1 ∧ w4.dat 1 5 = 42 ∧
    w4.lent 1 = none ∧ w3.lent 1 ≠ none := by
  refine ⟨r4, ?_, by simp [w4, w3, upd], by simp [w4, upd], by simp [w3, w2, upd]⟩
  have := w3_cl
  simp only [w4, rbH, healToBuf, pinSet, upd] at this ⊢
  simp [this, St.healR, St.fwdA, fwdR, w3, w2, rbH, healToBuf, pinSet, upd, w1, alSt, dinit, init]

/-! ## A full cycle, then the sweep -/

def b2 : DSt := { w1 with h := { w1.h with slot := upd w1.h.slot 0 (upd (w1.h.slot 0) 0 .null) } }
def b3 : DSt := { b2 with h := { b2.h with ep := b2.h.ep + 1, cp := CP.h1wait, mark := fun _ => False, young := fun _ => False, rstage := 0 } }
def b4 : DSt := { b3 with h := ckSt C b3.h 0 (fun _ => False) }
def b5 : DSt := { b4 with h := { b4.h with cp := CP.trace } }
def b6 : DSt := { b5 with h := { b5.h with rstage := 1, r0 := b5.h.cnt, rc0 := b5.h.ccnt, rack := fun _ => False, rbuf := fun _ => False } }
def b7 : DSt := { b6 with h := { b6.h with rbuf := upd b6.h.rbuf 0 True } }
def b8 : DSt := { b7 with h := { b7.h with rstage := 2 } }
def b9 : DSt := { b8 with h := { b8.h with rack := upd b8.h.rack 0 True } }
def b10 : DSt := { b9 with h := { b9.h with cp := CP.ended, rstage := 0 } }
def b11 : DSt := { b10 with h := chSt C b10.h (fun _ => False) }
def b12 : DSt := { b11 with dlive := upd b11.dlive 1 False }

theorem nt1 {t : Nat} (h : t < C.nt) : t = 0 := by simp [C] at h; exact h

theorem b4_cl : b4.h.cl = b3.h.cl := by
  funext c k
  simp [b4, b3, b2, ckSt, ackSt, healToBuf, upd, St.healR, w1, alSt, dinit, init]

theorem q2 : DReach C D X b2 :=
  DReach.step r1 (DStep.base w1 {} _ (Step.nul (C := C) (D := D) w1.h 0 false 0 (ctx0 w1 rfl rfl rfl rfl)
    (by simp [w1, alSt, dinit, init])) (frame_eq rfl rfl rfl rfl (fun _ h => h)))

theorem q3 : DReach C D X b3 :=
  DReach.step q2 (DStep.base b2 {} _ (Step.h1 (C := C) (D := D) b2.h rfl
    (by simp [St.hsDone, b2, w1, alSt, dinit, init, C]) (fun _ => rfl))
    (frame_eq rfl rfl rfl rfl (fun _ h => h)))

theorem q4 : DReach C D X b4 :=
  DReach.step q3 (DStep.base b3 _ _ (Step.ck (C := C) (D := D) b3.h 0 (fun _ => False) (by simp [C])
    (fun h => h) (by simp [b3, b2, w1, alSt, dinit, init, C]) rfl rfl
    (by simp [b3, b2, w1, alSt, dinit, init]) (fun _ h => h)
    (fun u _ _ => ⟨rfl, rfl⟩))
    (frame_eq (ckSt_live ..) (ckSt_ev ..) b4_cl (ckSt_fld ..) (fun _ h => h)))

theorem q5 : DReach C D X b5 :=
  DReach.step q4 (DStep.base b4 {} _ (Step.h1c (C := C) (D := D) b4.h (by simp [b4, b3])
    (by
      refine ⟨fun t ht _ => ?_, fun c hc => ?_⟩
      · rw [nt1 ht]; simp [b4, b3, upd]
      · simp [C] at hc; subst hc
        simp [b4, b3, ackSt_cseen, b2, w1, alSt, dinit, init, upd]))
    (frame_eq rfl rfl rfl rfl (fun _ h => h)))

theorem q6 : DReach C D X b6 :=
  DReach.step q5 (DStep.base b5 {} _ (Step.rS (C := C) (D := D) b5.h rfl (by simp [b5, b4, b3]))
    (frame_eq rfl rfl rfl rfl (fun _ h => h)))

theorem q7 : DReach C D X b7 :=
  DReach.step q6 (DStep.base b6 {} _ (Step.rB5 (C := C) (D := D) b6.h 0 rfl rfl (by simp [C])
    (by
      intro x
      simp [b6, b5, b4, b3, b2, ckSt, ackSt, healToBuf, pushSet, upd, isMark, w1, alSt,
        dinit, init]
      intro a e o i h
      by_cases hi : i = 0 <;> simp [hi] at h))
    (frame_eq rfl rfl rfl rfl (fun _ h => h)))

theorem q8 : DReach C D X b8 :=
  DReach.step q7 (DStep.base b7 {} _ (Step.rQ5 (C := C) (D := D) b7.h rfl rfl
    (fun c hc => by simp [C] at hc; subst hc; simp [b7, upd])
    (fun x => by simp [b7, b6, b5, b4, b3, b2, w1, alSt, dinit, init])
    (fun t ht => by
      rw [nt1 ht]
      exact ⟨by simp [b7, b6, b5, b4, b3, upd], fun i => by simp [b7, b6, b5, b4, upd]⟩))
    (frame_eq rfl rfl rfl rfl (fun _ h => h)))

theorem q9 : DReach C D X b9 :=
  DReach.step q8 (DStep.base b8 {} _ (Step.rA5 (C := C) (D := D) b8.h 0 rfl rfl (by simp [C])
    (.inr ⟨by simp [b8, b7, b6, b5, b4, b3, b2, w1, alSt, dinit, init],
           by simp [b8, b7, b6, b5, b4, b3, b2, w1, alSt, dinit, init]⟩))
    (frame_eq rfl rfl rfl rfl (fun _ h => h)))

theorem q10 : DReach C D X b10 :=
  DReach.step q9 (DStep.base b9 {} _ (Step.rE5 (C := C) (D := D) b9.h rfl rfl
    (fun t ht => by rw [nt1 ht]; simp [b9, upd]) (fun _ _ => rfl) rfl rfl)
    (frame_eq rfl rfl rfl rfl (fun _ h => h)))

theorem q11 : DReach C D X b11 :=
  DReach.step q10 (DStep.base b10 {} _ (Step.ch (C := C) (D := D) b10.h (fun _ => False) rfl (fun _ h => h.elim) (fun _ h => h.elim))
    ⟨fun _ _ h => h.1, fun _ _ h => h, fun _ _ _ => .inl rfl, fun _ _ => rfl⟩)

theorem q12 : DReach C D X b12 :=
  DReach.step q11 (DStep.dsw b11 1 (Or.inl rfl) rfl
    (by simp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, w1, upd])
    (by simp [b11, chSt, b10, b9, b8, b7, b6, b5, b4, b3])
    (by simp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, w1, upd])
    (fun _ => by simp [b11, chSt, b10, b9, b8, b7, b6, b5, b4, b3, b2, w1, upd, cyc, alSt,
      dinit, init]))

/-- **Witness B**: after a full marking with the buffer unreachable, choose frees the record's
region and the sweep frees the buffer's pages. -/
theorem witnessSweep : DReach C D X b12 ∧ ¬ b12.h.live 1 ∧ ¬ b12.dlive 1 ∧ b11.dlive 1 := by
  refine ⟨q12, ?_, by simp [b12, upd], by simp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, w1, upd]⟩
  simp [b12, b11, chSt, b10, b9, b8, b7, b6, b5, b4, b3, b2, w1, alSt, upd, dinit, init, C]

end

end Binman.DevWitness
