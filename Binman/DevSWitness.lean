import Binman.DevSCex

/-!
# Non-vacuity witnesses for the second device model (premise H, state-and-stamp store)

* `witnessLendTake`: create, lend (both leaf steps), a device write, take back (both leaf
  steps): the thread holds the buffer again with the device's value in it.
* `witnessSweep`: create, drop, one full marking and choose: the sweep reclaims the buffer.
-/

namespace Binman.DevSWitness

open Binman Binman.DevSCex Classical

noncomputable section

def Y0 : SCfg := { leafSP := false, lm := .casSS }

def l1 : SSt := rLend1 d1 0 0 0 0
def l2 : SSt := rLend2 l1 0 0 0 0
def l3 : SSt := { l2 with dat := upd l2.dat 0 (upd (l2.dat 0) 5 42) }
def l4 : SSt := { l3 with own := mvO l3.own (.tk 0 0) (.lf 0), lk := upd l3.lk 0 (LK.take (cyc l3.h.ep) 0) }
def l5 : SSt := { l4 with bs := upd l4.bs 0 BS.free, stamp := upd l4.stamp 0 0, dmark := if isMark l4.h.ep then upd l4.dmark 0 True else l4.dmark, own := mvO l4.own (.lf 0) (.sl 0 0), lk := upd l4.lk 0 LK.idle }

theorem q1 : SReach C D Y0 d1 :=
  SReach.init.step (SStep.dnew sinit 0 0 0 (ctx sinit 0 (by simp [C]) rfl rfl rfl rfl) rfl
    (fun h => h))

theorem ql1 : SReach C D Y0 l1 :=
  q1.step (SStep.lend1 d1 0 0 0 0 1 (ctx d1 0 (by simp [C]) rfl rfl rfl rfl) rfl
    (by simp [d1, rDnew, upd, sinit]) (by simp [d1, rDnew, upd]))

theorem ql2 : SReach C D Y0 l2 :=
  ql1.step (SStep.lend2 l1 0 0 0 0 0 1 (by simp [l1, rLend1, upd, d1, rDnew, sinit, init, cyc])
    (by simp [l1, rLend1, mvO_apply, d1, rDnew, upd, sinit])
    (by simp [lendOK, Y0, l1, rLend1, d1, rDnew, upd, sinit, init, cyc]))

theorem ql3 : SReach C D Y0 l3 :=
  ql2.step (SStep.dwr l2 0 5 42 (by simp [l2, rLend2, upd]))

theorem ql4 : SReach C D Y0 l4 :=
  ql3.step (SStep.take1 l3 0 0 0 0 1 (ctx l3 0 (by simp [C]) rfl rfl rfl rfl)
    (by simp [l3, l2, rLend2, upd])
    (by simp [l3, l2, rLend2, mvO_apply, l1, rLend1, d1, rDnew, upd, sinit]))

theorem ql5 : SReach C D Y0 l5 :=
  ql4.step (SStep.take2 l4 0 0 0 0 1 (by simp [l4, upd, l3, l2, rLend2, l1, rLend1, d1, rDnew, sinit, init, cyc])
    (by simp [l4, mvO_apply, l3, l2, rLend2, l1, rLend1, d1, rDnew, upd, sinit]))

/-- **Witness A**: lend, a device write and a take-back; the thread holds the buffer again
with the device's value, and it is free again. -/
theorem witnessLendTake : SReach C D Y0 l5 ∧ l3.bs 0 = BS.lent ∧ l5.own (.sl 0 0) = some (0, 1) ∧
    l5.dat 0 5 = 42 ∧ l5.bs 0 = BS.free := by
  refine ⟨ql5, by simp [l3, l2, rLend2, upd], ?_, by simp [l5, l4, l3, upd], by simp [l5, upd]⟩
  simp [l5, mvO_apply, l4, l3, l2, rLend2, l1, rLend1, d1, rDnew, upd, sinit]

/-! ## Drop, a full marking, choose, sweep -/

def v2 : SSt := { d1 with own := upd d1.own (.sl 0 0) none }
def f1 : SSt := rBase v2 g1
def f2 : SSt := rBase f1 g2
def f3 : SSt := rBase f2 g3
def f4 : SSt := rBase f3 g4
def f5 : SSt := rBase f4 g5
def f6 : SSt := rBase f5 g6
def f7 : SSt := rBase f6 g7
def f8 : SSt := rBase f7 g8
def f9 : SSt := rBase f8 g9
def f10 : SSt := rBase f9 g10
def f11 : SSt := rBase f10 g11
def f12 : SSt := rDsw f11 0

theorem idleP (s : SSt) (h' : St) (hk : ∀ t, s.lk t = LK.idle) : Y0.leafSP = false → ∀ t,
    (h'.seen t ≠ s.h.seen t ∨ h'.parked t ≠ s.h.parked t) → s.lk t = LK.idle :=
  fun _ t _ => hk t

theorem v2_lk : ∀ t, v2.lk t = LK.idle := fun _ => rfl

theorem v2_sl (t i g : Nat) : v2.own (.sl t i) ≠ some (0, g) := by
  by_cases h1 : t = 0 <;> by_cases h2 : i = 0 <;> simp [v2, d1, rDnew, upd, sinit, h1, h2]

theorem qv2 : SReach C D Y0 v2 :=
  q1.step (SStep.ddrop d1 0 0 (ctx d1 0 (by simp [C]) rfl rfl rfl rfl) rfl)

theorem qf11 : SReach C D Y0 f11 := by
  have p1 : SReach C D Y0 f1 :=
    qv2.step (SStep.base v2 {} g1 (Step.h1 (C := C) (D := D) v2.h rfl
      (by
        refine ⟨fun t ht _ => ?_, fun c hc => ?_⟩
        · rcases nt2 ht with rfl | rfl <;> rfl
        · simp [C] at hc; subst hc; rfl)
      (fun _ => rfl)) (idleP _ _ v2_lk))
  have p2 : SReach C D Y0 f2 :=
    p1.step (SStep.base f1 _ g2 (Step.ck (C := C) (D := D) f1.h 0 (fun _ => False) (by simp [C])
      (fun h => h) (by simp [f1, rBase, g1, v2, d1, rDnew, sinit, init, C]) rfl rfl
      (by simp [f1, rBase, g1, v2, d1, rDnew, sinit, init]) (fun _ h => h)
      (fun u _ _ => ⟨rfl, rfl⟩)) (idleP _ _ v2_lk))
  have p3 : SReach C D Y0 f3 :=
    p2.step (SStep.base f2 _ g3 (Step.ck (C := C) (D := D) f2.h 1 (fun _ => False) (by simp [C])
      (fun h => h) (by simp [f2, rBase, g2, g1, init, C, upd]) rfl rfl
      (by simp [f2, rBase, g2, g1, init, upd]) (fun _ h => h)
      (fun u _ _ => ⟨rfl, rfl⟩)) (idleP _ _ v2_lk))
  have p4 : SReach C D Y0 f4 :=
    p3.step (SStep.base f3 {} g4 (Step.h1c (C := C) (D := D) f3.h rfl
      (by
        refine ⟨fun t ht _ => ?_, fun c hc => ?_⟩
        · rcases nt2 ht with rfl | rfl <;> simp [f3, rBase, g3, g2, g1, init, upd]
        · simp [C] at hc; subst hc
          simp [f3, rBase, g3, g2, ackSt_cseen, g1, init, upd]))
      (idleP _ _ v2_lk))
  have p5 : SReach C D Y0 f5 :=
    p4.step (SStep.base f4 {} g5 (Step.rS (C := C) (D := D) f4.h rfl rfl) (idleP _ _ v2_lk))
  have p6 : SReach C D Y0 f6 :=
    p5.step (SStep.base f5 {} g6 (Step.rB5 (C := C) (D := D) f5.h 0 rfl rfl (by simp [C])
      (by
        intro x
        simp [f5, rBase, g5, g4, g3, g2, g1, ckSt, ackSt, healToBuf, pushSet, upd, isMark,
          init]))
      (idleP _ _ v2_lk))
  have p7 : SReach C D Y0 f7 :=
    p6.step (SStep.base f6 {} g7 (Step.rQ5 (C := C) (D := D) f6.h rfl rfl
      (fun c hc => by simp [C] at hc; subst hc; simp [f6, rBase, g6, upd])
      (fun x => by simp [f6, rBase, g6, g5, g4, g3, g2, g1, init])
      (fun t ht => by
        rcases nt2 ht with rfl | rfl <;>
          exact ⟨by simp [f6, rBase, g6, g5, g4, g3, g2, g1, init, upd],
            fun i => by simp [f6, rBase, g6, g5, g4, g3, g2, upd]⟩))
      (idleP _ _ v2_lk))
  have p8 : SReach C D Y0 f8 :=
    p7.step (SStep.base f7 {} g8 (Step.rA5 (C := C) (D := D) f7.h 0 rfl rfl (by simp [C])
      (.inr ⟨by simp [f7, rBase, g7, g6, g5, g4, g3, g2, g1, init],
             by simp [f7, rBase, g7, g6, g5, g4, g3, g2, g1, init]⟩)) (idleP _ _ v2_lk))
  have p9 : SReach C D Y0 f9 :=
    p8.step (SStep.base f8 {} g9 (Step.rA5 (C := C) (D := D) f8.h 1 rfl rfl (by simp [C])
      (.inr ⟨by simp [f8, rBase, g8, g7, g6, g5, g4, g3, g2, g1, init],
             by simp [f8, rBase, g8, g7, g6, g5, g4, g3, g2, g1, init]⟩)) (idleP _ _ v2_lk))
  have p10 : SReach C D Y0 f10 :=
    p9.step (SStep.base f9 {} g10 (Step.rE5 (C := C) (D := D) f9.h rfl rfl
      (fun t ht => by rcases nt2 ht with rfl | rfl <;> simp [f9, rBase, g9, g8, upd])
      (fun _ _ => rfl) rfl rfl) (idleP _ _ v2_lk))
  exact p10.step (SStep.base f10 {} g11 (Step.ch (C := C) (D := D) f10.h (fun _ => False) rfl
    (fun _ h => h.elim) (fun _ h => h.elim)) (idleP _ _ v2_lk))

theorem f11_nm : ¬ f11.dmark 0 := by
  have n0 : ¬ v2.dmark 0 := by simp [v2, d1, rDnew, sinit, init, isMark]
  have n1 : ¬ f1.dmark 0 := flipM_not n0 v2_sl
  have n2 : ¬ f2.dmark 0 := flipM_not n1 v2_sl
  have n3 : ¬ f3.dmark 0 := flipM_not n2 v2_sl
  have n4 : ¬ f4.dmark 0 := flipM_not n3 v2_sl
  have n5 : ¬ f5.dmark 0 := flipM_not n4 v2_sl
  have n6 : ¬ f6.dmark 0 := flipM_not n5 v2_sl
  have n7 : ¬ f7.dmark 0 := flipM_not n6 v2_sl
  have n8 : ¬ f8.dmark 0 := flipM_not n7 v2_sl
  have n9 : ¬ f9.dmark 0 := flipM_not n8 v2_sl
  have n10 : ¬ f10.dmark 0 := flipM_not n9 v2_sl
  exact flipM_not n10 v2_sl

theorem f11_ep : f11.h.ep = 1 := by simp [f11, rBase, g11, chSt, g10, g9, g8, g7, g6, g5, g4,
  g3, g2, g1, init]

/-- **Witness B**: a dropped buffer is reclaimed by the sweep after a full marking. -/
theorem witnessSweep : SReach C D Y0 f12 ∧ f11.dlive 0 ∧ ¬ f12.dlive 0 := by
  refine ⟨qf11.step (SStep.dsw f11 0 (Or.inl rfl)
    (by simp [f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, rBase, v2, d1, rDnew, upd]) f11_nm
    (by rw [f11_ep]; simp [f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, rBase, v2, d1, rDnew,
      upd, sinit, init, cyc])), ?_, by simp [f12, rDsw, upd]⟩
  simp [f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, rBase, v2, d1, rDnew, upd]

end

end Binman.DevSWitness
