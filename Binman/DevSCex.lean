import Binman.DevSDB

/-!
# Counterexamples: a leaf in flight across a flip (`leafSP = true`)

Two threads, one CPU, one buffer (number 0).

1. Thread 0 creates the buffer in epoch 0 (no marking: not marked; stamp 0), and enters the
   lend leaf: the reference is now only in the leaf (its registers are not a root), the leaf
   has loaded the cycle (0) and the state word (free, stamp 0).
2. H1 (cycle 1). Thread 0 is flipped with the leaf in flight (the premise H is violated):
   its device slots hold nothing, so nothing is marked. Thread 1 is flipped; marking ends
   (fix F5's final round); choose.
3. The sweep: the buffer is free, unmarked, and stamped 0 < 1: reclaimed while the leaf holds
   it (`leaf_reclaimed`, any store mode).

Then, by the store mode:
* `plain`: the leaf's store marks the reclaimed buffer lent (`plain_lent_dead`): a lent
  buffer whose pages are free.
* `casS` (compare the state word only): thread 1 creates a buffer at the same place (a new
  incarnation, free again); the leaf's compare-and-swap succeeds (ABA), and the buffer is lent
  through thread 0's token while thread 1 holds it in a device slot (`casS_aba`).
* `casSS` (compare the state word and the stamp): the store is refused in both situations
  (`casSS_refuses`): no corruption, but the reference the thread gave to the leaf is gone
  (the reclaim of step 3 still happened).
-/

namespace Binman.DevSCex

open Binman Classical

noncomputable section

def C : Cfg := { nt := 2, nc := 1, reg := id, nf := 1, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }
def Y (m : LM) : SCfg := { leafSP := true, lm := m }

/-! ## The results of the device steps, as functions -/

def rDnew (s : SSt) (t j a : Nat) : SSt :=
  { s with dlive := upd s.dlive a True
           bs := upd s.bs a BS.free
           stamp := upd s.stamp a (cyc s.h.ep)
           gen := upd s.gen a (s.gen a + 1)
           dmark := if isMark s.h.ep then upd s.dmark a True else s.dmark
           own := upd s.own (.sl t j) (some (a, s.gen a + 1))
           dat := upd s.dat a (fun _ => 0) }

def rLend1 (s : SSt) (t i n a : Nat) : SSt :=
  { s with own := mvO s.own (.sl t i) (.lf t)
           lk := upd s.lk t (LK.lend (cyc s.h.ep) (s.stamp a) n) }

def rLend2 (s : SSt) (t c n a : Nat) : SSt :=
  { s with bs := upd s.bs a BS.lent
           stamp := upd s.stamp a c
           own := mvO s.own (.lf t) (.tk t n)
           lk := upd s.lk t LK.idle }

def rBase (s : SSt) (h' : St) : SSt := { s with h := h', dmark := flipM C s h' }

def rDsw (s : SSt) (a : Nat) : SSt :=
  { s with dlive := upd s.dlive a False, bs := upd s.bs a BS.dead }

/-! ## The heap part: H1, both checkpoints, the final round, choose -/

def g1 : St := { init with ep := init.ep + 1, cp := CP.h1wait, mark := fun _ => False, young := fun _ => False, rstage := 0 }
def g2 : St := ckSt C g1 0 (fun _ => False)
def g3 : St := ckSt C g2 1 (fun _ => False)
def g4 : St := { g3 with cp := CP.trace }
def g5 : St := { g4 with rstage := 1, r0 := g4.cnt, rc0 := g4.ccnt, rack := fun _ => False, rbuf := fun _ => False }
def g6 : St := { g5 with rbuf := upd g5.rbuf 0 True }
def g7 : St := { g6 with rstage := 2 }
def g8 : St := { g7 with rack := upd g7.rack 0 True }
def g9 : St := { g8 with rack := upd g8.rack 1 True }
def g10 : St := { g9 with cp := CP.ended, rstage := 0 }
def g11 : St := chSt C g10 (fun _ => False)

/-! ## The device part -/

def d1 : SSt := rDnew sinit 0 0 0
def d2 : SSt := rLend1 d1 0 0 0 0
def e1 : SSt := rBase d2 g1
def e2 : SSt := rBase e1 g2
def e3 : SSt := rBase e2 g3
def e4 : SSt := rBase e3 g4
def e5 : SSt := rBase e4 g5
def e6 : SSt := rBase e5 g6
def e7 : SSt := rBase e6 g7
def e8 : SSt := rBase e7 g8
def e9 : SSt := rBase e8 g9
def e10 : SSt := rBase e9 g10
def e11 : SSt := rBase e10 g11
def d14 : SSt := rDsw e11 0

theorem nt2 {t : Nat} (h : t < C.nt) : t = 0 ∨ t = 1 := by simp [C] at h; omega

theorem prem {m : LM} (s : SSt) (h' : St) : (Y m).leafSP = false → ∀ t,
    (h'.seen t ≠ s.h.seen t ∨ h'.parked t ≠ s.h.parked t) → s.lk t = LK.idle :=
  fun h => by simp [Y] at h

theorem own_sl (t i g : Nat) : d2.own (.sl t i) ≠ some (0, g) := by
  by_cases h1 : t = 0 <;> by_cases h2 : i = 0 <;>
    simp [d2, rLend1, d1, rDnew, mvO_apply, upd, sinit, h1, h2]

theorem flipM_not {s : SSt} {h' : St} {a : Nat} (hm : ¬ s.dmark a)
    (ho : ∀ t i g, s.own (.sl t i) ≠ some (a, g)) : ¬ flipM C s h' a := by
  rintro (⟨h, _⟩ | ⟨_, t, i, g, _, _, _, h⟩)
  · exact hm h
  · exact ho t i g h

theorem d2_nm : ¬ d2.dmark 0 := by simp [d2, rLend1, d1, rDnew, sinit, init, isMark]

theorem e11_nm : ¬ e11.dmark 0 := by
  have n1 : ¬ e1.dmark 0 := flipM_not d2_nm own_sl
  have n2 : ¬ e2.dmark 0 := flipM_not n1 own_sl
  have n3 : ¬ e3.dmark 0 := flipM_not n2 own_sl
  have n4 : ¬ e4.dmark 0 := flipM_not n3 own_sl
  have n5 : ¬ e5.dmark 0 := flipM_not n4 own_sl
  have n6 : ¬ e6.dmark 0 := flipM_not n5 own_sl
  have n7 : ¬ e7.dmark 0 := flipM_not n6 own_sl
  have n8 : ¬ e8.dmark 0 := flipM_not n7 own_sl
  have n9 : ¬ e9.dmark 0 := flipM_not n8 own_sl
  have n10 : ¬ e10.dmark 0 := flipM_not n9 own_sl
  exact flipM_not n10 own_sl

theorem ctx (s : SSt) (t : Nat) (ht : t < C.nt) (hp : s.h.parked t = False)
    (hc : s.h.cpu t = 0) (hs : s.h.seen t = s.h.cseen 0) (hpc : s.h.pc t = fun _ => Pc.idle) :
    s.h.ctxOK C t false := by
  refine ⟨⟨ht, by rw [hp]; simp, by rw [hc]; simp [C], by rw [hc, hs]⟩, by rw [hpc], ?_⟩
  intro _; rw [hpc]

theorem r2 (m : LM) : SReach C D (Y m) d2 := by
  refine SReach.step (SReach.step SReach.init
    (SStep.dnew sinit 0 0 0 (ctx sinit 0 (by simp [C]) rfl rfl rfl rfl) rfl (fun h => h)))
    (SStep.lend1 d1 0 0 0 0 1 (ctx d1 0 (by simp [C]) rfl rfl rfl rfl) rfl ?_ ?_)
  · simp [d1, rDnew, upd, sinit]
  · simp [d1, rDnew, upd]

theorem r11 (m : LM) : SReach C D (Y m) e11 := by
  have q1 : SReach C D (Y m) e1 :=
    (r2 m).step (SStep.base d2 {} g1 (Step.h1 (C := C) (D := D) d2.h rfl
      (by
        refine ⟨fun t ht _ => ?_, fun c hc => ?_⟩
        · rcases nt2 ht with rfl | rfl <;> rfl
        · simp [C] at hc; subst hc; rfl)
      (fun _ => rfl)) (prem _ _))
  have q2 : SReach C D (Y m) e2 :=
    q1.step (SStep.base e1 _ g2 (Step.ck (C := C) (D := D) e1.h 0 (fun _ => False) (by simp [C])
      (fun h => h) (by simp [e1, rBase, g1, d2, rLend1, d1, rDnew, sinit, init, C]) rfl rfl
      (by simp [e1, rBase, g1, d2, rLend1, d1, rDnew, sinit, init]) (fun _ h => h)
      (fun u _ _ => ⟨rfl, rfl⟩)) (prem _ _))
  have q3 : SReach C D (Y m) e3 :=
    q2.step (SStep.base e2 _ g3 (Step.ck (C := C) (D := D) e2.h 1 (fun _ => False) (by simp [C])
      (fun h => h) (by simp [e2, rBase, g2, g1, init, C, upd]) rfl rfl
      (by simp [e2, rBase, g2, g1, init, upd]) (fun _ h => h)
      (fun u _ _ => ⟨rfl, rfl⟩)) (prem _ _))
  have q4 : SReach C D (Y m) e4 :=
    q3.step (SStep.base e3 {} g4 (Step.h1c (C := C) (D := D) e3.h rfl
      (by
        refine ⟨fun t ht _ => ?_, fun c hc => ?_⟩
        · rcases nt2 ht with rfl | rfl <;> simp [e3, rBase, g3, g2, g1, init, upd]
        · simp [C] at hc; subst hc
          simp [e3, rBase, g3, g2, ackSt_cseen, g1, init, upd]))
      (prem _ _))
  have q5 : SReach C D (Y m) e5 :=
    q4.step (SStep.base e4 {} g5 (Step.rS (C := C) (D := D) e4.h rfl rfl) (prem _ _))
  have q6 : SReach C D (Y m) e6 :=
    q5.step (SStep.base e5 {} g6 (Step.rB5 (C := C) (D := D) e5.h 0 rfl rfl (by simp [C])
      (by
        intro x
        simp [e5, rBase, g5, g4, g3, g2, g1, ckSt, ackSt, healToBuf, pushSet, upd, isMark,
          init]))
      (prem _ _))
  have q7 : SReach C D (Y m) e7 :=
    q6.step (SStep.base e6 {} g7 (Step.rQ5 (C := C) (D := D) e6.h rfl rfl
      (fun c hc => by simp [C] at hc; subst hc; simp [e6, rBase, g6, upd])
      (fun x => by simp [e6, rBase, g6, g5, g4, g3, g2, g1, init])
      (fun t ht => by
        rcases nt2 ht with rfl | rfl <;>
          exact ⟨by simp [e6, rBase, g6, g5, g4, g3, g2, g1, init, upd],
            fun i => by simp [e6, rBase, g6, g5, g4, g3, g2, upd]⟩))
      (prem _ _))
  have q8 : SReach C D (Y m) e8 :=
    q7.step (SStep.base e7 {} g8 (Step.rA5 (C := C) (D := D) e7.h 0 rfl rfl (by simp [C])
      (.inr ⟨by simp [e7, rBase, g7, g6, g5, g4, g3, g2, g1, init],
             by simp [e7, rBase, g7, g6, g5, g4, g3, g2, g1, init]⟩)) (prem _ _))
  have q9 : SReach C D (Y m) e9 :=
    q8.step (SStep.base e8 {} g9 (Step.rA5 (C := C) (D := D) e8.h 1 rfl rfl (by simp [C])
      (.inr ⟨by simp [e8, rBase, g8, g7, g6, g5, g4, g3, g2, g1, init],
             by simp [e8, rBase, g8, g7, g6, g5, g4, g3, g2, g1, init]⟩)) (prem _ _))
  have q10 : SReach C D (Y m) e10 :=
    q9.step (SStep.base e9 {} g10 (Step.rE5 (C := C) (D := D) e9.h rfl rfl
      (fun t ht => by rcases nt2 ht with rfl | rfl <;> simp [e9, rBase, g9, g8, upd])
      (fun _ _ => rfl) rfl rfl) (prem _ _))
  exact q10.step (SStep.base e10 {} g11 (Step.ch (C := C) (D := D) e10.h (fun _ => False) rfl
    (fun _ h => h.elim) (fun _ h => h.elim)) (prem _ _))

theorem e11_bs : e11.bs 0 = BS.free := by simp [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1,
  rBase, d2, rLend1, d1, rDnew, upd]

theorem e11_ep : e11.h.ep = 1 := by simp [e11, rBase, g11, chSt, g10, g9, g8, g7, g6, g5, g4,
  g3, g2, g1, init]

theorem r14 (m : LM) : SReach C D (Y m) d14 :=
  (r11 m).step (SStep.dsw e11 0 (Or.inl rfl) e11_bs e11_nm (by
    rw [e11_ep]; simp [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, rBase, d2, rLend1, d1,
      rDnew, upd, sinit, init, cyc]))

theorem d14_lf : d14.own (.lf 0) = some (0, 1) := by
  simp [d14, rDsw, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, rBase, d2, rLend1, d1, rDnew,
    mvO_apply, upd, sinit]

theorem d14_lk : d14.lk 0 = LK.lend 0 0 0 := by
  simp [d14, rDsw, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, rBase, d2, rLend1, d1, rDnew,
    upd, sinit, init, cyc]

/-- **The leaf race**: with a flip allowed while a leaf is in flight, the sweep reclaims a
buffer that a leaf holds (DB2 fails), whatever the store mode. -/
theorem leaf_reclaimed (m : LM) :
    SReach C D (Y m) d14 ∧ d14.own (.lf 0) = some (0, 1) ∧ ¬ d14.dlive 0 :=
  ⟨r14 m, d14_lf, by simp [d14, rDsw, upd]⟩

/-- **Plain store**: the leaf's store then marks the reclaimed buffer lent (DB1 fails): a
device may write pages that are free. -/
theorem plain_lent_dead :
    SReach C D (Y .plain) (rLend2 d14 0 0 0 0) ∧ (rLend2 d14 0 0 0 0).bs 0 = BS.lent ∧
      ¬ (rLend2 d14 0 0 0 0).dlive 0 := by
  refine ⟨(r14 .plain).step (SStep.lend2 d14 0 0 0 0 0 1 d14_lk d14_lf (by simp [lendOK, Y])),
    by simp [rLend2, upd], by simp [rLend2, d14, rDsw, upd]⟩

/-- Thread 1 creates a buffer at the same place: a new incarnation. -/
def d15 : SSt := rDnew d14 1 0 0

theorem r15 (m : LM) : SReach C D (Y m) d15 := by
  refine (r14 m).step (SStep.dnew d14 1 0 0 (ctx d14 1 (by simp [C]) ?_ ?_ ?_ ?_) ?_ ?_)
  · simp [d14, rDsw, e11, rBase, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init, upd]
  · simp [d14, rDsw, e11, rBase, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init]
  · simp [d14, rDsw, e11, rBase, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, ackSt_cseen,
      g1, init, upd]
  · simp [d14, rDsw, e11, rBase, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init]
  · simp [d14, rDsw, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, rBase, d2, rLend1, d1, rDnew,
      upd, sinit]
  · simp [d14, rDsw, upd]

theorem d15_lk : d15.lk 0 = LK.lend 0 0 0 := d14_lk
theorem d15_lf : d15.own (.lf 0) = some (0, 1) := by
  simp only [d15, rDnew]; rw [upd_ne _ _ (by simp)]; exact d14_lf

/-- **State-only compare-and-swap (ABA)**: after the reclaim and a new creation at the same
place, the leaf's compare-and-swap succeeds: the buffer is lent through thread 0's token,
which names the old incarnation, while thread 1 holds the new one in a device slot. -/
theorem casS_aba :
    let s := rLend2 d15 0 0 0 0
    SReach C D (Y .casS) s ∧ s.bs 0 = BS.lent ∧ s.own (.tk 0 0) = some (0, 1) ∧
      s.gen 0 = 2 ∧ s.own (.sl 1 0) = some (0, 2) := by
  have hg : d15.gen 0 = 2 := by
    simp [d15, rDnew, d14, rDsw, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, rBase, d2,
      rLend1, d1, upd, sinit]
  refine ⟨(r15 .casS).step (SStep.lend2 d15 0 0 0 0 0 1 d15_lk d15_lf
    (by simp [lendOK, Y, d15, rDnew, upd])), by simp [rLend2, upd], ?_, by simp [rLend2]; exact hg,
    ?_⟩
  · simp [rLend2, mvO_apply, d15_lf]
  · simp only [rLend2, mvO_apply]
    simp [d15, rDnew, upd, hg]
    simp [d14, rDsw, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, rBase, d2, rLend1, d1, rDnew,
      upd, sinit]

/-- **State-and-stamp compare-and-swap**: the store is refused right after the reclaim and
after a new creation at the same place (the stamp differs). -/
theorem casSS_refuses : ¬ lendOK (Y .casSS) d14 0 0 ∧ ¬ lendOK (Y .casSS) d15 0 0 := by
  refine ⟨by simp [lendOK, Y, d14, rDsw, upd], ?_⟩
  simp [lendOK, Y, d15, rDnew, upd, e11_ep, d14, rDsw, cyc]

/-- The state-only compare-and-swap also refuses right after the reclaim: its hole needs the
new creation in between. -/
theorem casS_refuses_dead : ¬ lendOK (Y .casS) d14 0 0 := by
  simp [lendOK, Y, d14, rDsw, upd]

end

end Binman.DevSCex
