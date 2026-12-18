import Binman.DevLThm
import Binman.DevSCex

/-!
# The third device model: two full cycles, with and without sweep completeness

Two threads, one CPU, one buffer (number 0); the heap part runs two H1 steps (a whole cycle:
H1, both checkpoints, the final round, choose, H3, both checkpoints, the copy phase, done; then
the next H1).

* `sweep_skip` (no sweep completeness): a buffer created and dropped before the first H1 is
  still free and of the same incarnation after the second H1: `reclaim_2` fails without the
  guard.
* `orphan_reclaimed` (sweep completeness, enforced): a buffer lent and whose token is then
  dropped (an orphaned lend) is finalised before the second H1: unmapped, on the free list;
  a shrink then returns it to the heap, unmapped (`shrink_fault`).
* `orphan_quarantined` (vouched): the same run quarantines it instead, and counts it.
-/

namespace Binman.DevLCex

open Binman Binman.DevSCex Classical

noncomputable section

/-! ## The heap part: the rest of the cycle and the next H1 -/

def g12 : St := { g11 with ep := g11.ep + 1, cp := CP.h3wait, q := fun _ => False, buf := fun _ _ => False }
def g13 : St := ckSt C g12 0 (fun _ => False)
def g14 : St := ckSt C g13 1 (fun _ => False)
def g15 : St := { g14 with cp := CP.copy }
def g16 : St := { g15 with cp := CP.done }
def g17 : St := { g16 with ep := g16.ep + 1, cp := CP.h1wait, mark := fun _ => False, young := fun _ => False, rstage := 0 }

theorem st1 : ∃ l, Step C D init l g1 :=
  ⟨_, Step.h1 (C := C) (D := D) init rfl
    (by
      refine ⟨fun t ht _ => ?_, fun c hc => ?_⟩
      · rcases nt2 ht with rfl | rfl <;> rfl
      · simp [C] at hc; subst hc; rfl)
    (fun _ => rfl)⟩

theorem st2 : ∃ l, Step C D g1 l g2 :=
  ⟨_, Step.ck (C := C) (D := D) g1 0 (fun _ => False) (by simp [C])
    (fun h => h) (by simp [g1, init, C]) rfl rfl (by simp [g1, init]) (fun _ h => h)
    (fun u _ _ => ⟨rfl, rfl⟩)⟩

theorem st3 : ∃ l, Step C D g2 l g3 :=
  ⟨_, Step.ck (C := C) (D := D) g2 1 (fun _ => False) (by simp [C])
    (fun h => h) (by simp [g2, g1, init, C, upd]) rfl rfl (by simp [g2, g1, init, upd])
    (fun _ h => h) (fun u _ _ => ⟨rfl, rfl⟩)⟩

theorem st4 : ∃ l, Step C D g3 l g4 :=
  ⟨_, Step.h1c (C := C) (D := D) g3 rfl
    (by
      refine ⟨fun t ht _ => ?_, fun c hc => ?_⟩
      · rcases nt2 ht with rfl | rfl <;> simp [g3, g2, g1, init, upd]
      · simp [C] at hc; subst hc
        simp [g3, g2, ackSt_cseen, g1, init, upd])⟩

theorem st5 : ∃ l, Step C D g4 l g5 := ⟨_, Step.rS (C := C) (D := D) g4 rfl rfl⟩

theorem st6 : ∃ l, Step C D g5 l g6 :=
  ⟨_, Step.rB5 (C := C) (D := D) g5 0 rfl rfl (by simp [C])
    (by
      intro x
      simp [g5, g4, g3, g2, g1, ckSt, ackSt, healToBuf, pushSet, upd, isMark, init])⟩

theorem st7 : ∃ l, Step C D g6 l g7 :=
  ⟨_, Step.rQ5 (C := C) (D := D) g6 rfl rfl
    (fun c hc => by simp [C] at hc; subst hc; simp [g6, upd])
    (fun x => by simp [g6, g5, g4, g3, g2, g1, init])
    (fun t ht => by
      rcases nt2 ht with rfl | rfl <;>
        exact ⟨by simp [g6, g5, g4, g3, g2, g1, init, upd],
          fun i => by simp [g6, g5, g4, g3, g2, upd]⟩)⟩

theorem st8 : ∃ l, Step C D g7 l g8 :=
  ⟨_, Step.rA5 (C := C) (D := D) g7 0 rfl rfl (by simp [C])
    (.inr ⟨by simp [g7, g6, g5, g4, g3, g2, g1, init],
           by simp [g7, g6, g5, g4, g3, g2, g1, init]⟩)⟩

theorem st9 : ∃ l, Step C D g8 l g9 :=
  ⟨_, Step.rA5 (C := C) (D := D) g8 1 rfl rfl (by simp [C])
    (.inr ⟨by simp [g8, g7, g6, g5, g4, g3, g2, g1, init],
           by simp [g8, g7, g6, g5, g4, g3, g2, g1, init]⟩)⟩

theorem st10 : ∃ l, Step C D g9 l g10 :=
  ⟨_, Step.rE5 (C := C) (D := D) g9 rfl rfl
    (fun t ht => by rcases nt2 ht with rfl | rfl <;> simp [g9, g8, upd])
    (fun _ _ => rfl) rfl rfl⟩

theorem st11 : ∃ l, Step C D g10 l g11 :=
  ⟨_, Step.ch (C := C) (D := D) g10 (fun _ => False) rfl (fun _ h => h.elim)
    (fun _ h => h.elim)⟩

theorem st12 : ∃ l, Step C D g11 l g12 :=
  ⟨_, Step.h3 (C := C) (D := D) g11 rfl
    (by
      refine ⟨fun t ht _ => ?_, fun c hc => ?_⟩
      · rcases nt2 ht with rfl | rfl <;>
          simp [g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init, upd]
      · simp [C] at hc; subst hc
        simp [g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, ackSt_cseen, g1, init, upd])⟩

theorem st13 : ∃ l, Step C D g12 l g13 :=
  ⟨_, Step.ck (C := C) (D := D) g12 0 (fun _ => False) (by simp [C])
    (by simp [g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init, upd])
    (by simp [g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init, upd, C])
    (by simp [g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init])
    (by simp [g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init])
    (by simp [g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init, upd])
    (fun i => by simp [g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, upd])
    (fun u _ _ => by
      exact ⟨by simp [g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init],
        by simp [g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init]⟩)⟩

theorem st14 : ∃ l, Step C D g13 l g14 :=
  ⟨_, Step.ck (C := C) (D := D) g13 1 (fun _ => False) (by simp [C])
    (by simp [g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init, upd])
    (by simp [g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init, upd, C])
    (by simp [g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init])
    (by simp [g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init])
    (by simp [g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init, upd])
    (fun i => by simp [g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, upd])
    (fun u _ _ => by
      exact ⟨by simp [g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init],
        by simp [g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init]⟩)⟩

theorem st15 : ∃ l, Step C D g14 l g15 :=
  ⟨_, Step.h3c (C := C) (D := D) g14 (by simp [g14, g13, g12])
    (by
      refine ⟨fun t ht _ => ?_, fun c hc => ?_⟩
      · rcases nt2 ht with rfl | rfl <;>
          simp [g14, g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, init, upd]
      · simp [C] at hc; subst hc
        simp [g14, g13, ackSt_cseen, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2,
          g1, init, upd])⟩

theorem st16 : ∃ l, Step C D g15 l g16 :=
  ⟨_, Step.rd (C := C) (D := D) g15 rfl
    (fun x h => by simp [g15, g14, g13, g12, g11, chSt] at h)
    (fun x => by simp [g15, g14, g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1,
      init])⟩

theorem st17 : ∃ l, Step C D g16 l g17 :=
  ⟨_, Step.h1 (C := C) (D := D) g16 rfl
    (by
      refine ⟨fun t ht _ => ?_, fun c hc => ?_⟩
      · rcases nt2 ht with rfl | rfl <;>
          simp [g16, g15, g14, g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1,
            init, upd]
      · simp [C] at hc; subst hc
        simp [g16, g15, g14, g13, ackSt_cseen, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3,
          g2, g1, init, upd])
    (fun x => by simp [g16, g15, g14, g13, g12, g11, chSt, g10, g9, g8, g7, g6, g5, g4, g3, g2,
      g1, init])⟩

/-! ## The cycle, generically -/

def gk : Nat → St
  | 0 => init | 1 => g1 | 2 => g2 | 3 => g3 | 4 => g4 | 5 => g5 | 6 => g6 | 7 => g7 | 8 => g8
  | 9 => g9 | 10 => g10 | 11 => g11 | 12 => g12 | 13 => g13 | 14 => g14 | 15 => g15
  | 16 => g16 | _ => g17

theorem stk (k : Nat) (hk : k < 16) : ∃ l, Step C D (gk k) l (gk (k + 1)) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact st1
  · exact st2
  · exact st3
  · exact st4
  · exact st5
  · exact st6
  · exact st7
  · exact st8
  · exact st9
  · exact st10
  · exact st11
  · exact st12
  · exact st13
  · exact st14
  · exact st15
  · exact st16

theorem gk_cp (k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ 15) : (gk k).cp ≠ .done := by
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    simp [gk, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, chSt, init]

/-- A heap step lifted to the device model. -/
def L (x : LSt) (h' : St) : LSt := { x with h := h', dmark := flipL x h' }

/-- The first `k` heap steps of the run, from `x`. -/
def E (x : LSt) : Nat → LSt
  | 0 => x
  | k + 1 => L (E x k) (gk (k + 1))

theorem E_h (x : LSt) (hx : x.h = init) : ∀ k, (E x k).h = gk k
  | 0 => hx
  | _ + 1 => rfl
theorem E_lk (x : LSt) : ∀ k, (E x k).lk = x.lk
  | 0 => rfl
  | k + 1 => E_lk x k
theorem E_own (x : LSt) : ∀ k, (E x k).own = x.own
  | 0 => rfl
  | k + 1 => E_own x k
theorem E_bs (x : LSt) : ∀ k, (E x k).bs = x.bs
  | 0 => rfl
  | k + 1 => E_bs x k
theorem E_x (x : LSt) : ∀ k, (E x k).gen = x.gen ∧ (E x k).stamp = x.stamp ∧
    (E x k).mapped = x.mapped ∧ (E x k).pool = x.pool ∧ (E x k).nq = x.nq ∧
    (E x k).dlive = x.dlive
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | k + 1 => E_x x k

theorem flipL_not {x : LSt} {h' : St} {a : Nat} (hm : ¬ x.dmark a)
    (hu : ∀ p g, x.own p ≠ some (a, g)) : ¬ flipL x h' a := by
  rintro (⟨h, _⟩ | ⟨_, p, g, _, _, h⟩)
  · exact hm h
  · exact hu p g h

theorem E_dm (x : LSt) {a : Nat} (hm : ¬ x.dmark a) (hu : ∀ p g, x.own p ≠ some (a, g)) :
    ∀ k, ¬ (E x k).dmark a
  | 0 => hm
  | k + 1 => flipL_not (E_dm x hm hu k) (by rw [E_own]; exact hu)

theorem LRunC.reach {Y : DLCfg} {s s' : LSt} {n : Nat} (h : LReach C D Y s)
    (hr : LRunC C D Y s s' n) : LReach C D Y s' := by
  induction hr with
  | refl => exact h
  | step _ hst ih => exact ih.step hst

/-- The whole first cycle, up to `done`: one H1 step. -/
theorem run_cycle (Y : DLCfg) (x : LSt) (hx : x.h = init) (hlk : ∀ t, x.lk t = LK.idle) :
    ∀ k, k ≤ 16 → LRunC C D Y x (E x k) (if k = 0 then 0 else 1) := by
  intro k
  induction k with
  | zero => intro _; exact LRunC.refl x
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    obtain ⟨l, hs⟩ := stk k (by omega)
    have hs' : Step C D (E x k).h l (gk (k + 1)) := by rw [E_h x hx k]; exact hs
    have hst : LStep C D Y (E x k) l (E x (k + 1)) := by
      refine LStep.base (E x k) l (gk (k + 1)) hs' (fun t _ => by rw [E_lk]; exact hlk t) ?_
      intro _ h0 h1 a he
      by_cases hk0 : k = 0
      · subst hk0
        have := he.2.2.2
        rw [show (E x 0).h = init from hx] at this
        simp [cyc, init] at this
      · exact gk_cp k (by omega) (by omega) (by rw [← E_h x hx k]; exact h0)
    have := LRunC.step ih hst
    by_cases hk0 : k = 0
    · subst hk0
      have hh : IsH1 (E x 0) (E x 1) := ⟨by rw [show (E x 0).h = init from hx]; rfl, rfl⟩
      simpa [hh] using this
    · have hh : ¬ IsH1 (E x k) (E x (k + 1)) := fun h =>
        gk_cp k (by omega) (by omega) (by rw [← E_h x hx k]; exact h.1)
      simpa [hh, hk0] using this

/-! ## The device prefixes -/

def YA : DLCfg := { vouched := fun _ => false, K := 1, swc := false }
def YB (v : Bool) : DLCfg := { vouched := fun _ => v, K := 1, swc := true }

def x1 : LSt :=
  { linit with dlive := upd linit.dlive 0 True
               bs := upd linit.bs 0 BL.free
               mapped := upd linit.mapped 0 False
               stamp := upd linit.stamp 0 (cyc linit.h.ep)
               gen := upd linit.gen 0 (linit.gen 0 + 1)
               dmark := if isMark linit.h.ep then upd linit.dmark 0 True else linit.dmark
               own := upd linit.own (.sl 0 0) (some (0, linit.gen 0 + 1))
               dat := upd linit.dat 0 (fun _ => 0)
               pool := linit.pool.erase 0 }
def a2 : LSt := { x1 with own := upd x1.own (.sl 0 0) none }
def b2 : LSt := { x1 with own := mvO x1.own (.sl 0 0) (.lf 0)
                          lk := upd x1.lk 0 (LK.lend (cyc x1.h.ep) (x1.stamp 0) 0) }
def b3 : LSt := { b2 with bs := upd b2.bs 0 BL.lent
                          stamp := upd b2.stamp 0 0
                          mapped := upd b2.mapped 0 True
                          own := mvO b2.own (.lf 0) (.tk 0 0)
                          lk := upd b2.lk 0 LK.idle }
def b4 : LSt := { b3 with own := upd b3.own (.tk 0 0) none }

theorem ctx0 (x : LSt) (hx : x.h = init) : x.h.ctxOK C 0 false := by
  rw [hx]; simp [St.ctxOK, St.runs, init, C]

theorem rx1 (Y : DLCfg) : LReach C D Y x1 :=
  LReach.init.step (LStep.dnew linit 0 0 0 (ctx0 linit rfl) rfl (.inl rfl))

theorem ra2 (Y : DLCfg) : LReach C D Y a2 :=
  (rx1 Y).step (LStep.ddrop x1 0 0 (ctx0 x1 rfl) rfl)

theorem rb4 (Y : DLCfg) : LReach C D Y b4 := by
  have r2 : LReach C D Y b2 :=
    (rx1 Y).step (LStep.lend1 x1 0 0 0 0 1 (ctx0 x1 rfl) rfl (by simp [x1, upd, linit])
      (by simp [x1, upd]))
  have r3 : LReach C D Y b3 :=
    r2.step (LStep.lend2 b2 0 0 0 0 0 1 (by simp [b2, x1, upd, linit, cyc, init])
      (by simp [b2, mvO_apply, x1, upd, linit]))
  exact r3.step (LStep.tdrop b3 0 0 (ctx0 b3 rfl) (by simp [b3, upd]))

theorem a2_unheld : ∀ p g, a2.own p ≠ some (0, g) := by
  intro p g h
  by_cases e : p = .sl 0 0
  · subst e; simp [a2] at h
  · simp [a2, x1, upd, e, linit] at h

theorem b4_unheld : ∀ p g, b4.own p ≠ some (0, g) := by
  intro p g h
  by_cases e1 : p = .tk 0 0
  · subst e1; simp [b4] at h
  · by_cases e2 : p = .lf 0
    · subst e2; simp [b4, b3, upd, mvO_apply] at h
    · by_cases e3 : p = .sl 0 0
      · subst e3; simp [b4, b3, b2, upd, mvO_apply] at h
      · simp [b4, b3, b2, x1, upd, mvO_apply, e1, e2, e3, linit] at h

/-! ## Without sweep completeness -/

def A17 : LSt := L (E a2 16) g17

theorem runA : LRunC C D YA a2 A17 2 := by
  have h1 := run_cycle YA a2 rfl (fun _ => rfl) 16 (Nat.le_refl _)
  obtain ⟨l, hs⟩ := st17
  have hs' : Step C D (E a2 16).h l g17 := hs
  have hst : LStep C D YA (E a2 16) l A17 :=
    LStep.base (E a2 16) l g17 hs' (fun t _ => by rw [E_lk]; rfl) (fun h => by simp [YA] at h)
  have := LRunC.step h1 hst
  have hh : IsH1 (E a2 16) A17 := ⟨rfl, rfl⟩
  simpa [hh] using this

/-- **Without sweep completeness the second H1 may come before the reclaim**: a buffer created
and dropped (no holder) before the first H1 is still free, of the same incarnation, after the
second H1; the conclusion of `reclaim_2` fails. -/
theorem sweep_skip :
    LReach C D YA a2 ∧ (∀ p g, a2.own p ≠ some (0, g)) ∧ LRunC C D YA a2 A17 2 ∧
      ¬ (a2.gen 0 < A17.gen 0 ∨ A17.bs 0 = BL.pool ∨ A17.bs 0 = BL.dead ∨
        (A17.bs 0 = BL.quar ∧ YA.vouched 0 = true)) := by
  refine ⟨ra2 YA, a2_unheld, runA, ?_⟩
  have hg : A17.gen 0 = a2.gen 0 := by
    show (E a2 16).gen 0 = _; rw [(E_x a2 16).1]
  have hb : A17.bs 0 = BL.free := by
    show (E a2 16).bs 0 = _; rw [E_bs]; simp [a2, x1, upd]
  rw [hg, hb]; simp

/-! ## With sweep completeness: an orphaned lend -/

def B16 : LSt := E b4 16
def B16' (v : Bool) : LSt :=
  if B16.bs 0 = BL.lent ∧ (YB v).vouched 0 = true then
    { B16 with bs := upd B16.bs 0 BL.quar
               nq := B16.nq + 1 }
  else relS (YB v) B16 0
def B17 (v : Bool) : LSt := L (B16' v) g17

theorem B16'_h (v : Bool) : (B16' v).h = g16 := by
  unfold B16'; exact drec_h (Y := YB v) B16 0

theorem B16_bs : B16.bs = b4.bs := E_bs b4 16

theorem B16_elig : Elig B16 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show inS (E b4 16).h.cp; rw [E_h b4 rfl]; exact .inr (.inr (.inr rfl))
  · right; rw [B16_bs]; simp [b4, b3, upd]
  · exact E_dm b4 (by simp [b4, b3, b2, x1, linit, isMark, init]) b4_unheld 16
  · show (E b4 16).stamp 0 < cyc (E b4 16).h.ep
    rw [(E_x b4 16).2.1, E_h b4 rfl]
    simp [b4, b3, upd, gk, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, chSt, cyc, init]

theorem runB (v : Bool) : LRunC C D (YB v) b4 (B17 v) 2 := by
  have h1 := run_cycle (YB v) b4 rfl (fun t => by simp [b4, b3, b2, x1, upd, linit]) 16
    (Nat.le_refl _)
  have hd : LStep C D (YB v) B16 {} (B16' v) := LStep.drec B16 0 B16_elig
  have h2 := LRunC.step h1 hd
  have hn : ¬ IsH1 (E b4 16) (B16' v) := isH1_same (by rw [B16'_h]; rfl)
  obtain ⟨l, hs⟩ := st17
  have hs' : Step C D (B16' v).h l g17 := by rw [B16'_h]; exact hs
  have hst : LStep C D (YB v) (B16' v) l (B17 v) := by
    refine LStep.base (B16' v) l g17 hs' (fun t _ => ?_) ?_
    · show (B16' v).lk t = LK.idle
      unfold B16'; split
      · show (E b4 16).lk t = _; rw [E_lk]; simp [b4, b3, b2, x1, upd, linit]
      · unfold relS; split <;>
        · show (E b4 16).lk t = _; rw [E_lk]; simp [b4, b3, b2, x1, upd, linit]
    · intro _ _ _ a he
      by_cases e : a = 0
      · subst e
        rcases drec_bs_eq (Y := YB v) B16 0 with ⟨h, _⟩ | h | h <;>
          rcases he.2.1 with h' | h' <;> unfold B16' at h' <;> rw [h] at h' <;> cases h'
      · have := drec_bs_ne (Y := YB v) B16 0 e
        rcases he.2.1 with h' | h' <;> unfold B16' at h' <;> rw [this, B16_bs] at h' <;>
          simp [b4, b3, b2, x1, upd, e, linit] at h'
  have h3 := LRunC.step h2 hst
  have hh : IsH1 (B16' v) (B17 v) := ⟨by rw [B16'_h]; rfl, rfl⟩
  simpa [hh, hn] using h3

/-- **An orphaned lend is finalised (enforced)**: a buffer lent and whose token is dropped is,
by the second H1, unmapped and on the free list; a shrink then returns it to the heap, after
which a device write faults (it is not mapped). -/
theorem orphan_reclaimed :
    LReach C D (YB false) b4 ∧ b4.bs 0 = BL.lent ∧ b4.mapped 0 ∧
      (∀ p g, b4.own p ≠ some (0, g)) ∧ LRunC C D (YB false) b4 (B17 false) 2 ∧
      (B17 false).bs 0 = BL.pool ∧ ¬ (B17 false).mapped 0 ∧ 0 ∈ (B17 false).pool ∧
      ∃ s', LStep C D (YB false) (B17 false) {} s' ∧ s'.bs 0 = BL.dead ∧ ¬ s'.dlive 0 ∧
        ¬ s'.mapped 0 := by
  have hB : (B16' false) = { B16 with bs := upd B16.bs 0 BL.pool
                                      mapped := upd B16.mapped 0 False
                                      pool := 0 :: B16.pool } := by
    unfold B16'
    rw [if_neg (by simp [YB])]
    unfold relS
    rw [if_pos (by show (E b4 16).pool.length < 1; rw [(E_x b4 16).2.2.2.1]; simp [b4, b3, b2, x1, linit])]
  have hbs : (B17 false).bs 0 = BL.pool := by show (B16' false).bs 0 = _; rw [hB]; simp [upd]
  refine ⟨rb4 _, by simp [b4, b3, upd], by simp [b4, b3, upd], b4_unheld, runB false, hbs,
    by show ¬ (B16' false).mapped 0; rw [hB]; simp [upd],
    by show 0 ∈ (B16' false).pool; rw [hB]; simp, ?_⟩
  exact ⟨_, LStep.dshrink (B17 false) 0 hbs, by simp [upd], by simp [upd], by simp [upd]⟩

/-- **An orphaned vouched lend is quarantined, and counted.** -/
theorem orphan_quarantined :
    LRunC C D (YB true) b4 (B17 true) 2 ∧ (B17 true).bs 0 = BL.quar ∧
      (B17 true).nq = b4.nq + 1 := by
  have hB : (B16' true) = { B16 with bs := upd B16.bs 0 BL.quar
                                     nq := B16.nq + 1 } := by
    unfold B16'
    rw [if_pos ⟨by rw [B16_bs]; simp [b4, b3, upd], rfl⟩]
  refine ⟨runB true, by show (B16' true).bs 0 = _; rw [hB]; simp [upd], ?_⟩
  show (B16' true).nq = _; rw [hB]; show (E b4 16).nq + 1 = _; rw [(E_x b4 16).2.2.2.2.1]

end

end Binman.DevLCex
