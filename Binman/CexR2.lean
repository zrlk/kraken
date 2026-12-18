import Binman.VarDPSz
import Binman.CexPD

/-!
# Sized (d+): a reserve one object short

The race of `Binman/WitnessDP.lean` (one thread, object 1 in the evacuation set, P = 2) as a
run of sized (d+) (`StepZ`) with no workers, every object one word, and the ghost list `[1]` at
choose. Thread 0 loads P.f0 (a reference to 1, untouched, in the copy phase), and its slow path
must copy 1 before it can move on (PD4).

* With a reserve of 1 word, the reserve condition of `copy_enabled_rsv` holds, and the thread
  starts its copy (`CexR2.copy_ok`).
* With a reserve of 0 words (one object short), the condition fails (`CexR2.short`). No step
  gives the thread a copy in flight (`CexR2.no_copy`), and its slow path without a copy would
  pin 1, which PD4 forbids in the copy phase (`CexR2.no_pd4`): the thread can neither copy nor
  finish its load.
-/

namespace Binman

open Classical

section
variable {C : Cfg} {D : Design} {Z : SzC}

/-- A sized state with no copies in flight and nothing installed. -/
def zst (s : St) (L : List Nat) (O : Nat → Nat) : SZ :=
  ⟨⟨s, fun _ => none⟩, fun _ => 0, 0, fun _ => False, L, O⟩

/-- A base step outside the copy phase, not choose, lifts to sized (d+). -/
theorem zb {s s' : St} {l : Lbl} {L : List Nat} {O : Nat → Nat}
    (h : ReachZ C D Z (zst s L O)) (hco : ∀ x, s.cop x = none) (hst : Step C D s l s')
    (hcp : s.cp ≠ .copy) (hnc : ¬ (s.cp = .ended ∧ s'.cp = .chosen)) :
    ReachZ C D Z (zst s' L O) ∧ ∀ x, s'.cop x = none := by
  have hc := step_cop_nc hst hcp hco
  refine ⟨.step h (StepZ.base (T := zst s L O) hst hc (fun _ _ h => by simp [zst] at h)
    (fun _ _ h => by simp [zst] at h) (fun hc' => absurd hc' hcp) (noPin_cp hcp) hnc),
    fun x => by rw [hc]; exact hco x⟩

/-- Choose lifts to sized (d+), with a ghost list. -/
theorem zc {s s' : St} {l : Lbl} {L : List Nat} {O : Nat → Nat}
    (h : ReachZ C D Z (zst s L O)) (hco : ∀ x, s.cop x = none) (hst : Step C D s l s')
    (hc : s.cp = .ended ∧ s'.cp = .chosen) (L' : List Nat) (hnd : L'.Nodup)
    (hL : ∀ x, s'.live x → s'.ev (C.reg x) → x ∈ L') :
    ReachZ C D Z (zst s' L' s'.oid) ∧ ∀ x, s'.cop x = none := by
  have hcp : s.cp ≠ .copy := by rw [hc.1]; simp
  have hc' := step_cop_nc hst hcp hco
  refine ⟨.step h (StepZ.ch (T := zst s L O) L' hst hc' (fun _ _ h => by simp [zst] at h)
    (fun _ _ h => by simp [zst] at h) (fun hc'' => absurd hc'' hcp) (noPin_cp hcp) hc hnd hL),
    fun x => by rw [hc']; exact hco x⟩

end

namespace CexR2

open Witness WitnessDP

noncomputable section

/-- One-word objects, no workers, a reserve of `r` words. -/
def Zr (r : Nat) : SzC := { sz := fun _ => 1, omax := 1, hsz := fun _ => Nat.le_refl 1, nw := 0, rsv := r }

variable {Z : SzC}

theorem zr0 : ReachZ C D Z (zst init [] init.oid) ∧ ∀ x, init.cop x = none := ⟨.init, fun _ => rfl⟩

theorem zr1 : ReachZ C D Z (zst w1 [] init.oid) ∧ ∀ x, w1.cop x = none :=
  zb zr0.1 (zr0 (Z := Z)).2 (Step.al init 0 1 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr2 : ReachZ C D Z (zst w2 [] init.oid) ∧ ∀ x, w2.cop x = none :=
  zb zr1.1 (zr1 (Z := Z)).2 (Step.al w1 0 0 2 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr3 : ReachZ C D Z (zst w3 [] init.oid) ∧ ∀ x, w3.cop x = none :=
  zb zr2.1 (zr2 (Z := Z)).2 (Step.st w2 0 false 0 0 1 2 0 2 (by cx) (by cx) (by cx) (by cx) (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr4 : ReachZ C D Z (zst w4 [] init.oid) ∧ ∀ x, w4.cop x = none :=
  zb zr3.1 (zr3 (Z := Z)).2 (Step.st w3 0 false 0 1 1 2 0 2 (by cx) (by cx) (by cx) (by cx) (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr5 : ReachZ C D Z (zst w5 [] init.oid) ∧ ∀ x, w5.cop x = none :=
  zb zr4.1 (zr4 (Z := Z)).2 (Step.nul w4 0 false 1 (by cx) (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr6 : ReachZ C D Z (zst w6 [] init.oid) ∧ ∀ x, w6.cop x = none :=
  zb zr5.1 (zr5 (Z := Z)).2 (Step.h1 w5 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩ (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr7 : ReachZ C D Z (zst w7 [] init.oid) ∧ ∀ x, w7.cop x = none :=
  zb zr6.1 (zr6 (Z := Z)).2 (Step.ck w6 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx) (lt1 (by cx))) (by cx) (fun h => absurd h.1 (by cx))

theorem zr8 : ReachZ C D Z (zst w8 [] init.oid) ∧ ∀ x, w8.cop x = none :=
  zb zr7.1 (zr7 (Z := Z)).2 (Step.h1c w7 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩) (by cx) (fun h => absurd h.1 (by cx))

theorem zr9 : ReachZ C D Z (zst w9 [] init.oid) ∧ ∀ x, w9.cop x = none :=
  zb zr8.1 (zr8 (Z := Z)).2 (Step.fl w8 0 (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr10 : ReachZ C D Z (zst w10 [] init.oid) ∧ ∀ x, w10.cop x = none :=
  zb zr9.1 (zr9 (Z := Z)).2 (Step.tr w9 2 (by cx) (by cx) rfl (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr11 : ReachZ C D Z (zst w11 [] init.oid) ∧ ∀ x, w11.cop x = none :=
  zb zr10.1 (zr10 (Z := Z)).2 (Step.tr w10 1 (by cx) (by cx; exact ⟨0, 1, .inl ⟨rfl, rfl⟩⟩) rfl (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr12 : ReachZ C D Z (zst w12 [] init.oid) ∧ ∀ x, w12.cop x = none :=
  zb zr11.1 (zr11 (Z := Z)).2 (Step.rS w11 (by cx) (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr13 : ReachZ C D Z (zst w13 [] init.oid) ∧ ∀ x, w13.cop x = none :=
  zb zr12.1 (zr12 (Z := Z)).2 (Step.rB5 w12 0 (by cx) (by cx) (by cx) (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr14 : ReachZ C D Z (zst w14 [] init.oid) ∧ ∀ x, w14.cop x = none :=
  zb zr13.1 (zr13 (Z := Z)).2 (Step.rQ5 w13 (by cx) (by cx) (lt1 (by cx)) q13 (lt1 (by cx))) (by cx) (fun h => absurd h.1 (by cx))

theorem zr15 : ReachZ C D Z (zst w15 [] init.oid) ∧ ∀ x, w15.cop x = none :=
  zb zr14.1 (zr14 (Z := Z)).2 (Step.rA5 w14 0 (by cx) (by cx) (by cx) (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr16 : ReachZ C D Z (zst w16 [] init.oid) ∧ ∀ x, w16.cop x = none :=
  zb zr15.1 (zr15 (Z := Z)).2 (Step.rE5 w15 (by cx) (by cx) (lt1 (by cx)) (lt1 (by cx)) (by cx) (by cx)) (by cx) (fun h => absurd h.1 (by cx))

theorem zr17 : ReachZ C D Z (zst w17 [1] w17.oid) ∧ ∀ x, w17.cop x = none :=
  zc zr16.1 (zr16 (Z := Z)).2 (Step.ch w16 (fun r => r = 1) (by cx) (by cx) (by intro r hr u; subst hr; simp [C]; omega)) ⟨by cx, by cx⟩ [1] (by simp)
    (by intro x _ h; have hx : x = 1 := by simpa [w17, chSt, C] using h
        simp [hx])

theorem zr18 : ReachZ C D Z (zst w18 [1] w17.oid) ∧ ∀ x, w18.cop x = none :=
  zb zr17.1 (zr17 (Z := Z)).2 (Step.h3 w17 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩) (by cx) (fun h => absurd h.1 (by cx))

theorem zr19 : ReachZ C D Z (zst w19 [1] w17.oid) ∧ ∀ x, w19.cop x = none :=
  zb zr18.1 (zr18 (Z := Z)).2 (Step.ck w18 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx) (lt1 (by cx))) (by cx) (fun h => absurd h.1 (by cx))

theorem zr20 : ReachZ C D Z (zst w20 [1] w17.oid) ∧ ∀ x, w20.cop x = none :=
  zb zr19.1 (zr19 (Z := Z)).2 (Step.h3c w19 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩) (by cx) (fun h => absurd h.1 (by cx))

theorem cop22 : s22.cop = w20.cop := by dsimp only [s22, ldSt]; split <;> rfl
theorem rs22 : s22.rs = w20.rs := by dsimp only [s22, ldSt]; split <;> rfl

/-- Thread 0 loads P.f0 in the copy phase: its slow path holds the untouched object 1. -/
theorem zr22 : ReachZ C D Z (zst s22 [1] w17.oid) :=
  .step zr20.1 (StepZ.base (T := zst w20 [1] w17.oid)
    (Step.ld w20 0 false 0 0 1 2 2 2 (by dx) (by dx) (by dx) (by dx)) cop22
    (fun _ _ h => by simp [zst] at h) (fun _ _ h => by simp [zst] at h) (fun _ _ _ => rfl)
    (noPin_rs rs22) (fun h => absurd h.1 (show w20.cp ≠ .ended by dx)))

theorem ew22 {r : Nat} : (zst s22 [1] w17.oid).ew (Zr r) = 1 := rfl

/-- With a reserve of 1 word the reserve condition holds. -/
theorem enough : (zst s22 [1] w17.oid).ew (Zr 1) + (C.nt + (Zr 1).nw) * (Zr 1).omax ≤
    (Zr 1).rsv + (Zr 1).omax := by
  rw [ew22]; simp [Zr, C]

/-- With a reserve of 0 words (one object short) it fails. -/
theorem short : ¬ ((zst s22 [1] w17.oid).ew (Zr 0) + (C.nt + (Zr 0).nw) * (Zr 0).omax ≤
    (Zr 0).rsv + (Zr 0).omax) := by
  rw [ew22]; simp [Zr, C]

/-- With a reserve of 1 word the thread starts its copy of 1 into 4. -/
theorem copy_ok : ∃ T1 : SZ,
    StepZ C D (Zr 1) (zst s22 [1] w17.oid) { mu := fun y => y = 1, hd := fun y => y = 1 } T1 ∧
      T1.S.pd (.inl 0) = some ⟨1, 4, s22.fld 1⟩ :=
  thread_copy_rsv rfl rfl zr22 hp22 (show s22.cp = .copy by dx) (show s22.ev (C.reg 1) by dy)
    hrs22 rfl
    ⟨show s22.avail C 4 by dx, by intro u; simp [C]; omega,
     by rintro ⟨k, p, hk, _⟩; simp [zst] at hk⟩ enough

/-- With a reserve of 0 words no step gives thread 0 a copy in flight. -/
theorem no_copy {T' : SZ} {l : Lbl} (h : StepZ C D (Zr 0) (zst s22 [1] w17.oid) l T') :
    T'.S.pd (.inl 0) = none := by
  cases h with
  | base => rfl
  | ch _ _ _ _ _ _ _ hc => exact absurd hc.1 (show s22.cp ≠ .ended by dx)
  | tcp t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbud =>
    by_cases ht : t = 0
    · subst ht; exfalso; simp [SZ.fl, cps, zst, Zr, C] at hbud
    · first | (simp [zst, upd]; omega) | simp [zst, upd, ht] | simp [zst, upd, Ne.symm ht]
  | wcp w _ _ hw => exact absurd hw (by simp [Zr])
  | ins k p hk => simp [zst] at hk

/-- The slow path without a copy. -/
def s23 : St := slSt C s22 0 false 2 0 1 (.ptr 2 2 2) 1 1 1

theorem pin23 : s23.rs 1 = .pinned := by simp only [s23]; dy

/-- Without a copy, thread 0's slow path pins 1 in the copy phase, which PD4 forbids: it is not
a step of (d+) or of sized (d+). -/
theorem no_pd4 : ¬ noPin C s22 s23 := by
  intro h
  obtain ⟨t, _, _, _, _, _, _, hp, _⟩ := h (by dx) 1 hrs22 pin23
  have hi : s22.pc t true = .idle := by dx <;> split <;> simp [upd]
  rw [hi] at hp; cases hp

/-- **A reserve one object short stalls a copier.** On the same run, a reserve of 1 word meets
the reserve condition and thread 0 copies; a reserve of 0 words fails it, no step gives the
thread a copy, and its slow path without one would pin, violating PD4. -/
theorem reserve_short :
    ReachZ C D (Zr 0) (zst s22 [1] w17.oid) ∧ ReachZ C D (Zr 1) (zst s22 [1] w17.oid) ∧
    s22.pc 0 false = .slow 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) ∧ s22.cp = .copy ∧
    s22.rs 1 = .untouched ∧
    (∃ T1 : SZ, StepZ C D (Zr 1) (zst s22 [1] w17.oid)
      { mu := fun y => y = 1, hd := fun y => y = 1 } T1 ∧
      T1.S.pd (.inl 0) = some ⟨1, 4, s22.fld 1⟩) ∧
    ¬ ((zst s22 [1] w17.oid).ew (Zr 0) + (C.nt + (Zr 0).nw) * (Zr 0).omax ≤
      (Zr 0).rsv + (Zr 0).omax) ∧
    (∀ T' l, StepZ C D (Zr 0) (zst s22 [1] w17.oid) l T' → T'.S.pd (.inl 0) = none) ∧
    s23.rs 1 = .pinned ∧ ¬ noPin C s22 s23 :=
  ⟨zr22, zr22, hp22, by dx, hrs22, copy_ok, short, fun _ _ h => no_copy h, pin23, no_pd4⟩

end

end CexR2

end Binman
