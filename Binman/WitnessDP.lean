import Binman.ThmDP
import Binman.Witness

/-!
# Variant (d+): a race, machine-checked

The run of `Binman/Witness.lean` up to the end of the H3 handshake (object 1 in the evacuation
set, P = 2 with P.f0 = P.f1 = 1, held by thread 0) is a run of (d+) (`ReachNC.lift`: a base run
that has not yet reached a copy phase is a run of (d+) with no copies in flight). Then:

1. a worker copies object 1 into its buffer 3;
2. thread 0 loads P.f0 (a stale reference to 1) and, in its slow path, copies 1 into its own
   buffer 4: two copies of one object are in flight, nothing is claimed;
3. the worker installs first (1 is moved to 3);
4. the thread's install finds the header moved and discards its copy (4 never becomes live);
5. the thread's slow path forwards to 3 (no pin), and its heal stores 3 into P.f0.
-/

namespace Binman

open Classical

section
variable {C : Cfg} {D : Design}

/-- Base runs in which no step starts in a copy phase. -/
inductive ReachNC (C : Cfg) (D : Design) : St → Prop
  | init : ReachNC C D init
  | step {s s' : St} {l : Lbl} : ReachNC C D s → Step C D s l s' → s.cp ≠ .copy → ReachNC C D s'

theorem step_cop_nc {s s' : St} {l : Lbl} (hst : Step C D s l s') (hcp : s.cp ≠ .copy)
    (hco : ∀ x, s.cop x = none) : s'.cop = s.cop := by
  cases hst
  case cpy x b hc _ _ _ _ _ _ => exact absurd hc hcp
  case ins x b hx => rw [hco x] at hx; cases hx
  case ld => dsimp only [ldSt]; split <;> rfl
  case trM => split <;> rfl
  case tr => dsimp only [trSt]; split <;> rfl
  case trC => dsimp only [scC]; split <;> rfl
  case ck => simp
  case cAck => simp
  case res => dsimp only; split <;> simp
  all_goals rfl

/-- A base run that has not reached a copy phase is a run of (d+) with no copies in flight. -/
theorem ReachNC.lift {s : St} (h : ReachNC C D s) :
    (∀ x, s.cop x = none) ∧ ReachP C D ⟨s, fun _ => none⟩ := by
  induction h with
  | init => exact ⟨fun _ => rfl, .init⟩
  | step _ hst hcp ih =>
    have hco := step_cop_nc hst hcp ih.1
    refine ⟨fun x => by rw [hco]; exact ih.1 x, .step ih.2 (StepP.base hst hco ?_ ?_ ?_ ?_)⟩
    · intro k p h; simp at h
    · intro t p h; simp at h
    · intro _ _ w; rfl
    · intro hc; exact absurd hc hcp

/-- A base step that changes neither liveness, `cop`, the phase nor any header, and moves no
thread that is copying, is a step of (d+). -/
theorem base_easy (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} {l : Lbl} {s' : St}
    (hR : ReachP C D S) (hst : Step C D S.s l s') (hco : s'.cop = S.s.cop)
    (hlive : s'.live = S.s.live) (hcp : s'.cp = S.s.cp) (hrs : s'.rs = S.s.rs)
    (hpc : ∀ t p, S.pd (.inl t) = some p → s'.pc t false = S.s.pc t false) :
    StepP C D S l ⟨s', S.pd⟩ := by
  obtain ⟨_, J⟩ := hR.sim hf4 hf5
  refine StepP.base hst hco (fun k p hk => by rw [hlive]; exact (J.bfree k p hk).1) hpc
    (fun hc h => absurd (hcp.trans hc) h) (fun _ a hu hp => by rw [hrs, hu] at hp; cases hp)

end

namespace WitnessDP

open Witness

noncomputable section



theorem n1 : ReachNC C D w1 := .step .init (Step.al init 0 1 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega)) (by cx)
theorem n2 : ReachNC C D w2 := .step n1 (Step.al w1 0 0 2 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega)) (by cx)
theorem n3 : ReachNC C D w3 :=
  .step n2 (Step.st w2 0 false 0 0 1 2 0 2 (by cx) (by cx) (by cx) (by cx) (by cx)) (by cx)
theorem n4 : ReachNC C D w4 :=
  .step n3 (Step.st w3 0 false 0 1 1 2 0 2 (by cx) (by cx) (by cx) (by cx) (by cx)) (by cx)
theorem n5 : ReachNC C D w5 := .step n4 (Step.nul w4 0 false 1 (by cx) (by cx)) (by cx)
theorem n6 : ReachNC C D w6 :=
  .step n5 (Step.h1 w5 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩ (by cx)) (by cx)
theorem n7 : ReachNC C D w7 :=
  .step n6 (Step.ck w6 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt1 (by cx))) (by cx)
theorem n8 : ReachNC C D w8 := .step n7 (Step.h1c w7 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩) (by cx)
theorem n9 : ReachNC C D w9 := .step n8 (Step.fl w8 0 (by cx)) (by cx)
theorem n10 : ReachNC C D w10 := .step n9 (Step.tr w9 2 (by cx) (by cx) rfl (by cx)) (by cx)
theorem n11 : ReachNC C D w11 := .step n10 (Step.tr w10 1 (by cx) (by cx; exact ⟨0, 1, .inl ⟨rfl, rfl⟩⟩) rfl (by cx)) (by cx)
theorem n12 : ReachNC C D w12 := .step n11 (Step.rS w11 (by cx) (by cx)) (by cx)
theorem n13 : ReachNC C D w13 := .step n12 (Step.rB5 w12 0 (by cx) (by cx) (by cx) (by cx)) (by cx)
theorem n14 : ReachNC C D w14 :=
  .step n13 (Step.rQ5 w13 (by cx) (by cx) (lt1 (by cx)) q13 (lt1 (by cx))) (by cx)
theorem n15 : ReachNC C D w15 := .step n14 (Step.rA5 w14 0 (by cx) (by cx) (by cx) (by cx)) (by cx)
theorem n16 : ReachNC C D w16 :=
  .step n15 (Step.rE5 w15 (by cx) (by cx) (lt1 (by cx)) (lt1 (by cx)) (by cx) (by cx)) (by cx)
theorem n17 : ReachNC C D w17 := .step n16 (Step.ch w16 (fun r => r = 1) (by cx) (by cx)
  (by intro r hr u; subst hr; simp [C]; omega)) (by cx)
theorem n18 : ReachNC C D w18 := .step n17 (Step.h3 w17 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩) (by cx)
theorem n19 : ReachNC C D w19 :=
  .step n18 (Step.ck w18 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt1 (by cx))) (by cx)
theorem n20 : ReachNC C D w20 := .step n19 (Step.h3c w19 (by cx) ⟨lt1 (by cx), lt1 (by cx)⟩) (by cx)

def pdW : Cid → Option Pend := upd (fun _ => none) (.inr 0) (some ⟨1, 3, w20.fld 1⟩)
def s22 : St := ldSt w20 0 false 2 0 1 (w20.slot 0 0)
def pdT : Cid → Option Pend := upd pdW (.inl 0) (some ⟨1, 4, s22.fld 1⟩)
def s24 : St := insP s22 1 3 (w20.fld 1)
def pd24 : Cid → Option Pend := upd pdT (.inr 0) none
def pd25 : Cid → Option Pend := upd pd24 (.inl 0) none
def s26 : St := slSt C s24 0 false 2 0 1 (.ptr 2 2 2) 1 1 1
def s27 : St := hlSt s26 0 false 2 0 1 (.ptr 1 1 1) (.ptr 3 2 1)

macro "dx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR_eq,
  fwdOf_moved, fwdOf_untouched, fwdOf_pinned, fwdOf_ite, healR_null, healR_ptr', upd, init, C, D,
  alSt, ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, trSt, chSt, pinSet, pushSet, isMark,
  colOf, good_null, good_ptr, healR_ite, good_ite, ite_eq', upd_upd_same, upd_upd_swap, insP, w1,
  w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, pdW, s22,
  pdT, s24, pd24, pd25, s26, s27])

macro "dy" : tactic => `(tactic| (dx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem pd25_none : pd25 = fun _ => none := by
  funext k; cases k with
  | inl t => by_cases ht : t = 0 <;> simp [pd25, pd24, pdT, pdW, upd, ht]
  | inr w => by_cases hw : w = 0 <;> simp [pd25, pd24, pdT, pdW, upd, hw]

theorem e20 : ReachP C D ⟨w20, fun _ => none⟩ := (ReachNC.lift n20).2
theorem e21 : ReachP C D ⟨w20, pdW⟩ :=
  .step e20 (StepP.wcp _ 0 1 3 rfl (by dx) (by dx) (by dy) (by dy)
    ⟨by dx, by intro u; simp [C]; omega, by rintro ⟨k, p, hk, _⟩; simp at hk⟩)
theorem e22 : ReachP C D ⟨s22, pdW⟩ :=
  .step e21 (base_easy rfl rfl e21 (Step.ld w20 0 false 0 0 1 2 2 2 (by dx) (by dx) (by dx) (by dx))
    (by dsimp only [s22, ldSt]; split <;> rfl) (by dsimp only [s22, ldSt]; split <;> rfl)
    (by dsimp only [s22, ldSt]; split <;> rfl) (by dsimp only [s22, ldSt]; split <;> rfl)
    (by intro t p hk; simp [pdW, upd] at hk))
theorem hp22 : s22.pc 0 false = .slow 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) := by dy
theorem e23 : ReachP C D ⟨s22, pdT⟩ :=
  .step e22 (StepP.tcp _ 0 2 0 1 (.ptr 2 2 2) 1 1 1 4 hp22 (by simp [pdW, upd]) (by dx) (by dx)
    (by dy) (by dy) ⟨by dx, by intro u; simp [C]; omega,
      by rintro ⟨k, p, hk, hb⟩; simp only [pdW, upd] at hk; split at hk <;> simp at hk; subst hk;
         simp at hb⟩)
theorem hrs22 : s22.rs 1 = .untouched := by dy
theorem e24 : ReachP C D ⟨s24, pd24⟩ := by
  have h := StepP.ins (C := C) (D := D) ⟨s22, pdT⟩ (.inr 0) ⟨1, 3, w20.fld 1⟩ (by simp [pdT, pdW, upd])
  rw [ite_eq_left hrs22] at h
  exact .step e23 h
theorem hrs24 : s24.rs 1 = .moved 3 := by simp [s24, insP]
theorem e25 : ReachP C D ⟨s24, fun _ => none⟩ := by
  have h := StepP.ins (C := C) (D := D) ⟨s24, pd24⟩ (.inl 0) ⟨1, 4, s22.fld 1⟩ (by simp [pd24, pdT, upd])
  rw [ite_eq_right (by rw [hrs24]; simp)] at h
  have h' : upd pd24 (.inl 0) none = fun _ => none := pd25_none
  rw [h'] at h
  exact .step e24 h
theorem hp24 : s24.pc 0 false = .slow 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) := hp22
theorem rs26 : s26.rs = s24.rs := by
  simp only [s26, slSt]; rw [ite_eq_right (by rw [hrs24]; simp)]
theorem e26 : ReachP C D ⟨s26, fun _ => none⟩ :=
  .step e25 (base_easy rfl rfl e25 (Step.sl s24 0 false 2 0 1 (.ptr 2 2 2) 1 1 1 hp24) rfl rfl rfl
    rs26 (by intro t p hk; simp at hk))
theorem hp26 : s26.pc 0 false = .heal 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) (.ptr 3 2 1) := by dy
theorem e27 : ReachP C D ⟨s27, fun _ => none⟩ :=
  .step e26 (base_easy rfl rfl e26
    (Step.hl s26 0 false 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) (.ptr 3 2 1) hp26) rfl rfl rfl rfl
    (by intro t p hk; simp at hk))

/-- **Race witness** (variant (d+), F4 and F5). In the copy phase a worker and thread 0 copy
object 1 at the same time (two copies in flight, no claim); the worker installs; the thread's
install fails and its buffer 4 never becomes live; its slow path forwards to the winner 3
without pinning, and its heal stores 3 into P.f0. -/
theorem witnessRace :
    ReachP C D ⟨w20, fun _ => none⟩ ∧ w20.cp = .copy ∧ w20.rs 1 = .untouched ∧
    ReachP C D ⟨s22, pdT⟩ ∧ pdT (.inr 0) = some ⟨1, 3, w20.fld 1⟩ ∧
      pdT (.inl 0) = some ⟨1, 4, s22.fld 1⟩ ∧ s22.rs 1 = .untouched ∧
    ReachP C D ⟨s24, pd24⟩ ∧ s24.rs 1 = .moved 3 ∧ s24.fld 3 = w20.fld 1 ∧
    ReachP C D ⟨s24, fun _ => none⟩ ∧ ¬ s24.live 4 ∧
    ReachP C D ⟨s27, fun _ => none⟩ ∧ s27.rs 1 = .moved 3 ∧ s26.rs = s24.rs ∧
      s27.slot 0 1 = .ptr 3 2 1 ∧ s27.fld 2 0 = .ptr 3 2 1 :=
  ⟨e20, by dx, by dy, e23, by simp [pdT, pdW, upd], by simp [pdT, upd], hrs22, e24, hrs24,
    by simp [s24, insP], e25, by dy, e27, by rw [show s27.rs = s26.rs from rfl, rs26]; exact hrs24,
    rs26, by dy, by dy⟩

end

end WitnessDP
end Binman
