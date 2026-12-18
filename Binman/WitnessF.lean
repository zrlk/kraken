import Binman.CopyF
import Binman.WitnessDP

/-!
# Field-by-field copies: a torn copy, machine-checked

The run of `Binman/Witness.lean` up to the end of the H3 handshake (object 1 in the evacuation
set, P = 2 with P.f0 = P.f1 = 1, held by thread 0) is a run of the field-by-field model
(`ReachNC.liftF`). Then:

1. thread 0 loads P.f0 (a stale reference to 1) and, in its slow path, starts a copy of 1 into
   its buffer 3;
2. it reads field 0 of 1;
3. a handler on thread 0 loads P.f1 (also a stale reference to 1). Its slow path pins 1 (the
   only kind of pin allowed in the copy phase), it heals, and it stores into field 1 of 1;
4. the thread reads fields 1 to 7 of 1. Field 1 now holds the handler's store, which is not in
   the snapshot: the copy is torn;
5. the install finds the header pinned and discards the copy. Buffer 3 never becomes live, and
   the handler's store stays in 1.
-/

namespace Binman

open Classical

section
variable {C : Cfg} {D : Design}

/-- A base run that has not reached a copy phase is a run of the field-by-field model with no
copies in flight. -/
theorem ReachNC.liftF {s : St} (h : ReachNC C D s) :
    (∀ x, s.cop x = none) ∧ ReachF C D ⟨s, fun _ => none⟩ := by
  induction h with
  | init => exact ⟨fun _ => rfl, .init⟩
  | step _ hst hcp ih =>
    have hco := step_cop_nc hst hcp ih.1
    refine ⟨fun x => by rw [hco]; exact ih.1 x, .step ih.2 (StepF.base hst hco ?_ ?_ ?_ ?_)⟩
    · intro k p h; simp at h
    · intro t p h; simp at h
    · intro _ _ w; rfl
    · intro hc; exact absurd hc hcp

end

namespace WitnessF

open Witness WitnessDP

noncomputable section

/-- One copy in flight, by thread 0. -/
def one (P : PendF) : Cid → Option PendF := upd (fun _ => none) (.inl 0) (some P)

theorem one_eq {P : PendF} {k : Cid} {p : PendF} (h : one P k = some p) : k = .inl 0 ∧ p = P := by
  by_cases hk : k = .inl 0
  · subst hk; simp [one, upd] at h; exact ⟨rfl, h.symm⟩
  · simp [one, upd, hk] at h

/-- A read by thread 0. -/
theorem rd_one {s : St} {P : PendF} {f : Nat} (hn : P.rd f = none) (hf : f < C.nf) :
    StepF C D ⟨s, one P⟩ (rdL (.inl 0) P.x)
      ⟨s, one ⟨P.x, P.b, P.sn, upd P.rd f (some (s.fld P.x f))⟩⟩ := by
  have h := StepF.rd (C := C) (D := D) ⟨s, one P⟩ (.inl 0) P f (by simp [one]) hn hf
  simp only [one, upd_upd_same] at h ⊢
  exact h

/-- A base step of thread 0's handler, while the copy is in flight. -/
theorem bF {s s' : St} {l : Lbl} {P : PendF} (hst : Step C D s l s') (hco : s'.cop = s.cop)
    (hb : ¬ s'.live P.b) (hpc : s'.pc 0 false = s.pc 0 false) (hcp : s'.cp = s.cp)
    (hnp : noPin C s s') : StepF C D ⟨s, one P⟩ l ⟨s', one P⟩ := by
  refine StepF.base hst hco ?_ ?_ ?_ hnp
  · intro k p h; rw [(one_eq h).2]; exact hb
  · intro t p h; obtain ⟨he, _⟩ := one_eq h; cases he; exact hpc
  · intro h1 hn; exact absurd (hcp.trans h1) hn

def P0 : PendF := ⟨1, 3, s22.fld 1, fun _ => none⟩
def P1 : PendF := ⟨1, 3, s22.fld 1, upd P0.rd 0 (some (s22.fld 1 0))⟩
def x3 : St := ldSt s22 0 true 2 1 2 (s22.slot 0 0)
def x4 : St := slSt C x3 0 true 2 1 2 (.ptr 2 2 2) 1 1 1
def x5 : St := hlSt x4 0 true 2 1 2 (.ptr 1 1 1) (.ptr 1 2 1)
def x6 : St := { x5 with fld := upd x5.fld 1 (upd (x5.fld 1) 1 (x5.slot 0 0)) }
def rdP (P : PendF) (f : Nat) : PendF := ⟨P.x, P.b, P.sn, upd P.rd f (some (x6.fld P.x f))⟩
def P8 : PendF := rdP (rdP (rdP (rdP (rdP (rdP (rdP P1 1) 2) 3) 4) 5) 6) 7

macro "fx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR_eq,
  fwdOf_moved, fwdOf_untouched, fwdOf_pinned, fwdOf_ite, healR_null, healR_ptr', upd, init, C, D,
  alSt, ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, trSt, chSt, pinSet, pushSet, isMark,
  colOf, good_null, good_ptr, healR_ite, good_ite, ite_eq', upd_upd_same, upd_upd_swap, w1,
  w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, s22,
  x3, x4, x5, x6, P0, P1, rdP, P8, getF])

macro "fy" : tactic => `(tactic| (fx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem v0 : ReachF C D ⟨w20, fun _ => none⟩ := (ReachNC.liftF n20).2

theorem v1 : ReachF C D ⟨s22, fun _ => none⟩ :=
  .step v0 (StepF.base (Step.ld w20 0 false 0 0 1 2 2 2 (by fx) (by fx) (by fx) (by fx))
    (by dsimp only [s22, ldSt]; split <;> rfl) (fun _ _ h => by simp at h)
    (fun _ _ h => by simp at h) (fun _ _ _ => rfl)
    (noPin_rsF (by dsimp only [s22, ldSt]; split <;> rfl)))

theorem v2 : ReachF C D ⟨s22, one P0⟩ :=
  .step v1 (StepF.tcp _ 0 2 0 1 (.ptr 2 2 2) 1 1 1 3 hp22 rfl (by fx) (by fx) (by fy) (by fy)
    ⟨by simp only [SF.abs]; fx, by intro u; simp [C]; omega, by rintro ⟨k, p, hk, _⟩; simp [SF.abs, absPd] at hk⟩)

theorem v3 : ReachF C D ⟨s22, one P1⟩ := .step v2 (rd_one (by simp [P0]) (by simp [C]))

theorem hp3 : x3.pc 0 true = .slow 2 1 2 (.ptr 2 2 2) (.ptr 1 1 1) := by fy
theorem pc3 : x3.pc 0 false = s22.pc 0 false := by fy

theorem v4 : ReachF C D ⟨x3, one P1⟩ :=
  .step v3 (bF (Step.ld s22 0 true 0 1 2 2 2 2 (by fy) (by fx) (by fx) (by fy))
    (by dsimp only [x3, ldSt]; split <;> rfl) (by fy) pc3
    (by dsimp only [x3, ldSt]; split <;> rfl)
    (noPin_rsF (by dsimp only [x3, ldSt]; split <;> rfl)))

theorem v5 : ReachF C D ⟨x4, one P1⟩ :=
  .step v4 (bF (Step.sl x3 0 true 2 1 2 (.ptr 2 2 2) 1 1 1 hp3) rfl (by fy) (by fy) rfl
    (by
      intro _ a hu hpin
      by_cases ha : a = 1
      · subst ha; exact ⟨0, 2, 1, 2, .ptr 2 2 2, 1, 1, hp3, rfl⟩
      · have : x4.rs a = x3.rs a := by simp only [x4, slSt]; split <;> simp [upd, ha]
        rw [this, hu] at hpin; cases hpin))

theorem hrs4 : x4.rs 1 = .pinned := by fy
theorem hp4 : x4.pc 0 true = .heal 2 1 2 (.ptr 2 2 2) (.ptr 1 1 1) (.ptr 1 2 1) := by fy

theorem v6 : ReachF C D ⟨x5, one P1⟩ :=
  .step v5 (bF (Step.hl x4 0 true 2 1 2 (.ptr 2 2 2) (.ptr 1 1 1) (.ptr 1 2 1) hp4) rfl (by fy)
    (by fy) rfl (noPin_rsF rfl))

theorem v7 : ReachF C D ⟨x6, one P1⟩ :=
  .step v6 (bF (Step.st x5 0 true 2 1 0 1 2 1 (by fy) (by fy) (by fy) (by fy) (by simp [C])) rfl
    (by fy) rfl rfl (noPin_rsF rfl))

theorem v8 : ReachF C D ⟨x6, one P8⟩ := by
  have r1 := ReachF.step v7 (rd_one (s := x6) (P := P1) (f := 1) (by fy) (by simp [C]))
  have r2 := ReachF.step r1 (rd_one (s := x6) (f := 2) (by fy) (by simp [C]))
  have r3 := ReachF.step r2 (rd_one (s := x6) (f := 3) (by fy) (by simp [C]))
  have r4 := ReachF.step r3 (rd_one (s := x6) (f := 4) (by fy) (by simp [C]))
  have r5 := ReachF.step r4 (rd_one (s := x6) (f := 5) (by fy) (by simp [C]))
  have r6 := ReachF.step r5 (rd_one (s := x6) (f := 6) (by fy) (by simp [C]))
  have r7 := ReachF.step r6 (rd_one (s := x6) (f := 7) (by fy) (by simp [C]))
  exact r7

theorem hall8 : ∀ f, f < C.nf → P8.rd f ≠ none := by
  intro f hf
  have hf' : f < 8 := hf
  match f, hf' with
  | 0, _ => fy
  | 1, _ => fy
  | 2, _ => fy
  | 3, _ => fy
  | 4, _ => fy
  | 5, _ => fy
  | 6, _ => fy
  | 7, _ => fy

theorem hrs6 : x6.rs 1 = .pinned := hrs4

theorem v9 : ReachF C D ⟨x6, fun _ => none⟩ := by
  have h := StepF.ins (C := C) (D := D) ⟨x6, one P8⟩ (.inl 0) P8 (by simp [one]) hall8
  have hx : P8.x = 1 := by simp [P8, rdP, P1]
  rw [ite_eq_right (by rw [hx, hrs6]; simp)] at h
  have e : upd (one P8) (.inl 0) none = fun _ => none := by
    funext k; by_cases hk : k = .inl 0 <;> simp [one, upd, hk]
  rw [e] at h
  exact .step v8 h

/-- **Torn copy witness** (field-by-field copies, F4 and F5). In the copy phase thread 0 starts
a copy of object 1 and reads its field 0. Its handler then pins 1 (through its slow path) and
stores into field 1. The thread reads the remaining fields, so its complete copy holds the
handler's store in field 1 but the snapshot's field 0: the copy is torn (it differs from the
object at the start). The install finds the header pinned and discards the copy: buffer 3
never becomes live, and the store stays in 1. -/
theorem witnessTorn :
    ReachF C D ⟨s22, one P1⟩ ∧ P1.rd 0 = some (s22.fld 1 0) ∧ s22.rs 1 = .untouched ∧
    ReachF C D ⟨x6, one P8⟩ ∧ x4.rs 1 = .pinned ∧ x6.fld 1 1 = .ptr 2 2 2 ∧
      (∀ f, f < C.nf → P8.rd f ≠ none) ∧ getF P8 1 = .ptr 2 2 2 ∧ P8.sn 1 = .null ∧
      getF P8 ≠ P8.sn ∧
    ReachF C D ⟨x6, fun _ => none⟩ ∧ x6.rs 1 = .pinned ∧ ¬ x6.live 3 :=
  ⟨v3, by simp [P1, upd], by fy, v8, hrs4, by fy, hall8, by fy, by fy,
    fun h => by have := congrFun h 1; revert this; fy, v9, hrs6, by fy⟩

end

end WitnessF
end Binman
