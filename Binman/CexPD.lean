import Binman.WitnessDP

/-!
# Variant (d+): guards PD2 and PD3 are needed

`StepQ d2 d3` is (d+) (`StepP`) with guard PD2 dropped when `d2 = true` (a thread may leave its
slow path while its install is still in flight) and guard PD3 dropped when `d3 = true` (the copy
phase may end while a worker's copy is in flight). Every other guard of (d+) is kept: buffers are
not handed out (PD1), pins after the H3 handshake come only from handlers (PD4), copies start
only in the copy phase, from an untouched, marked object of the evacuation set. With both
switches off it is (d+) exactly (`reachQ_ff`).

Each run below drops one guard and keeps the other. Both runs start from the race of
`Binman/WitnessDP.lean` (one thread, one CPU, object 1 in the evacuation set, P = 2):

* **PD2 dropped** (`CexPD.pd2_needed`). The worker copies 1 into 3, the thread copies 1 into 4
  in its slow path, and the worker installs first. The thread's install is still in flight
  when its slow path moves on.
* **PD3 dropped** (`CexPD.pd3_needed`). The worker copies 1 into 4 and the thread copies 1
  into 3. The thread installs first, and the copy phase ends while the worker's install is
  still in flight.

From that point both runs are the same. The copy phase ends, and cycle 2 marks and then
chooses nothing to evacuate. Nothing reaches address 1, so choose frees it and resets its
header to untouched. The thread allocates a new object at address 1. The install that was
left in flight then finds the header untouched and moves address 1 to buffer 4, which holds
the fields of the old object. This is an ABA on the header across cycles.

The thread then stores into its new object at address 1. This violates T1, because the
address is moved. At the next H3 the thread's reference is healed to 4, and a load through it
returns the field without the store.
-/

namespace Binman

open Classical

section
variable (C : Cfg) (D : Design)

/-- (d+) with guard PD2 dropped (`d2`) and guard PD3 dropped (`d3`). -/
inductive StepQ (d2 d3 : Bool) : SP → Lbl → SP → Prop
  | base {S : SP} {l : Lbl} {s' : St} :
      Step C D S.s l s' → s'.cop = S.s.cop →
      (∀ k p, S.pd k = some p → ¬ s'.live p.b) →
      (∀ t p, S.pd (.inl t) = some p → d2 = false → s'.pc t false = S.s.pc t false) →
      (d3 = false → S.s.cp = .copy → s'.cp ≠ .copy → ∀ w, S.pd (.inr w) = none) →
      noPin C S.s s' →
      StepQ d2 d3 S l ⟨s', S.pd⟩
  | tcp (S : SP) (t a f j : Nat) (sr : Ref) (x e o b : Nat) :
      S.s.pc t false = .slow a f j sr (.ptr x e o) → S.pd (.inl t) = none →
      S.s.cp = .copy → S.s.ev (C.reg x) → S.s.mark x → S.s.rs x = .untouched → S.fresh C b →
      StepQ d2 d3 S { mu := fun y => y = x, hd := fun y => y = x }
        ⟨S.s, upd S.pd (.inl t) (some ⟨x, b, S.s.fld x⟩)⟩
  | wcp (S : SP) (w x b : Nat) :
      S.pd (.inr w) = none →
      S.s.cp = .copy → S.s.ev (C.reg x) → S.s.mark x → S.s.rs x = .untouched → S.fresh C b →
      StepQ d2 d3 S { co := fun y => y = x, hd := fun y => y = x }
        ⟨S.s, upd S.pd (.inr w) (some ⟨x, b, S.s.fld x⟩)⟩
  | ins (S : SP) (k : Cid) (p : Pend) :
      S.pd k = some p →
      StepQ d2 d3 S { hd := fun y => y = p.x }
        (if S.s.rs p.x = .untouched then ⟨insP S.s p.x p.b p.sn, upd S.pd k none⟩
         else ⟨S.s, upd S.pd k none⟩)

inductive ReachQ (d2 d3 : Bool) : SP → Prop
  | init : ReachQ d2 d3 ⟨init, fun _ => none⟩
  | step {S S' : SP} {l : Lbl} : ReachQ d2 d3 S → StepQ C D d2 d3 S l S' → ReachQ d2 d3 S'

variable {C D}

theorem StepP.toQ {d2 d3 : Bool} {S S' : SP} {l : Lbl} (h : StepP C D S l S') :
    StepQ C D d2 d3 S l S' := by
  cases h with
  | base hst hco hb hpc hrd hnp =>
    exact .base hst hco hb (fun t p hk _ => hpc t p hk) (fun _ => hrd) hnp
  | tcp t a f j sr x e o b h1 h2 h3 h4 h5 h6 h7 => exact .tcp _ t a f j sr x e o b h1 h2 h3 h4 h5 h6 h7
  | wcp w x b h1 h2 h3 h4 h5 h6 => exact .wcp _ w x b h1 h2 h3 h4 h5 h6
  | ins k p h1 => exact .ins _ k p h1

theorem StepQ.toP {S S' : SP} {l : Lbl} (h : StepQ C D false false S l S') :
    StepP C D S l S' := by
  cases h with
  | base hst hco hb hpc hrd hnp =>
    exact .base hst hco hb (fun t p hk => hpc t p hk rfl) (hrd rfl) hnp
  | tcp t a f j sr x e o b h1 h2 h3 h4 h5 h6 h7 => exact .tcp _ t a f j sr x e o b h1 h2 h3 h4 h5 h6 h7
  | wcp w x b h1 h2 h3 h4 h5 h6 => exact .wcp _ w x b h1 h2 h3 h4 h5 h6
  | ins k p h1 => exact .ins _ k p h1

theorem ReachP.toQ {d2 d3 : Bool} {S : SP} (h : ReachP C D S) : ReachQ C D d2 d3 S := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact .step ih hs.toQ

/-- With both guards kept, `StepQ` is (d+). -/
theorem reachQ_ff {S : SP} : ReachQ C D false false S ↔ ReachP C D S := by
  constructor
  · intro h
    induction h with
    | init => exact .init
    | step _ hs ih => exact .step ih hs.toP
  · exact ReachP.toQ

theorem noPin_rs {s s' : St} (h : s'.rs = s.rs) : noPin C s s' := by
  intro _ a hu hp; rw [h, hu] at hp; cases hp

theorem noPin_cp {s s' : St} (h : s.cp ≠ .copy) : noPin C s s' := fun hc => absurd hc h

/-- A base step with no copy in flight. -/
theorem bq0 {d2 d3 : Bool} {s s' : St} {l : Lbl} (hst : Step C D s l s') (hco : s'.cop = s.cop)
    (hnp : noPin C s s') : StepQ C D d2 d3 ⟨s, fun _ => none⟩ l ⟨s', fun _ => none⟩ :=
  StepQ.base hst hco (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
    (fun _ _ _ _ => rfl) hnp

end

namespace CexPD

open Witness WitnessDP

noncomputable section

/-- One copy in flight, of object 1 into buffer 4, by copier `k`. -/
def pdk (k : Cid) : Cid → Option Pend := upd (fun _ => none) k (some ⟨1, 4, w20.fld 1⟩)

theorem pdk_eq {k k' : Cid} {p : Pend} (h : pdk k k' = some p) : k' = k ∧ p.b = 4 := by
  by_cases hk : k' = k
  · subst hk; simp [pdk, upd] at h; exact ⟨rfl, by subst h; rfl⟩
  · simp [pdk, upd, hk] at h

theorem pdk_clear (k : Cid) : upd (pdk k) k none = fun _ => none := by
  funext k'; by_cases h : k' = k <;> simp [pdk, upd, h]

/-- A base step while the one copy is in flight: the switch of the dropped guard covers the
copier. -/
theorem bq {d2 d3 : Bool} {k : Cid} {s s' : St} {l : Lbl}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hst : Step C D s l s') (hco : s'.cop = s.cop) (h4 : ¬ s'.live 4) (hnp : noPin C s s') :
    StepQ C D d2 d3 ⟨s, pdk k⟩ l ⟨s', pdk k⟩ := by
  refine StepQ.base hst hco ?_ ?_ ?_ hnp
  · intro k' p h; rw [(pdk_eq h).2]; exact h4
  · intro t p h hd; have := H2 t (pdk_eq h).1.symm; rw [hd] at this; cases this
  · intro hd _ _ w
    cases h : pdk k (.inr w) with
    | none => exact h
    | some p => have := H3 w (pdk_eq h).1.symm; rw [hd] at this; cases this

theorem hfld : s22.fld = w20.fld := by dsimp only [s22, ldSt]; split <;> rfl

-- the common tail: end of the copy phase; the thread drops its roots; cycle 2 marks nothing;
-- choose frees address 1; the thread allocates a new object there
def u3 : St := { s27 with cp := .done }
def u4 : St := { u3 with slot := upd u3.slot 0 (upd (u3.slot 0) 0 .null) }
def u5 : St := { u4 with slot := upd u4.slot 0 (upd (u4.slot 0) 1 .null) }
def u6 : St := { u5 with ep := u5.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def u7 : St := ckSt C u6 0 (fun _ => False)
def u8 : St := { u7 with cp := .trace }
def u9 : St := { u8 with q := fun x => u8.q x ∨ u8.buf 0 x, buf := upd u8.buf 0 (fun _ => False) }
def u10 : St := { u9 with rstage := 1, r0 := u9.cnt, rc0 := u9.ccnt,
                          rack := fun _ => False, rbuf := fun _ => False }
def u11 : St := { u10 with rbuf := upd u10.rbuf 0 True }
def u12 : St := { u11 with rstage := 2 }
def u13 : St := { u12 with rack := upd u12.rack 0 True }
def u14 : St := { u13 with cp := .ended, rstage := 0 }
def u15 : St := chSt C u14 (fun _ => False)
def u16 : St := alSt C D u15 0 3 1
def u17 : St := insP u16 1 4 (w20.fld 1)
def u18 : St := { u17 with fld := upd u17.fld 1 (upd (u17.fld 1) 0 (u17.slot 0 3)) }
def u19 : St := { u18 with ep := u18.ep + 1, cp := .h3wait, q := fun _ => False,
                           buf := fun _ _ => False }
def u20 : St := ckSt C u19 0 (fun _ => False)
def u21 : St := ldSt u20 0 false 4 0 5 (u20.slot 0 3)

macro "zx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR_eq,
  fwdOf_moved, fwdOf_untouched, fwdOf_pinned, fwdOf_ite, healR_null, healR_ptr', upd, init, C, D,
  alSt, ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, trSt, chSt, pinSet, pushSet, isMark,
  colOf, good_null, good_ptr, healR_ite, good_ite, ite_eq', upd_upd_same, upd_upd_swap, insP, w1,
  w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, s22, s24,
  s26, s27, pdk, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19,
  u20, u21])

macro "zy" : tactic => `(tactic| (zx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem q11 : ∀ x, ¬ u11.q x := by
  intro x
  zy

theorem cp9 : u9.cp = .trace := by zx
theorem rs9 : u9.rstage = 0 := by zx
theorem lv10 : ¬ u10.live 4 := by zx

theorem hrs16 : u16.rs 1 = .untouched := by zy
theorem hrs17 : u17.rs 1 = .moved 4 := by simp [u17, insP]

/-- The store into the new object at address 1. -/
theorem st18 (d2 d3 : Bool) :
    StepQ C D d2 d3 ⟨u17, fun _ => none⟩ { mu := fun y => y = 1 } ⟨u18, fun _ => none⟩ :=
  bq0 (Step.st u17 0 false 3 0 3 1 3 3 (by zx) (by zx) (by zx) (by zy) (by zx)) rfl
    (noPin_cp (by zx))

-- the steps of the tail
theorem t1 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨s24, pdk k⟩) : ReachQ C D d2 d3 ⟨s26, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.sl s24 0 false 2 0 1 (.ptr 2 2 2) 1 1 1 hp24) rfl (by zx)
      (noPin_rs rs26))

theorem t2 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨s26, pdk k⟩) : ReachQ C D d2 d3 ⟨s27, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.hl s26 0 false 2 0 1 (.ptr 2 2 2) (.ptr 1 1 1) (.ptr 3 2 1) hp26)
      rfl (by zx) (noPin_rs rfl))

theorem t3 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨s27, pdk k⟩) : ReachQ C D d2 d3 ⟨u3, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.rd s27 (by zx) (by zy) (by zy)) rfl (by zx) (noPin_rs rfl))

theorem t4 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u3, pdk k⟩) : ReachQ C D d2 d3 ⟨u4, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.nul u3 0 false 0 (by zx) (by zx)) rfl (by zx) (noPin_rs rfl))

theorem t5 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u4, pdk k⟩) : ReachQ C D d2 d3 ⟨u5, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.nul u4 0 false 1 (by zx) (by zx)) rfl (by zx) (noPin_rs rfl))

theorem t6 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u5, pdk k⟩) : ReachQ C D d2 d3 ⟨u6, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.h1 u5 (by zx) ⟨lt1 (by zx), lt1 (by zx)⟩ (by zy)) rfl (by zx)
      (noPin_cp (by zx)))

theorem t7 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u6, pdk k⟩) : ReachQ C D d2 d3 ⟨u7, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.ck u6 0 (fun _ => False) (by zx) (by zx) (by zx) (by zx) (by zx)
      (by zx) (by zx) (lt1 (by zx))) (by simp [u7]) (by zx) (noPin_cp (by zx)))

theorem t8 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u7, pdk k⟩) : ReachQ C D d2 d3 ⟨u8, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.h1c u7 (by zx) ⟨lt1 (by zx), lt1 (by zx)⟩) rfl (by zx)
      (noPin_cp (by zx)))

theorem t9 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u8, pdk k⟩) : ReachQ C D d2 d3 ⟨u9, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.fl u8 0 (by zx)) rfl (by zx) (noPin_cp (by zx)))

theorem t10 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u9, pdk k⟩) : ReachQ C D d2 d3 ⟨u10, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.rS u9 cp9 rs9) rfl lv10 (noPin_cp (by rw [cp9]; simp)))

theorem t11 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u10, pdk k⟩) : ReachQ C D d2 d3 ⟨u11, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.rB5 u10 0 (by zx) (by zx) (by zx) (by zx)) rfl (by zx)
      (noPin_cp (by zx)))

theorem t12 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u11, pdk k⟩) : ReachQ C D d2 d3 ⟨u12, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.rQ5 u11 (by zx) (by zx) (lt1 (by zx)) q11 (lt1 (by zx))) rfl
      (by zx) (noPin_cp (by zx)))

theorem t13 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u12, pdk k⟩) : ReachQ C D d2 d3 ⟨u13, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.rA5 u12 0 (by zx) (by zx) (by zx) (by zx)) rfl (by zx)
      (noPin_cp (by zx)))

theorem t14 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u13, pdk k⟩) : ReachQ C D d2 d3 ⟨u14, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.rE5 u13 (by zx) (by zx) (lt1 (by zx)) (lt1 (by zx)) (by zx)
      (by zx)) rfl (by zx) (noPin_cp (by zx)))

theorem t15 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u14, pdk k⟩) : ReachQ C D d2 d3 ⟨u15, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.ch u14 (fun _ => False) (by zx) (by zx) (by simp)) rfl (by zx)
      (noPin_cp (by zx)))

theorem t16 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u15, pdk k⟩) : ReachQ C D d2 d3 ⟨u16, pdk k⟩ :=
    .step hq (bq H2 H3 (Step.al u15 0 3 1 (by zx) (by zx) (by zy)
      (by intro u; simp [C]; omega)) rfl (by zx) (noPin_cp (by zx)))

theorem t17 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u16, pdk k⟩) : ReachQ C D d2 d3 ⟨u17, fun _ => none⟩ := by
    have h := StepQ.ins (C := C) (D := D) (d2 := d2) (d3 := d3) ⟨u16, pdk k⟩ k
      ⟨1, 4, w20.fld 1⟩ (by simp [pdk, upd])
    rw [ite_eq_left hrs16, pdk_clear] at h
    exact .step hq h

theorem t19 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u18, fun _ => none⟩) : ReachQ C D d2 d3 ⟨u19, fun _ => none⟩ :=
    .step hq (bq0 (Step.h3 u18 (by zx) ⟨lt1 (by zx), lt1 (by zx)⟩) rfl (noPin_cp (by zx)))

theorem t20 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u19, fun _ => none⟩) : ReachQ C D d2 d3 ⟨u20, fun _ => none⟩ :=
    .step hq (bq0 (Step.ck u19 0 (fun _ => False) (by zx) (by zx) (by zx) (by zx) (by zx)
      (by zx) (by zx) (lt1 (by zx))) (by simp [u20]) (noPin_cp (by zx)))

theorem t21 {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (hq : ReachQ C D d2 d3 ⟨u20, fun _ => none⟩) : ReachQ C D d2 d3 ⟨u21, fun _ => none⟩ :=
    .step hq (bq0 (Step.ld u20 0 false 3 0 5 4 4 3 (by zx) (by zx) (by zx) (by zy))
      (by simp only [u21]; dsimp only [ldSt]; split <;> rfl) (noPin_cp (by zx)))

/-- The common tail, from the copy left in flight by copier `k`. -/
theorem tail {d2 d3 : Bool} {k : Cid}
    (H2 : ∀ t, k = .inl t → d2 = true) (H3 : ∀ w, k = .inr w → d3 = true)
    (h0 : ReachQ C D d2 d3 ⟨s24, pdk k⟩) :
    ReachQ C D d2 d3 ⟨u16, pdk k⟩ ∧ ReachQ C D d2 d3 ⟨u17, fun _ => none⟩ ∧
      ReachQ C D d2 d3 ⟨u21, fun _ => none⟩ := by
  have g1 := t1 H2 H3 h0
  have g2 := t2 H2 H3 g1
  have g3 := t3 H2 H3 g2
  have g4 := t4 H2 H3 g3
  have g5 := t5 H2 H3 g4
  have g6 := t6 H2 H3 g5
  have g7 := t7 H2 H3 g6
  have g8 := t8 H2 H3 g7
  have g9 := t9 H2 H3 g8
  have g10 := t10 H2 H3 g9
  have g11 := t11 H2 H3 g10
  have g12 := t12 H2 H3 g11
  have g13 := t13 H2 H3 g12
  have g14 := t14 H2 H3 g13
  have g15 := t15 H2 H3 g14
  have g16 := t16 H2 H3 g15
  have g17 := t17 H2 H3 g16
  have g18 : ReachQ C D d2 d3 ⟨u18, fun _ => none⟩ := .step g17 (st18 d2 d3)
  have g19 := t19 H2 H3 g18
  have g20 := t20 H2 H3 g19
  have g21 := t21 H2 H3 g20
  exact ⟨g16, g17, g21⟩

/-- The facts of the tail that do not depend on which guard was dropped: address 1 holds a new
object (another identity) when the stale install moves it to 4, which holds the old object's
fields; the store into the new object is not in 4; after the next H3 the thread's reference
is healed to 4 and its load of field 0 returns null, not the stored reference. -/
theorem tail_facts :
    u16.cp = .chosen ∧ u16.live 1 ∧ ¬ u16.ev (C.reg 1) ∧ u16.rs 1 = .untouched ∧
    u16.oid 1 ≠ w20.oid 1 ∧
    u17.rs 1 = .moved 4 ∧ u17.fld 4 = w20.fld 1 ∧
    u18.fld 1 0 = u17.slot 0 3 ∧ u17.slot 0 3 ≠ .null ∧ u18.fld 4 0 = .null ∧
    u20.slot 0 3 = .ptr 4 4 3 ∧ u21.slot 0 5 = .null :=
  ⟨by zx, by zx, by zx, hrs16, by zy, hrs17, by simp [u17, insP], by zy, by zy, by zy, by zy,
    by zy⟩

-- PD2 dropped: the thread's copy (into 4) is in flight when its slow path moves on
theorem g24 : ReachQ C D true false ⟨s24, pdk (.inl 0)⟩ := by
  have e : pd24 = pdk (.inl 0) := by
    funext k'
    cases k' with
    | inl t => by_cases ht : t = 0 <;> simp [pd24, pdT, pdW, pdk, upd, ht, hfld]
    | inr w => by_cases hw : w = 0 <;> simp [pd24, pdT, pdW, pdk, upd, hw]
  rw [← e]; exact e24.toQ

/-- **PD2 is needed.** Drop PD2 and keep every other guard of (d+), including PD3. A thread's
losing copy, still in flight after its slow path moved on, installs into the next cycle's
header of address 1, which now holds a new object. The thread's store into that object
violates T1 (the address is moved), and the thread's next load through the healed reference
returns the field of the stale copy. -/
theorem pd2_needed :
    ReachQ C D true false ⟨s24, pdk (.inl 0)⟩ ∧ s27.pc 0 false = .idle ∧
    ReachQ C D true false ⟨u16, pdk (.inl 0)⟩ ∧
    ReachQ C D true false ⟨u17, fun _ => none⟩ ∧ u17.rs 1 = .moved 4 ∧
    StepQ C D true false ⟨u17, fun _ => none⟩ { mu := fun y => y = 1 } ⟨u18, fun _ => none⟩ ∧
    ReachQ C D true false ⟨u21, fun _ => none⟩ :=
  have T := tail (fun _ _ => rfl) (fun _ h => by cases h) g24
  ⟨g24, by zy, T.1, T.2.1, hrs17, st18 true false, T.2.2⟩

theorem T1_fails_pd2 :
    ¬ (∀ S l S' a, ReachQ C D true false S → StepQ C D true false S l S' → l.mu a →
        ¬ S.s.moved a) :=
  fun h => h _ _ _ 1 pd2_needed.2.2.2.1 (st18 true false) rfl ⟨4, hrs17⟩

-- PD3 dropped: the worker's copy (into 4) is in flight when the copy phase ends
def pd23 : Cid → Option Pend := upd (pdk (.inr 0)) (.inl 0) (some ⟨1, 3, s22.fld 1⟩)

theorem f21 : ReachQ C D false true ⟨w20, pdk (.inr 0)⟩ :=
  .step (e20.toQ) (StepQ.wcp _ 0 1 4 rfl (by zx) (by zx) (by zy) (by zy)
    ⟨by zx, by intro u; simp [C]; omega, by rintro ⟨k, p, hk, _⟩; simp at hk⟩)

theorem f22 : ReachQ C D false true ⟨s22, pdk (.inr 0)⟩ :=
  .step f21 (bq (fun _ h => by cases h) (fun _ _ => rfl)
    (Step.ld w20 0 false 0 0 1 2 2 2 (by zx) (by zx) (by zx) (by zx))
    (by dsimp only [s22, ldSt]; split <;> rfl) (by zx)
    (noPin_rs (by dsimp only [s22, ldSt]; split <;> rfl)))

theorem f23 : ReachQ C D false true ⟨s22, pd23⟩ :=
  .step f22 (StepQ.tcp _ 0 2 0 1 (.ptr 2 2 2) 1 1 1 3 hp22 (by simp [pdk, upd]) (by zx) (by zx)
    (by zy) (by zy) ⟨by zx, by intro u; simp [C]; omega,
      by rintro ⟨k, p, hk, hb⟩; have := (pdk_eq hk).2; omega⟩)

theorem f24 : ReachQ C D false true ⟨s24, pdk (.inr 0)⟩ := by
  have h := StepQ.ins (C := C) (D := D) (d2 := false) (d3 := true) ⟨s22, pd23⟩ (.inl 0)
    ⟨1, 3, s22.fld 1⟩ (by simp [pd23, upd])
  rw [ite_eq_left hrs22] at h
  have e : (⟨insP s22 1 3 (s22.fld 1), upd pd23 (.inl 0) none⟩ : SP) = ⟨s24, pdk (.inr 0)⟩ := by
    simp only [SP.mk.injEq]
    constructor
    · rw [hfld]; rfl
    · funext k'
      cases k' with
      | inl t => by_cases ht : t = 0 <;> simp [pd23, pdk, upd, ht]
      | inr w => by_cases hw : w = 0 <;> simp [pd23, pdk, upd, hw]
  rw [← e]; exact .step f23 h

/-- **PD3 is needed.** Drop PD3 and keep every other guard of (d+), including PD2. A worker's
losing copy, still in flight when the copy phase ends, installs into the next cycle's header
of address 1, as in `pd2_needed`. -/
theorem pd3_needed :
    ReachQ C D false true ⟨s24, pdk (.inr 0)⟩ ∧ s24.rs 1 = .moved 3 ∧ u3.cp = .done ∧
    ReachQ C D false true ⟨u16, pdk (.inr 0)⟩ ∧
    ReachQ C D false true ⟨u17, fun _ => none⟩ ∧ u17.rs 1 = .moved 4 ∧
    StepQ C D false true ⟨u17, fun _ => none⟩ { mu := fun y => y = 1 } ⟨u18, fun _ => none⟩ ∧
    ReachQ C D false true ⟨u21, fun _ => none⟩ :=
  have T := tail (fun _ h => by cases h) (fun _ _ => rfl) f24
  ⟨f24, hrs24, by zx, T.1, T.2.1, hrs17, st18 false true, T.2.2⟩

theorem T1_fails_pd3 :
    ¬ (∀ S l S' a, ReachQ C D false true S → StepQ C D false true S l S' → l.mu a →
        ¬ S.s.moved a) :=
  fun h => h _ _ _ 1 pd3_needed.2.2.2.2.1 (st18 false true) rfl ⟨4, hrs17⟩

end

end CexPD
end Binman
