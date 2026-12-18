import Binman.ThmMW
import Binman.WitnessFS

/-!
# Non-vacuity of several tracing workers

Design: F4, F5 and `fs` on, two workers. The heap and the first cycle's start are those of
`WitnessFS` (one thread, one CPU, O = address 1, P = address 2, P.f0 = P.f1 = O stored before
the first cycle). The checkpoint pushes both O and P; the collector flushes the buffer into the
queue. Worker 0 claims P and worker 1 claims O: **two field-by-field scans are open at once**.
The two scans interleave field by field: worker 0 heals the stale P.f0 (a push, counted in
worker 0's counter), worker 1 reads O's null fields, and so on. Both scans end, the final round
reads the collector's and both workers' counters, and marking ends with both objects marked.
-/

namespace Binman
namespace WitnessFS

open Classical
open Witness (ite_eq' healR_ite good_ite healR_null healR_ptr' good_null good_ptr upd_upd_same
  upd_upd_swap fwdR_eq fwdOf_moved fwdOf_untouched fwdOf_pinned fwdOf_ite lt1)

noncomputable section

-- the first cycle's start, as base steps of the system with two workers
def W0 : SW := initMW
def W1 : SW := { W0 with s := z1, cb := 0 }
def W2 : SW := { W1 with s := z2, cb := 0 }
def W3 : SW := { W2 with s := z3, cb := 0 }
def W4 : SW := { W3 with s := z4, cb := 0 }
def W5 : SW := { W4 with s := z5, cb := 0 }
def W6 : SW := { W5 with s := z6, cb := 0 }
def W7 : SW := { W6 with s := z7, cb := 0 }
def W8 : SW := { W7 with s := z8, cb := 0 }
-- worker 0 claims P, worker 1 claims O
def W9 : SW := if W8.s.mark 2 then { W8 with s := { W8.s with q := upd W8.s.q 2 False } }
  else { W8 with ws := upd W8.ws 0 ({ W8.view 0 with sc := some 2, sd := fun _ => False } : St).getW }
def W10 : SW := if W9.s.mark 1 then { W9 with s := { W9.s with q := upd W9.s.q 1 False } }
  else { W9 with ws := upd W9.ws 1 ({ W9.view 1 with sc := some 1, sd := fun _ => False } : St).getW }
-- interleaved field by field
def W11 : SW := { W10 with ws := upd W10.ws 0 ({ W10.view 0 with cr := some (0, W10.s.fld 2 0) } : St).getW }
def W12 : SW := { W11 with ws := upd W11.ws 1 ({ W11.view 1 with cr := some (0, W11.s.fld 1 0) } : St).getW }
def W13 : SW := { W12 with s := (scC (W12.view 0) 2 0 (.ptr 1 0 1)).setW W12.s.getW
                           ws := upd W12.ws 0 (scC (W12.view 0) 2 0 (.ptr 1 0 1)).getW
                           wc := if (Ref.ptr 1 0 1).good W12.s.ep = false ∧ W12.s.fld 2 0 = .ptr 1 0 1
                                 then upd W12.wc 0 (W12.wc 0 + 1) else W12.wc }
def W14 : SW := { W13 with s := (scC (W13.view 1) 1 0 .null).setW W13.s.getW
                           ws := upd W13.ws 1 (scC (W13.view 1) 1 0 .null).getW
                           wc := if Ref.null.good W13.s.ep = false ∧ W13.s.fld 1 0 = .null
                                 then upd W13.wc 1 (W13.wc 1 + 1) else W13.wc }
def W15 : SW := { W14 with ws := upd W14.ws 0 ({ W14.view 0 with cr := some (1, W14.s.fld 2 1) } : St).getW }
def W16 : SW := { W15 with ws := upd W15.ws 1 ({ W15.view 1 with cr := some (1, W15.s.fld 1 1) } : St).getW }
def W17 : SW := { W16 with s := (scC (W16.view 0) 2 1 (.ptr 1 0 1)).setW W16.s.getW
                           ws := upd W16.ws 0 (scC (W16.view 0) 2 1 (.ptr 1 0 1)).getW
                           wc := if (Ref.ptr 1 0 1).good W16.s.ep = false ∧ W16.s.fld 2 1 = .ptr 1 0 1
                                 then upd W16.wc 0 (W16.wc 0 + 1) else W16.wc }
def W18 : SW := { W17 with s := (scC (W17.view 1) 1 1 .null).setW W17.s.getW
                           ws := upd W17.ws 1 (scC (W17.view 1) 1 1 .null).getW
                           wc := if Ref.null.good W17.s.ep = false ∧ W17.s.fld 1 1 = .null
                                 then upd W17.wc 1 (W17.wc 1 + 1) else W17.wc }
-- both scans end
def W19 : SW := { W18 with s := { W18.s with mark := upd W18.s.mark 2 True, q := upd W18.s.q 2 False }
                           ws := upd W18.ws 0 (wESt (W18.view 0) 2).getW }
def W20 : SW := { W19 with s := { W19.s with mark := upd W19.s.mark 1 True, q := upd W19.s.q 1 False }
                           ws := upd W19.ws 1 (wESt (W19.view 1) 1).getW }
-- the final round
def W21 : SW := { W20 with s := { W20.s with rstage := 1, r0 := W20.s.cnt, rc0 := W20.s.ccnt,
                                             rack := fun _ => False, rbuf := fun _ => False }
                           cb0 := W20.cb, wr0 := W20.wc }
def W22 : SW := { W21 with s := { W21.s with rbuf := upd W21.s.rbuf 0 True }, cb := W21.cb }
def W23 : SW := { W22 with s := { W22.s with rstage := 2 }, cb := W22.cb }
def W24 : SW := { W23 with s := { W23.s with rack := upd W23.s.rack 0 True }, cb := W23.cb }
def W25 : SW := { W24 with s := { W24.s with cp := .ended, rstage := 0 } }

macro "cw" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR_eq,
  fwdOf_moved, fwdOf_untouched, fwdOf_pinned, fwdOf_ite, healR_null, healR_ptr', upd, init, C, D,
  alSt, ckSt, ackSt, healToBuf, scC, pinSet, pushSet, isMark, colOf, good_null, good_ptr,
  healR_ite, good_ite, ite_eq', upd_upd_same, upd_upd_swap, z1, z2, z3, z4, z5, z6, z7, z8,
  SW.view, St.setW, St.getW, WScan.idle, initMW, wESt, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9,
  W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25])

macro "cww" : tactic => `(tactic| (cw <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem nt1 {S S' : SW} (h : S.s.cp ≠ .trace) : S.s.cp = .trace → S'.s.cp = .trace ∧ ∀ x, S.s.q x → S'.s.q x :=
  fun h' => absurd h' h

/-- The steps below the base, from a state not in `trace`. -/
theorem plainNT {s s' : St} (hsc : s'.sc = s.sc) (hsd : s'.sd = s.sd) (hcr : s'.cr = s.cr)
    (hr : s'.rstage = s.rstage) (h0 : s.rstage = 0) (hrc : s'.rc0 = s.rc0) (hcp : s.cp ≠ .trace) :
    Plain s s' := ⟨hsc, hsd, hcr, fun h => by omega, hrc, fun h => absurd h hcp⟩

theorem v1 : ReachMW C D 2 W1 :=
  .step .init (StepMW.base W0 {} z1 0
    (Step.al init 0 1 1 (by cz) (by cz) (by cz) (by intro u; simp [C]; omega))
    (plainNT (by cw) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)) (by cw))
theorem v2 : ReachMW C D 2 W2 :=
  .step v1 (StepMW.base W1 {} z2 0
    (Step.al z1 0 0 2 (by cz) (by cz) (by cz) (by intro u; simp [C]; omega))
    (plainNT (by cw) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)) (by cw))
theorem v3 : ReachMW C D 2 W3 :=
  .step v2 (StepMW.base W2 _ z3 0
    (Step.st z2 0 false 0 0 1 2 0 2 (by cz) (by cz) (by cz) (by cz) (by cz))
    (plainNT (by cw) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)) (by cw))
theorem v4 : ReachMW C D 2 W4 :=
  .step v3 (StepMW.base W3 _ z4 0
    (Step.st z3 0 false 0 1 1 2 0 2 (by cz) (by cz) (by cz) (by cz) (by cz))
    (plainNT (by cw) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)) (by cw))
theorem v5 : ReachMW C D 2 W5 :=
  .step v4 (StepMW.base W4 {} z5 0
    (Step.h1 z4 (by cz) ⟨lt1 (by cz), lt1 (by cz)⟩ (by cz))
    (plainNT (by cw) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)) (by cw))
theorem v6 : ReachMW C D 2 W6 :=
  .step v5 (StepMW.base W5 _ z6 0
    (Step.ck z5 0 (fun _ => False) (by cz) (by cz) (by cz) (by cz) (by cz) (by cz) (by cz)
      (lt1 (by cz)))
    (plainNT (by cw) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)) (by cw))
theorem v7 : ReachMW C D 2 W7 :=
  .step v6 (StepMW.base W6 {} z7 0
    (Step.h1c z6 (by cz) ⟨lt1 (by cz), lt1 (by cz)⟩)
    (plainNT (by cw) (by cw) (by cw) (by cw) (by cw) (by cw) (by cw)) (by cw))
theorem v8 : ReachMW C D 2 W8 :=
  .step v7 (StepMW.base W7 {} z8 0 (Step.fl z7 0 (by cz))
    ⟨by cw, by cw, by cw, by cw, by cw, fun _ => ⟨by cw, fun _ h => Or.inl h⟩⟩ (by cw))
theorem v9 : ReachMW C D 2 W9 :=
  .step v8 (StepMW.wM W8 0 2 (by omega) rfl (by cw) (by cw) (by cw) (lt2 (by cw) (by cw)))
theorem v10 : ReachMW C D 2 W10 :=
  .step v9 (StepMW.wM W9 1 1 (by omega) rfl (by cw) (by cw) (by cw) (lt2 (by cw) (by cw)))
theorem v11 : ReachMW C D 2 W11 :=
  .step v10 (StepMW.wR W10 0 2 0 (by omega) rfl (by cw) (by cw) (by cw) (by cw))
theorem v12 : ReachMW C D 2 W12 :=
  .step v11 (StepMW.wR W11 1 1 0 (by omega) rfl (by cw) (by cw) (by cw) (by cw))
theorem v13 : ReachMW C D 2 W13 :=
  .step v12 (StepMW.wC W12 0 2 0 (.ptr 1 0 1) (by omega) rfl (by cw) (by cw))
theorem v14 : ReachMW C D 2 W14 :=
  .step v13 (StepMW.wC W13 1 1 0 .null (by omega) rfl (by cw) (by cw))
theorem v15 : ReachMW C D 2 W15 :=
  .step v14 (StepMW.wR W14 0 2 1 (by omega) rfl (by cw) (by cw) (by cw) (by cw))
theorem v16 : ReachMW C D 2 W16 :=
  .step v15 (StepMW.wR W15 1 1 1 (by omega) rfl (by cw) (by cw) (by cw) (by cw))
theorem v17 : ReachMW C D 2 W17 :=
  .step v16 (StepMW.wC W16 0 2 1 (.ptr 1 0 1) (by omega) rfl (by cw) (by cw))
theorem v18 : ReachMW C D 2 W18 :=
  .step v17 (StepMW.wC W17 1 1 1 .null (by omega) rfl (by cw) (by cw))
theorem v19 : ReachMW C D 2 W19 :=
  .step v18 (StepMW.wE W18 0 2 (by omega) rfl (by cw) (lt2 (by cw) (by cw)) (by cw))
theorem v20 : ReachMW C D 2 W20 :=
  .step v19 (StepMW.wE W19 1 1 (by omega) rfl (by cw) (lt2 (by cw) (by cw)) (by cw))
theorem v21 : ReachMW C D 2 W21 := .step v20 (StepMW.rSW W20 (by cw) (by cw))
theorem v22 : ReachMW C D 2 W22 :=
  .step v21 (StepMW.base W21 {} _ W21.cb (Step.rB5 W21.s 0 (by cw) (by cw) (by cw) (by cw))
    ⟨rfl, rfl, rfl, by cw, rfl, fun h => ⟨h, fun _ h => h⟩⟩ rfl)
theorem q22 : ∀ x, ¬ W22.s.q x := by
  intro x
  cww
theorem v23 : ReachMW C D 2 W23 :=
  .step v22 (StepMW.base W22 {} _ W22.cb (Step.rQ5 W22.s (by cw) (by cw) (lt1 (by cw)) q22 (lt1 (by cw)))
    ⟨rfl, rfl, rfl, by cw, rfl, fun h => ⟨h, fun _ h => h⟩⟩ rfl)
theorem v24 : ReachMW C D 2 W24 :=
  .step v23 (StepMW.base W23 {} _ W23.cb (Step.rA5 W23.s 0 (by cw) (by cw) (by cw) (by cw))
    ⟨rfl, rfl, rfl, by cw, rfl, fun h => ⟨h, fun _ h => h⟩⟩ rfl)
theorem v25 : ReachMW C D 2 W25 :=
  .step v24 (StepMW.rE5W W24 (by cw) (by cw) (lt1 (by cw)) (lt1 (by cw)) (by cw) (lt2 (by cw) (by cw))
    (lt2 (by cw) (by cw)))

/-- **Witness W** (two tracing workers, F4, F5, `fs`). After the claims, worker 0 scans P and
worker 1 scans O at the same time; the scans interleave field by field; worker 0's heal of the
stale P.f0 pushes O and is counted in worker 0's counter; marking ends with both objects marked
and every counter read by the round. -/
theorem witnessMW :
    ReachMW C D 2 W10 ∧ (W10.ws 0).sc = some 2 ∧ (W10.ws 1).sc = some 1 ∧
    W13.wc 0 = 1 ∧ W13.s.ccnt = W12.s.ccnt + 1 ∧
    ReachMW C D 2 W25 ∧ W25.s.cp = .ended ∧ W25.s.mark 1 ∧ W25.s.mark 2 := by
  refine ⟨v10, by cw, by cw, by cw, by cw, v25, by cw, by cw, by cw⟩

end

end WitnessFS
end Binman
