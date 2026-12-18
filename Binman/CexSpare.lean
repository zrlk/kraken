import Binman.XSpare

/-!
# An empty pool: the handler must drop or block

Capacity one entry per buffer and no spares (`K = 1`, `Sp = 0`), F4 and F5 on, G1 and G2 kept.
One thread (thread 0) on CPU 0; its handler is its second context. A = 1 holds `Y` = 2, `Z` = 3
and `W` = 4 in its fields 0, 1, 2.

The thread's checkpoint fills its buffer with `A`; it drains it (`ovf`). Tracing starts. The
thread loads `A.f2 = W` (bad colour) and reads its buffer's top for the push of `W`: a push in
flight. Its handler interrupts it, loads `A.f1 = Z` and pushes it, which fills the handler
buffer, then loads `A.f0 = Y` (bad colour). Now the handler buffer is full, the pool is empty
and the thread is inside a push on the same CPU, so G2 forbids the drain.

* `blocked` (the design, `dr = false`): no step can start the handler's push of `Y`; the handler
  can only wait for its own thread, which cannot run until the handler returns.
* `lost_spare` (`dr = true`: the handler drops `Y` and goes on): the heal makes `A.f0` good, so
  nothing pushes `Y` again. The thread finishes its push, the drain, the trace and the round
  follow, and marking ends with `Y` reachable from the handler's slot and unmarked: T2 is false.
  Choose frees `Y` (`lost_spare_freed`).
-/

namespace Binman
namespace CexSpare

open Classical
open CexX (C D lt1 sl_buf trSt_q trSt_mark trSt_ccnt trSt_fld_ne trSt_buf trSt_cnt trSt_r0
  trSt_rbuf)

noncomputable section

/-- A quiet base step to `s'`. -/
def qt (S : SH) (s' : St) : SH := { S with x := { S.x with s := { s' with buf := S.x.s.buf } } }

def PA : PX := ⟨0, 0, 1, fun x => x = 1, false⟩
def PZ : PX := ⟨0, 0, 1, fun x => x = 3, false⟩
def PY : PX := ⟨1, 1, 1, fun x => x = 2, false⟩
def PW : PX := ⟨0, 1, 1, fun x => x = 4, false⟩

def H0 : SH := SH.init 0
def H1 : SH := qt H0 (alSt C D H0.g 0 0 1)
def H2 : SH := qt H1 (alSt C D H1.g 0 1 2)
def H3 : SH := qt H2 { H2.g with fld := upd H2.g.fld 1 (upd (H2.g.fld 1) 0 (H2.g.slot 0 1)) }
def H4 : SH := qt H3 (alSt C D H3.g 0 1 3)
def H5 : SH := qt H4 { H4.g with fld := upd H4.g.fld 1 (upd (H4.g.fld 1) 1 (H4.g.slot 0 1)) }
def H6 : SH := qt H5 (alSt C D H5.g 0 1 4)
def H7 : SH := qt H6 { H6.g with fld := upd H6.g.fld 1 (upd (H6.g.fld 1) 2 (H6.g.slot 0 1)) }
def H8 : SH := qt H7 { H7.g with slot := upd H7.g.slot 0 (upd (H7.g.slot 0) 1 .null) }
def H9 : SH := qt H8 { H8.g with ep := H8.g.ep + 1, cp := .h1wait, mark := fun _ => False,
                                 young := fun _ => False, rstage := 0 }
def H10 : SH := pushH H9 (ckSt C H9.g 0 (fun _ => False)) 0 false (fun x => x = 1) 1
def H11 : SH := { H10 with x := wrK 1 H10.x 0 false PA }
def H12 : SH := { H11 with x := bumpK 1 H11.x 0 false { PA with w := true } }
def H13 : SH := qt H12 { H12.g with cp := .trace }
def H14 : SH := flH 0 H13 0
def H15 : SH := qt H14 (ldSt H14.g 0 false 1 2 1 (H14.g.slot 0 0))
def H16 : SH :=
  pushH H15 (slSt C H15.g 0 false 1 2 1 (.ptr 1 1 1) 4 0 4) 0 false (fun x => x = 4) 1
def H17 : SH := qt H16 (ldSt H16.g 0 true 1 1 2 (H16.g.slot 0 0))
def H18 : SH :=
  pushH H17 (slSt C H17.g 0 true 1 1 2 (.ptr 1 1 1) 3 0 3) 0 true (fun x => x = 3) 1
def H19 : SH := { H18 with x := wrK 1 H18.x 0 true PZ }
def H20 : SH := { H19 with x := bumpK 1 H19.x 0 true { PZ with w := true } }
def H21 : SH := qt H20 (hlSt H20.g 0 true 1 1 2 (.ptr 3 0 3) (.ptr 3 1 3))
def H22 : SH := qt H21 (ldSt H21.g 0 true 1 0 3 (H21.g.slot 0 0))

syntax "ch" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ch $[$loc]?) => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, init, SX.init, SH.init, SH.g, SX.idle, SX.vis, SX.cnv, C, D, alSt,
    ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, chSt, pinSet, pushSet, isMark, colOf,
    Ref.good, obsFree, pushX, wrX, bumpX, wrK, bumpK, flX, flH, pushH, bufP, qt, rSX, rB5X,
    rE5X, PA, PZ, PY, PW, H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19, H20, H21, H22] $[$loc]?)

theorem r1 (dr : Bool) : ReachH C D 1 0 dr H1 :=
  .step .init (StepH.quiet (Step.al _ 0 0 1 (by ch) (by ch) (by ch) (by intro u; simp [C]; omega))
    (by ch) (by ch) (by ch))
theorem r2 (dr : Bool) : ReachH C D 1 0 dr H2 :=
  .step (r1 dr) (StepH.quiet (Step.al _ 0 1 2 (by ch) (by ch) (by ch)
    (by intro u; simp [C]; omega)) (by ch) (by ch) (by ch))
theorem r3 (dr : Bool) : ReachH C D 1 0 dr H3 :=
  .step (r2 dr) (StepH.quiet (Step.st _ 0 false 0 0 1 1 0 1 (by ch) (by ch) (by ch) (by ch)
    (by ch)) rfl rfl (by ch))
theorem r4 (dr : Bool) : ReachH C D 1 0 dr H4 :=
  .step (r3 dr) (StepH.quiet (Step.al _ 0 1 3 (by ch) (by ch) (by ch)
    (by intro u; simp [C]; omega)) (by ch) (by ch) (by ch))
theorem r5 (dr : Bool) : ReachH C D 1 0 dr H5 :=
  .step (r4 dr) (StepH.quiet (Step.st _ 0 false 0 1 1 1 0 1 (by ch) (by ch) (by ch) (by ch)
    (by ch)) rfl rfl (by ch))
theorem r6 (dr : Bool) : ReachH C D 1 0 dr H6 :=
  .step (r5 dr) (StepH.quiet (Step.al _ 0 1 4 (by ch) (by ch) (by ch)
    (by intro u; simp [C]; omega)) (by ch) (by ch) (by ch))
theorem r7 (dr : Bool) : ReachH C D 1 0 dr H7 :=
  .step (r6 dr) (StepH.quiet (Step.st _ 0 false 0 2 1 1 0 1 (by ch) (by ch) (by ch) (by ch)
    (by ch)) rfl rfl (by ch))
theorem r8 (dr : Bool) : ReachH C D 1 0 dr H8 :=
  .step (r7 dr) (StepH.quiet (Step.nul _ 0 false 1 (by ch) (by ch)) rfl rfl (by ch))
theorem r9 (dr : Bool) : ReachH C D 1 0 dr H9 :=
  .step (r8 dr) (StepH.quiet (Step.h1 _ (by ch) ⟨lt1 (by ch), lt1 (by ch)⟩ (by ch)) rfl rfl
    (by ch))

theorem r10 (dr : Bool) : ReachH C D 1 0 dr H10 := by
  refine .step (r9 dr) (StepH.push 0 false (fun x => x = 1) 1
    (Step.ck _ 0 (fun _ => False) (by ch) (by ch) (by ch) (by ch) (by ch) (by ch) (by ch)
      (lt1 (by ch))) (by ch) (by ch) ?_ ?_ ?_ (by ch) (Or.inl (by ch)))
  · intro c' hc'; ch; split <;> simp [upd, hc']
  · intro x
    ch
    constructor
    · rintro ⟨e, ⟨o, i, h⟩, -⟩
      by_cases h1 : i = 1 <;> by_cases h0 : i = 0 <;> simp_all
    · rintro rfl; exact ⟨0, ⟨1, 0, by simp⟩, by decide⟩
  · ch
    rw [if_pos ⟨1, 0, ⟨1, 0, by simp⟩, by decide⟩]; simp [upd]
theorem r11 (dr : Bool) : ReachH C D 1 0 dr H11 := .step (r10 dr) (StepH.wr H10 0 false PA (by ch) (by ch))
theorem r12 (dr : Bool) : ReachH C D 1 0 dr H12 :=
  .step (r11 dr) (StepH.bump H11 0 false { PA with w := true } (by ch) (by ch))
theorem r13 (dr : Bool) : ReachH C D 1 0 dr H13 :=
  .step (r12 dr) (StepH.quiet (Step.h1c _ (by ch) ⟨lt1 (by ch), lt1 (by ch)⟩) rfl rfl (by ch))
theorem r14 (dr : Bool) : ReachH C D 1 0 dr H14 :=
  .step (r13 dr) (StepH.ovf H13 0 false (by ch) (by ch) (by ch))
/-! Facts about `H14`, so that the later steps do not unfold the whole run. -/
theorem H14_ep : H14.x.s.ep = 1 := by ch
theorem H14_cp : H14.x.s.cp = .trace := by ch
theorem H14_rstage : H14.x.s.rstage = 0 := by ch
theorem H14_r0 : H14.x.s.r0 = fun _ => 0 := by funext; ch
theorem H14_rbuf : H14.x.s.rbuf = fun _ => False := by funext; ch
theorem H14_seen : H14.x.s.seen 0 = 1 := by ch
theorem H14_cseen : H14.x.s.cseen 0 = 1 := by ch
theorem H14_parked : ¬ H14.x.s.parked 0 := by ch
theorem H14_cpu : H14.x.s.cpu 0 = 0 := by ch
theorem H14_deep (i : Nat) : ¬ H14.x.s.deep 0 i := by ch
theorem H14_pc (b : Bool) : H14.x.s.pc 0 b = .idle := by ch
theorem H14_slot0 : H14.x.s.slot 0 0 = .ptr 1 1 1 := by ch
theorem H14_fld0 : H14.x.s.fld 1 0 = .ptr 2 0 2 := by ch
theorem H14_fld1 : H14.x.s.fld 1 1 = .ptr 3 0 3 := by ch
theorem H14_fld2 : H14.x.s.fld 1 2 = .ptr 4 0 4 := by ch
theorem H14_rs (a : Nat) : H14.x.s.rs a = .untouched := by ch
theorem H14_ev (r : Nat) : ¬ H14.x.s.ev r := by ch
theorem H14_buf (c y : Nat) : ¬ H14.x.s.buf c y := by
  by_cases hc : c = 0 <;> (ch; try simp [hc])
theorem H14_cnt : H14.x.s.cnt 0 = 1 := by
  ch; rw [if_pos ⟨1, 0, ⟨1, 0, by simp⟩, by decide⟩]; simp [upd]
theorem H14_top (k : Bool) : H14.x.top 0 k = 0 := by ch
theorem H14_pf (k : Bool) : H14.x.pf 0 k = none := by cases k <;> ch
theorem H14_cn0 : H14.x.cn 0 false = 1 := by ch
theorem H14_cn1 : H14.x.cn 0 true = 0 := by ch
theorem H14_fb (c y : Nat) : ¬ H14.fb c y := by ch
theorem H14_sp : H14.sp 0 = 0 := by ch
theorem H14_hp : H14.hp 0 = 0 := by ch
theorem H14_fldo (f : Nat) (h0 : f ≠ 0) (h1 : f ≠ 1) (h2 : f ≠ 2) : H14.x.s.fld 1 f = .null := by
  ch <;> simp [*]
theorem H14_fld3 (f : Nat) : H14.x.s.fld 3 f = .null := by ch
theorem H14_fld4 (f : Nat) : H14.x.s.fld 4 f = .null := by ch
theorem H14_q (y : Nat) : H14.x.s.q y ↔ y = 1 := by
  show H13.x.s.q y ∨ H13.x.vis 0 y ∨ H13.fb 0 y ↔ _
  have hv : H13.x.vis 0 y ↔ y = 1 := by
    constructor
    · rintro ⟨k, i, hi, hy⟩
      cases k
      · have : i = 0 := by ch at hi; omega
        subst this; ch at hy; exact hy
      · ch at hi
    · rintro rfl; exact ⟨false, 0, by ch, by ch⟩
  have hq : ¬ H13.x.s.q y := by ch
  have hf : ¬ H13.fb 0 y := by ch
  rw [hv]; simp [hq, hf]
theorem H14_mark (y : Nat) : ¬ H14.x.s.mark y := by ch
theorem H14_young (r : Nat) : ¬ H14.x.s.young r := by ch
theorem H14_live2 : H14.x.s.live 2 := by ch
theorem H14_sc : H14.x.s.sc = none := by ch
theorem H14_ccnt : H14.x.s.ccnt = 0 := by ch
theorem H14_rack : H14.x.s.rack = fun _ => False := by funext; ch

syntax "cg" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| cg $[$loc]?) => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, SH.g, SX.idle, SX.vis, SX.cnv, C, D, ldSt, slSt, hlSt, pinSet,
    pushSet, isMark, colOf, Ref.good, obsFree, pushX, wrX, bumpX, wrK, bumpK, flX, flH, pushH,
    bufP, qt, rSX, rB5X, rE5X, PA, PZ, PY, PW, H14_ep, H14_cp, H14_rstage, H14_r0, H14_rbuf,
    H14_seen, H14_cseen, H14_parked, H14_cpu, H14_deep, H14_pc, H14_slot0, H14_fld0, H14_fld1,
    H14_fld2, H14_rs, H14_ev, H14_buf, H14_cnt, H14_top, H14_pf, H14_cn0, H14_cn1, H14_fb, H14_sp,
    H14_hp, H14_fldo, H14_fld3, H14_fld4, H14_q, H14_mark, H14_young, H14_live2, H14_sc,
    H14_ccnt, H14_rack, H15, H16, H17, H18, H19, H20, H21, H22] $[$loc]?)

theorem r15 (dr : Bool) : ReachH C D 1 0 dr H15 :=
  .step (r14 dr) (StepH.quiet (Step.ld _ 0 false 0 2 1 1 1 1 (by cg) (by cg) (by cg) (by cg))
    (by cg) (by cg) (by cg))
theorem r16 (dr : Bool) : ReachH C D 1 0 dr H16 :=
  .step (r15 dr) (StepH.push 0 false (fun x => x = 4) 1
    (Step.sl _ 0 false 1 2 1 (.ptr 1 1 1) 4 0 4 (by cg)) (by cg) (by cg)
    (fun c' hc' => by cg; simp [hc']) (sl_buf (by cg) (by cg) (by cg)) (by cg) (by cg)
    (Or.inl (by cg)))
theorem r17 (dr : Bool) : ReachH C D 1 0 dr H17 :=
  .step (r16 dr) (StepH.quiet (Step.ld _ 0 true 0 1 2 1 1 1 (by cg) (by cg) (by cg) (by cg))
    (by cg) (by cg) (by cg))
theorem r18 (dr : Bool) : ReachH C D 1 0 dr H18 :=
  .step (r17 dr) (StepH.push 0 true (fun x => x = 3) 1
    (Step.sl _ 0 true 1 1 2 (.ptr 1 1 1) 3 0 3 (by cg)) (by cg) (by cg)
    (fun c' hc' => by cg; simp [hc']) (sl_buf (by cg) (by cg) (by cg)) (by cg) (by cg)
    (Or.inl (by cg)))
theorem r19 (dr : Bool) : ReachH C D 1 0 dr H19 := .step (r18 dr) (StepH.wr H18 0 true PZ (by cg) (by cg))
theorem r20 (dr : Bool) : ReachH C D 1 0 dr H20 :=
  .step (r19 dr) (StepH.bump H19 0 true { PZ with w := true } (by cg) (by cg))
theorem r21 (dr : Bool) : ReachH C D 1 0 dr H21 :=
  .step (r20 dr) (StepH.quiet (Step.hl _ 0 true 1 1 2 (.ptr 1 1 1) (.ptr 3 0 3) (.ptr 3 1 3)
    (by cg)) rfl rfl (by cg))
theorem r22 (dr : Bool) : ReachH C D 1 0 dr H22 :=
  .step (r21 dr) (StepH.quiet (Step.ld _ 0 true 0 0 3 1 1 1 (by cg) (by cg) (by cg) (by cg))
    (by cg) (by cg) (by cg))

theorem H22_top : H22.x.top 0 true = 1 := by cg
theorem H22_sp : H22.sp 0 = 0 := by cg
theorem H22_pf1 : H22.x.pf 0 true = none := by cg
theorem H22_pf0 : H22.x.pf 0 false = some PW := by cg
theorem H22_pc : H22.g.pc 0 true = .slow 1 0 3 (.ptr 1 1 1) (.ptr 2 0 2) := by cg

/-- In the design, a step from a state where the handler's buffer of CPU 0 is full, with no
handler push in flight, never starts a handler push on CPU 0. -/
theorem stays (S S' : SH) (l : Lbl) (h : StepH C D 1 0 false S l S')
    (htop : S.x.top 0 true = 1) (h0 : S.x.pf 0 true = none) : S'.x.pf 0 true = none := by
  cases h with
  | quiet => exact h0
  | push c k E d _ _ _ _ _ _ _ hcap =>
    by_cases hck : c = 0 ∧ k = true
    · obtain ⟨rfl, rfl⟩ := hck
      rcases hcap with h | ⟨h, -⟩
      · rw [htop] at h; omega
      · cases h
    · have : ¬ (0 = c ∧ true = k) := fun ⟨a, b⟩ => hck ⟨a.symm, b.symm⟩
      simp only [pushH, pushX, up2_eq, this, ite_false]; exact h0
  | wr c k p hp _ =>
    by_cases hck : c = 0 ∧ k = true
    · obtain ⟨rfl, rfl⟩ := hck; rw [h0] at hp; cases hp
    · have : ¬ (0 = c ∧ true = k) := fun ⟨a, b⟩ => hck ⟨a.symm, b.symm⟩
      have : ¬ (0 = c ∧ k = true) := fun ⟨a, b⟩ => hck ⟨a.symm, b⟩
      show (wrK 1 S.x c k p).pf 0 true = none
      unfold wrK; split <;> simp [wrX, up2_eq, *]
  | bump c k p hp _ =>
    by_cases hck : c = 0 ∧ k = true
    · obtain ⟨rfl, rfl⟩ := hck; rw [h0] at hp; cases hp
    · have : ¬ (0 = c ∧ true = k) := fun ⟨a, b⟩ => hck ⟨a.symm, b.symm⟩
      have : ¬ (0 = c ∧ k = true) := fun ⟨a, b⟩ => hck ⟨a.symm, b⟩
      show (bumpK 1 S.x c k p).pf 0 true = none
      unfold bumpK; split <;> simp [bumpX, up2_eq, *]
  | hand => exact h0
  | fl => exact h0
  | ovf => exact h0
  | rS => exact h0
  | rB5 => exact h0
  | rE5 => exact h0
  | h3 => exact h0

/-- **Blocked.** In the design, the handler is in the slow path of a load of `Y` with its
buffer full, the pool empty and its own thread inside a push on the same CPU (so G2 forbids
the drain), and no step can start its push: it must wait for its thread. -/
theorem blocked : ReachH C D 1 0 false H22 ∧ H22.g.pc 0 true = .slow 1 0 3 (.ptr 1 1 1) (.ptr 2 0 2) ∧
    H22.x.top 0 true = 1 ∧ H22.sp 0 = 0 ∧ ¬ H22.x.idle 0 ∧
    (∀ l S', StepH C D 1 0 false H22 l S' → S'.x.pf 0 true = none) := by
  refine ⟨r22 false, H22_pc, H22_top, H22_sp, ?_, fun l S' h => stays _ _ _ h H22_top H22_pf1⟩
  rintro ⟨h, -⟩; rw [H22_pf0] at h; cases h

/-! ## Dropping instead (`dr = true`) -/

def H23 : SH :=
  pushH H22 (slSt C H22.g 0 true 1 0 3 (.ptr 1 1 1) 2 0 2) 0 true (fun x => x = 2) 1
def H24 : SH := { H23 with x := wrK 1 H23.x 0 true PY }
def H25 : SH := { H24 with x := bumpK 1 H24.x 0 true { PY with w := true } }
def H26 : SH := qt H25 (hlSt H25.g 0 true 1 0 3 (.ptr 2 0 2) (.ptr 2 1 2))
def H27 : SH := { H26 with x := wrK 1 H26.x 0 false PW }
def H28 : SH := { H27 with x := bumpK 1 H27.x 0 false { PW with w := true } }
def H29 : SH := qt H28 (hlSt H28.g 0 false 1 2 1 (.ptr 4 0 4) (.ptr 4 1 4))
def H30 : SH := flH 0 H29 0
def H31 : SH := qt H30 (trSt H30.g 1)
def H32 : SH := qt H31 (trSt H31.g 3)
def H33 : SH := qt H32 (trSt H32.g 4)
def H34 : SH := { H33 with x := rSX H33.x }
def H35 : SH := { H34 with x := rB5X H34.x 0 }
def H36 : SH := qt H35 { H35.g with rstage := 2 }
def H37 : SH := qt H36 { H36.g with rack := upd H36.g.rack 0 True }
def H38 : SH := { H37 with x := rE5X H37.x }
def H39 : SH := qt H38 (chSt C H38.g (fun _ => False))

theorem H22_ep : H22.x.s.ep = 1 := by cg
theorem H22_cp : H22.x.s.cp = .trace := by cg
theorem H22_rstage : H22.x.s.rstage = 0 := by cg
theorem H22_r0 : H22.x.s.r0 = fun _ => 0 := by funext; cg
theorem H22_rbuf : H22.x.s.rbuf = fun _ => False := by funext; cg
theorem H22_seen : H22.x.s.seen 0 = 1 := by cg
theorem H22_cseen : H22.x.s.cseen 0 = 1 := by cg
theorem H22_parked : ¬ H22.x.s.parked 0 := by cg
theorem H22_cpu : H22.x.s.cpu 0 = 0 := by cg
theorem H22_deep (i : Nat) : ¬ H22.x.s.deep 0 i := by cg
theorem H22_pc0 : H22.x.s.pc 0 false = .heal 1 2 1 (.ptr 1 1 1) (.ptr 4 0 4) (.ptr 4 1 4) := by cg
theorem H22_pc1 : H22.x.s.pc 0 true = .slow 1 0 3 (.ptr 1 1 1) (.ptr 2 0 2) := by cg
theorem H22_fld0 : H22.x.s.fld 1 0 = .ptr 2 0 2 := by cg
theorem H22_fld1 : H22.x.s.fld 1 1 = .ptr 3 1 3 := by cg
theorem H22_fld2 : H22.x.s.fld 1 2 = .ptr 4 0 4 := by cg
theorem H22_fldo (f : Nat) (h0 : f ≠ 0) (h1 : f ≠ 1) (h2 : f ≠ 2) : H22.x.s.fld 1 f = .null := by
  cg <;> simp [*, H14_fldo f h0 h1 h2]
theorem H22_cnt : H22.x.s.cnt 0 = 3 := by cg
theorem H22_cn0 : H22.x.cn 0 false = 1 := by cg
theorem H22_cn1 : H22.x.cn 0 true = 1 := by cg
theorem H22_bufo (c y : Nat) (hc : c ≠ 0) : ¬ H22.x.s.buf c y := by cg <;> simp [*]
theorem H22_fld3 (f : Nat) : H22.x.s.fld 3 f = .null := by cg
theorem H22_fld4 (f : Nat) : H22.x.s.fld 4 f = .null := by cg
theorem H22_rs (a : Nat) : H22.x.s.rs a = .untouched := by cg
theorem H22_ev (r : Nat) : ¬ H22.x.s.ev r := by cg
theorem H22_q (y : Nat) : H22.x.s.q y ↔ y = 1 := by cg
theorem H22_mark (y : Nat) : ¬ H22.x.s.mark y := by cg
theorem H22_young (r : Nat) : ¬ H22.x.s.young r := by cg
theorem H22_live2 : H22.x.s.live 2 := by cg
theorem H22_sc : H22.x.s.sc = none := by cg
theorem H22_ccnt : H22.x.s.ccnt = 0 := by cg
theorem H22_top0 : H22.x.top 0 false = 0 := by cg
theorem H22_top1 : H22.x.top 0 true = 1 := by cg
theorem H22_pf0' : H22.x.pf 0 false = some PW := by cg
theorem H22_pf1' : H22.x.pf 0 true = none := by cg
theorem H22_arr1 (y : Nat) : H22.x.arr 0 true 0 y ↔ y = 3 := by cg
theorem H22_fb (c y : Nat) : ¬ H22.fb c y := by cg
theorem H22_rack : H22.x.s.rack = fun _ => False := by funext; cg

syntax "cf" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| cf $[$loc]?) => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
    fwdR, St.healR, upd, up2, SH.g, SX.idle, SX.vis, SX.cnv, C, D, ldSt, slSt, hlSt, pinSet,
    pushSet, isMark, colOf, Ref.good, obsFree, pushX, wrX, bumpX, wrK, bumpK, flX, flH, pushH,
    bufP, qt, PY, PW, H22_ep, H22_cp, H22_rstage, H22_r0, H22_rbuf, H22_seen, H22_cseen,
    H22_parked, H22_cpu, H22_deep, H22_pc0, H22_pc1, H22_fld0, H22_fld1, H22_fld2, H22_fld3,
    H22_fld4, H22_rs, H22_ev, H22_q, H22_mark, H22_young, H22_live2, H22_sc, H22_ccnt, H22_top0,
    H22_top1, H22_pf0', H22_pf1', H22_arr1, H22_fb, H22_rack, H22_cnt, H22_cn0, H22_cn1, H23, H24, H25, H26, H27, H28, H29, H30] $[$loc]?)

theorem d23 : ReachH C D 1 0 true H23 :=
  .step (r22 true) (StepH.push 0 true (fun x => x = 2) 1
    (Step.sl _ 0 true 1 0 3 (.ptr 1 1 1) 2 0 2 (by cf)) (by cf) (by cf)
    (fun c' hc' => by cf; simp [hc']) (sl_buf (by cf) (by cf) (by cf)) (by cf) (by cf)
    (Or.inr ⟨rfl, rfl, H22_sp⟩))
theorem d24 : ReachH C D 1 0 true H24 := .step d23 (StepH.wr H23 0 true PY (by cf) (by cf))
theorem d25 : ReachH C D 1 0 true H25 :=
  .step d24 (StepH.bump H24 0 true { PY with w := true } (by cf) (by cf))
theorem d26 : ReachH C D 1 0 true H26 :=
  .step d25 (StepH.quiet (Step.hl _ 0 true 1 0 3 (.ptr 1 1 1) (.ptr 2 0 2) (.ptr 2 1 2) (by cf))
    rfl rfl (by cf))
theorem d27 : ReachH C D 1 0 true H27 := .step d26 (StepH.wr H26 0 false PW (by cf) (by cf))
theorem d28 : ReachH C D 1 0 true H28 :=
  .step d27 (StepH.bump H27 0 false { PW with w := true } (by cf) (by cf))
theorem d29 : ReachH C D 1 0 true H29 :=
  .step d28 (StepH.quiet (Step.hl _ 0 false 1 2 1 (.ptr 1 1 1) (.ptr 4 0 4) (.ptr 4 1 4) (by cf))
    rfl rfl (by cf))
theorem d30 : ReachH C D 1 0 true H30 := .step d29 (StepH.fl H29 0 (by cf) (by cf))

/-- The entry `Y` was dropped: the drain delivers `A`, `Z` and `W` only. -/
theorem q30 (y : Nat) : H30.g.q y ↔ y = 1 ∨ y = 3 ∨ y = 4 := by
  show H29.x.s.q y ∨ H29.x.vis 0 y ∨ H29.fb 0 y ↔ _
  have hq : H29.x.s.q y ↔ y = 1 := by cf
  have hf : ¬ H29.fb 0 y := by cf
  have hv : H29.x.vis 0 y ↔ y = 3 ∨ y = 4 := by
    constructor
    · rintro ⟨k, i, hi, hy⟩
      cases k
      · have : i = 0 := by cf at hi; omega
        subst this; cf at hy; omega
      · have : i = 0 := by cf at hi; omega
        subst this; cf at hy; omega
    · rintro (rfl | rfl)
      · exact ⟨true, 0, by cf, by cf⟩
      · exact ⟨false, 0, by cf, by cf⟩
  rw [hq, hv]; simp only [hf, or_false]; try omega

theorem H30_ep : H30.x.s.ep = 1 := by cf
theorem H30_cp : H30.x.s.cp = .trace := by cf
theorem H30_rstage : H30.x.s.rstage = 0 := by cf
theorem H30_r0 : H30.x.s.r0 = fun _ => 0 := by funext; cf
theorem H30_rbuf : H30.x.s.rbuf = fun _ => False := by funext; cf
theorem H30_seen : H30.x.s.seen 0 = 1 := by cf
theorem H30_cseen : H30.x.s.cseen 0 = 1 := by cf
theorem H30_parked : ¬ H30.x.s.parked 0 := by cf
theorem H30_cpu : H30.x.s.cpu 0 = 0 := by cf
theorem H30_deep (i : Nat) : ¬ H30.x.s.deep 0 i := by cf
theorem H30_pc (b : Bool) : H30.x.s.pc 0 b = .idle := by cases b <;> cf
theorem H30_slot3 : H30.x.s.slot 0 3 = .ptr 2 1 2 := by cf
theorem H30_fld1 (f : Nat) : (H30.x.s.fld 1 f).good 1 = true := by
  rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ (f ≠ 0 ∧ f ≠ 1 ∧ f ≠ 2)) with
    rfl | rfl | rfl | ⟨h0, h1, h2⟩
  · cf
  · cf
  · cf
  · cf <;> simp [*, H22_fldo f h0 h1 h2]
theorem H30_fld3 (f : Nat) : H30.x.s.fld 3 f = .null := by cf
theorem H30_fld4 (f : Nat) : H30.x.s.fld 4 f = .null := by cf
theorem H30_rs (a : Nat) : H30.x.s.rs a = .untouched := by cf
theorem H30_ev (r : Nat) : ¬ H30.x.s.ev r := by cf
theorem H30_buf (c y : Nat) : ¬ H30.x.s.buf c y := by
  by_cases hc : c = 0
  · subst hc; cf
  · have := H22_bufo c y hc
    cf <;> simp_all
theorem H30_mark (y : Nat) : ¬ H30.x.s.mark y := by cf
theorem H30_young (r : Nat) : ¬ H30.x.s.young r := by cf
theorem H30_live2 : H30.x.s.live 2 := by cf
theorem H30_sc : H30.x.s.sc = none := by cf
theorem H30_ccnt : H30.x.s.ccnt = 0 := by cf
theorem H30_top (k : Bool) : H30.x.top 0 k = 0 := by cases k <;> cf
theorem H30_pf (k : Bool) : H30.x.pf 0 k = none := by cases k <;> cf
theorem H30_fb (c y : Nat) : ¬ H30.fb c y := by
  by_cases hc : c = 0
  · subst hc; cf
  · have := H22_fb c y
    cf <;> simp_all
theorem H30_rack : H30.x.s.rack = fun _ => False := by funext; cf
theorem H30_q (y : Nat) : H30.x.s.q y ↔ y = 1 ∨ y = 3 ∨ y = 4 := q30 y

theorem qt_g {S : SH} {s' : St} (h : s'.buf = S.g.buf) : (qt S s').g = s' := by
  simp only [qt, SH.g]; rw [show (fun c y => S.x.s.buf c y ∨ S.fb c y) = s'.buf from h.symm]

theorem obsFree_tr (s : St) (x : Nat) : obsFree s (trSt s x) := by
  refine ⟨trSt_r0 _ _, trSt_rbuf _ _, ?_, ?_, ?_⟩ <;> simp <;> omega

theorem g31 : H31.g = trSt H30.g 1 := qt_g (trSt_buf _ _)
theorem g32 : H32.g = trSt H31.g 3 := qt_g (trSt_buf _ _)
theorem g33 : H33.g = trSt H32.g 4 := qt_g (trSt_buf _ _)

theorem q31 (y : Nat) : H31.g.q y ↔ y = 3 ∨ y = 4 := by
  have hg : ∀ f, (H30.g.fld 1 f).good H30.g.ep = true := fun f => by
    show (H30.x.s.fld 1 f).good H30.x.s.ep = true
    rw [H30_ep]; exact H30_fld1 f
  rw [g31, trSt_q H30.g 1 (H30_mark 1) hg]
  show y ≠ 1 ∧ H30.x.s.q y ↔ _
  rw [H30_q]; omega
theorem mark31 (y : Nat) : H31.g.mark y ↔ y = 1 := by
  rw [g31, trSt_mark]; show H30.x.s.mark y ∨ _ ↔ _; simp [H30_mark]
theorem fld31 (y : Nat) (h : y ≠ 1) : H31.g.fld y = H30.x.s.fld y := by
  rw [g31, trSt_fld_ne _ _ h]; rfl

theorem q32 (y : Nat) : H32.g.q y ↔ y = 4 := by
  rw [g32, trSt_q _ _ (by rw [mark31]; omega) (fun f => by rw [fld31 3 (by omega), H30_fld3]; rfl),
    q31]
  omega
theorem mark32 (y : Nat) : H32.g.mark y ↔ y = 1 ∨ y = 3 := by
  rw [g32, trSt_mark, mark31]
theorem fld32 (f : Nat) : H32.g.fld 4 f = .null := by
  rw [g32, trSt_fld_ne _ _ (by omega), fld31 4 (by omega), H30_fld4]

theorem q33 (y : Nat) : ¬ (trSt H32.g 4).q y := by
  rw [trSt_q _ _ (by rw [mark32]; omega) (fun f => by rw [fld32]; rfl), q32]; omega
theorem mark33 (y : Nat) : (trSt H32.g 4).mark y ↔ y = 1 ∨ y = 3 ∨ y = 4 := by
  rw [trSt_mark, mark32]; omega

syntax "cd" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| cd $[$loc]?) => `(tactic| simp [St.ctxOK, St.runs, St.hsDone, St.fwdA, fwdR, upd,
    up2, SH.g, SX.idle, SX.vis, SX.cnv, C, D, chSt, isMark, obsFree, qt, rSX, rB5X, rE5X,
    H30_ep, H30_cp, H30_rstage, H30_r0, H30_rbuf, H30_seen, H30_cseen, H30_parked, H30_cpu,
    H30_deep, H30_pc, H30_slot3, H30_rs, H30_ev, H30_buf, H30_mark, H30_young, H30_live2, H30_sc,
    H30_ccnt, H30_top, H30_pf, H30_fb, H30_rack, H31, H32, H33, H34, H35, H36, H37, H38, H39] $[$loc]?)

theorem d31 : ReachH C D 1 0 true H31 :=
  .step d30 (StepH.quiet (Step.tr _ 1 (by cd) ((q30 1).2 (Or.inl rfl)) rfl (by cd))
    (trSt_buf _ _) (trSt_cnt _ _) (obsFree_tr _ _))
theorem d32 : ReachH C D 1 0 true H32 :=
  .step d31 (StepH.quiet (Step.tr _ 3 (by cd) ((q31 3).2 (Or.inl rfl)) rfl (by cd))
    (trSt_buf _ _) (trSt_cnt _ _) (obsFree_tr _ _))
theorem d33 : ReachH C D 1 0 true H33 :=
  .step d32 (StepH.quiet (Step.tr _ 4 (by cd) ((q32 4).2 rfl) rfl (by cd))
    (trSt_buf _ _) (trSt_cnt _ _) (obsFree_tr _ _))
theorem d34 : ReachH C D 1 0 true H34 := .step d33 (StepH.rS H33 (by cd) (by cd))
theorem d35 : ReachH C D 1 0 true H35 :=
  .step d34 (StepH.rB5 H34 0 rfl (by cd) (by cd) (by cd) (by cd) (by cd) (fun y => by cd))
theorem d36 : ReachH C D 1 0 true H36 :=
  .step d35 (StepH.quiet (Step.rQ5 _ rfl (by cd) (lt1 (by cd)) (fun x => q33 x) (lt1 (by cd)))
    rfl rfl (by cd))
theorem d37 : ReachH C D 1 0 true H37 :=
  .step d36 (StepH.quiet (Step.rA5 _ 0 rfl (by cd) (by cd) (Or.inr ⟨by cd, by cd⟩)) rfl rfl
    (by cd))
theorem d38 : ReachH C D 1 0 true H38 :=
  .step d37 (StepH.rE5 H37 rfl (by cd) (lt1 (by cd)) (lt1 ⟨by cd, rfl⟩) rfl (by cd))
theorem d39 : ReachH C D 1 0 true H39 :=
  .step d38 (StepH.quiet (Step.ch _ (fun _ => False) (by cd) (by simp) (by simp)) rfl rfl (by cd))

theorem rchY (S : SH) (hs : S.g.slot 0 3 = .ptr 2 1 2) (hr : S.g.rs 2 = .untouched) :
    Rch C S.g 2 := by
  have h := RchG.slot (C := C) (sl := S.g.slot) (cl' := S.g.cl) (pc' := S.g.pc) (q' := S.g.q)
    (bf := S.g.buf) (fl := S.g.fld) (rs' := S.g.rs) 0 3 2 1 2 (by simp [C]) hs
  simpa [fwdR, hr] using h

theorem mark38 : ¬ H38.g.mark 2 := by
  show ¬ (trSt H32.g 4).mark 2
  rw [mark33]; omega

/-- **Empty pool, drop.** With no spare and a full handler buffer while the thread is inside a
push, a handler that drops its entry loses `Y` (address 2): marking ends with `Y` reachable from
the handler's slot, unmarked and not in a young region; T2 is false. -/
theorem lost_spare : ReachH C D 1 0 true H38 ∧ H38.g.cp = .ended ∧ Rch C H38.g 2 ∧
    ¬ H38.g.mark 2 ∧ ¬ H38.g.young (C.reg 2) :=
  ⟨d38, by cd, rchY _ (by cd) (by cd), mark38, by cd⟩

/-- **Empty pool, drop, continued.** Choose frees the reachable object `Y`. -/
theorem lost_spare_freed : ReachH C D 1 0 true H39 ∧ Rch C H39.g 2 ∧ ¬ H39.g.live 2 := by
  refine ⟨d39, rchY _ (by cd) (by cd), ?_⟩
  show ¬ (H38.g.live 2 ∧ _)
  rintro ⟨-, h⟩
  apply h
  refine ⟨by cd, ?_⟩
  intro a ha
  have : a = 2 := ha
  subst this; exact mark38

/-- T2 fails when a handler drops on an empty pool. -/
theorem T2_fails_spare : ¬ ∀ S, ReachH C D 1 0 true S →
    (S.g.cp = .ended ∨ S.g.cp = .chosen) → ∀ x, Rch C S.g x → S.g.mark x := by
  intro h
  obtain ⟨hr, hc, hy, hm, -⟩ := lost_spare
  exact hm (h _ hr (Or.inl hc) 2 hy)

end

end CexSpare
end Binman
