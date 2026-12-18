import Binman.Model

/-!
# Counterexample: spawn without the child's barrier reload

The model's spawn step `sp` makes an argument word copied from an unflipped parent start
beyond the frontier (deep), so the child's entry heals it before use. This file shows that the
rule is needed: with the arguments delivered as ordinary (non-deep) slots, an object is lost
(same class as F4).

Design: F4 and F5 on. Two threads, two CPUs, each address its own region. Parent T = thread 0
on CPU 0; the child descriptor U = thread 1 (parked), started on CPU 1; O = address 1, B = 2.

Trace: T allocates O. U exits (parks). H1 starts; CPU 1 acknowledges. T, not yet flipped,
spawns U on CPU 1 with O as its argument: the word carries O's old colour, and U takes CPU 1's
(current) mask. T drops O and flips; H1 completes (U counts as flipped). U allocates B (black)
and stores its stale reference to O into B.f0, then drops it. Nothing ever shades O; the round
ends marking with O reachable (U → B → O) but unmarked, choose frees it, and U's next load of
B.f0 reads the header of the freed address.
-/

namespace Binman
namespace CexSp

open Classical

noncomputable section

def C : Cfg := { nt := 2, nc := 2, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

/-- Spawn as written: the arguments are ordinary slots of the child. -/
def spWSt (s : St) (t u c : Nat) (A : Nat → Prop) (arg : Nat → Nat) : St :=
  { spSt s t u c A arg with deep := upd s.deep u (fun _ => False) }

/-- The steps of the model, with spawn as written added. -/
inductive StepW : St → Lbl → St → Prop
  | base {s s' : St} {l : Lbl} : Step C D s l s' → StepW s l s'
  | spW (s : St) (t u c : Nat) (A : Nat → Prop) (arg : Nat → Nat) :
      s.ctxOK C t false → u < C.nt → s.parked u → c < C.nc → (∀ i, A i → ¬ s.deep t (arg i)) →
      StepW s {} (spWSt s t u c A arg)

inductive ReachW : St → Prop
  | init : ReachW Binman.init
  | step {s s' : St} {l : Lbl} : ReachW s → StepW s l s' → ReachW s'

def s1 : St := alSt C D init 0 0 1
def s2 : St := { s1 with parked := upd s1.parked 1 True }
def s3 : St := { s2 with ep := s2.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def s4 : St := ackSt C s3 1
def s5 : St := spWSt s4 0 1 1 (fun i => i = 0) id
def s6 : St := { s5 with slot := upd s5.slot 0 (upd (s5.slot 0) 0 .null) }
def s7 : St := ckSt C s6 0 (fun _ => False)
def s8 : St := { s7 with cp := .trace }
def s9 : St := alSt C D s8 1 1 2
def s10 : St := { s9 with fld := upd s9.fld 2 (upd (s9.fld 2) 0 (s9.slot 1 0)) }
def s11 : St := { s10 with slot := upd s10.slot 1 (upd (s10.slot 1) 0 .null) }
def s12 : St := { s11 with rstage := 1, r0 := s11.cnt, rc0 := s11.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def s13 : St := { s12 with rbuf := upd s12.rbuf 0 True }
def s14 : St := { s13 with rbuf := upd s13.rbuf 1 True }
def s15 : St := { s14 with rstage := 2 }
def s16 : St := { s15 with rack := upd s15.rack 0 True }
def s17 : St := { s16 with rack := upd s16.rack 1 True }
def s18 : St := { s17 with cp := .ended, rstage := 0 }
def s19 : St := chSt C s18 (fun _ => False)
def s20 : St := ldSt s19 1 false 2 0 0 (s19.slot 1 1)
def s21 : St := slSt C s20 1 false 2 0 0 (.ptr 2 1 2) 1 0 1

theorem lt2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ u, u < 2 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0
  | 1, _ => exact h1

macro "cx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  St.healR, upd, init, C, D, alSt, ldSt, slSt, ckSt, ackSt, healToBuf, chSt, pinSet, pushSet,
  isMark, colOf, Ref.good, spSt, spWSt, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
  s14, s15, s16, s17, s18, s19, s20, s21])

macro "cy" : tactic => `(tactic| (cx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : ReachW s1 := .step .init (.base (Step.al init 0 0 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega)))
theorem r2 : ReachW s2 := .step r1 (.base (Step.pk s1 1 (by cx)))
theorem r3 : ReachW s3 :=
  .step r2 (.base (Step.h1 s2 (by cx) ⟨lt2 (by cx) (by cx), lt2 (by cx) (by cx)⟩ (by cx)))
theorem r4 : ReachW s4 := .step r3 (.base (Step.cAck s3 1 (by cx) (lt2 (by cx) (by cx))))
theorem r5 : ReachW s5 := .step r4 (.spW s4 0 1 1 (fun i => i = 0) id (by cx) (by cx) (by cx)
  (by cx) (by cx))
theorem r6 : ReachW s6 := .step r5 (.base (Step.nul s5 0 false 0 (by cx) (by cx)))
theorem r7 : ReachW s7 :=
  .step r6 (.base (Step.ck s6 0 (fun _ => False) (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)
    (by cx) (lt2 (by cx) (by cx))))
theorem r8 : ReachW s8 :=
  .step r7 (.base (Step.h1c s7 (by cx) ⟨lt2 (by cx) (by cx), lt2 (by cx) (by cx)⟩))
theorem r9 : ReachW s9 := .step r8 (.base (Step.al s8 1 1 2 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega)))
theorem r10 : ReachW s10 :=
  .step r9 (.base (Step.st s9 1 false 1 0 0 2 1 2 (by cx) (by cx) (by cx) (by cx) (by cx)))
theorem r11 : ReachW s11 := .step r10 (.base (Step.nul s10 1 false 0 (by cx) (by cx)))
theorem r12 : ReachW s12 := .step r11 (.base (Step.rS s11 (by cx) (by cx)))
theorem r13 : ReachW s13 :=
  .step r12 (.base (Step.rB5 s12 0 (by cx) (by cx) (by cx) (by cy)))
theorem r14 : ReachW s14 :=
  .step r13 (.base (Step.rB5 s13 1 (by cx) (by cx) (by cx) (by cy)))
theorem q14 : ∀ x, ¬ s14.q x := by
  intro x
  cy
theorem r15 : ReachW s15 :=
  .step r14 (.base (Step.rQ5 s14 (by cx) (by cx) (lt2 (by cx) (by cx)) q14
    (lt2 (by cx) (by cx))))
theorem r16 : ReachW s16 := .step r15 (.base (Step.rA5 s15 0 (by cx) (by cx) (by cx) (by cx)))
theorem r17 : ReachW s17 := .step r16 (.base (Step.rA5 s16 1 (by cx) (by cx) (by cx) (by cx)))
theorem r18 : ReachW s18 :=
  .step r17 (.base (Step.rE5 s17 (by cx) (by cx) (lt2 (by cx) (by cx)) (lt2 (by cy) (by cy))
    (by cy) (by cx)))
theorem r19 : ReachW s19 := .step r18 (.base (Step.ch s18 (fun _ => False) (by cx) (by cx) (by simp)))
theorem r20 : ReachW s20 :=
  .step r19 (.base (Step.ld s19 1 false 1 0 0 2 1 2 (by cx) (by cx) (by cx) (by cx)))

theorem rchO {s : St} (h1 : s.slot 1 1 = .ptr 2 1 2) (h2 : s.fld 2 0 = .ptr 1 0 1)
    (e1 : s.fwdA 2 = 2) (e2 : s.fwdA 1 = 1) : Rch C s 1 := by
  have hB : Rch C s (s.fwdA 2) := RchG.slot 1 1 2 1 2 (by decide) h1
  rw [e1] at hB
  have hO : Rch C s (s.fwdA 1) := RchG.fld 2 0 1 0 1 hB h2
  rwa [e2] at hO

/-- **Counterexample (spawn).** With the arguments of a spawned thread delivered as ordinary
slots (no reload through the barrier), a reachable state declares marking ended while object 1
is reachable, unmarked and not in a young region (T2 and T4 fail); choose then frees it while
it is still reachable. -/
theorem lost_object :
    ReachW s18 ∧ s18.cp = .ended ∧ Rch C s18 1 ∧ ¬ s18.mark 1 ∧ ¬ s18.young (C.reg 1) ∧
    ReachW s19 ∧ Rch C s19 1 ∧ ¬ s19.live 1 :=
  ⟨r18, by cx, rchO (by cx) (by cx) (by cx) (by cx), by cx, by cx,
    r19, rchO (by cx) (by cx) (by cx) (by cx), by cx⟩

/-- **Counterexample (spawn), continued.** The child then loads B.f0, takes the slow path, and
reads the header of the freed address 1 (T5 fails). -/
theorem use_after_free :
    ReachW s20 ∧ StepW s20 { hd := fun y => y = 1 } s21 ∧ ¬ s20.live 1 :=
  ⟨r20, .base (Step.sl s20 1 false 2 0 0 (.ptr 2 1 2) 1 0 1 (by cx)), by cx⟩

end

end CexSp
end Binman
