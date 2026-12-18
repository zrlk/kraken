import Binman.Large
import Binman.Witness

/-!
# Counterexample: choose's free test releases the tail of a marked large object

Design: F4 and F5 on, tails released by choose's free test (`fx = false`). One thread, one
CPU, each address its own region. The large object has its head at address 1 and its tail in
region 5. The thread allocates it and keeps it in slot 0. A full cycle marks the head; at the
end of marking region 5 holds no mark bit and is not young, so the free test releases it. The
thread then allocates an ordinary object at address 5, inside the tail of the large object it
still holds; an access to the large object's tail is enabled while another object lives there.
With the fix (`LInv.ofReach`, `large_keep`) the tail stays held and empty.
-/

namespace Binman
namespace CexLarge

open Classical
open Witness (lt1)

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }
def LC : LCfg := { big := fun a => a = 1, tl := fun _ => 5 }

def H0 : Nat → Prop := fun _ => False
def H1 : Nat → Prop := upd H0 5 True
def H2 : Nat → Prop := upd H1 5 False

def l1 : St := alSt C D init 0 0 1
def l2 : St := { l1 with ep := l1.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def l3 : St := ckSt C l2 0 (fun _ => False)
def l4 : St := { l3 with cp := .trace }
def l5 : St := { l4 with q := fun x => l4.q x ∨ l4.buf 0 x, buf := upd l4.buf 0 (fun _ => False) }
def l6 : St := trSt l5 1
def l7 : St := { l6 with rstage := 1, r0 := l6.cnt, rc0 := l6.ccnt,
                         rack := fun _ => False, rbuf := fun _ => False }
def l8 : St := { l7 with rbuf := upd l7.rbuf 0 True }
def l9 : St := { l8 with rstage := 2 }
def l10 : St := { l9 with rack := upd l9.rack 0 True }
def l11 : St := { l10 with cp := .ended, rstage := 0 }
def l12 : St := alSt C D l11 0 1 5

macro "lx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA,
  Witness.fwdR_eq, Witness.fwdOf_moved, Witness.fwdOf_untouched, Witness.fwdOf_pinned,
  Witness.fwdOf_ite, Witness.healR_null, Witness.healR_ptr', upd, init, C, D, LC, alSt,
  ckSt, ackSt, healToBuf, healToQ, trSt, pinSet, pushSet, isMark, colOf,
  Witness.good_null, Witness.good_ptr, Witness.healR_ite, Witness.good_ite, Witness.ite_eq',
  Witness.upd_upd_same, Witness.upd_upd_swap, Fresh, NoEv, H0, H1, H2,
  l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12])

macro "ly" : tactic => `(tactic| (lx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : ReachL C D LC false (l1, H1) :=
  .step .init (StepL.lal init H0 0 0 1 (by lx) (by lx) (by lx) (by intro u; simp [C]; omega)
    rfl (by lx) (by lx) (by lx) (by lx) (by lx))
theorem r2 : ReachL C D LC false (l2, H1) :=
  .step r1 (StepL.base H1 (Step.h1 l1 (by lx) ⟨lt1 (by lx), lt1 (by lx)⟩ (by lx)) (by ly) (by ly))
theorem r3 : ReachL C D LC false (l3, H1) :=
  .step r2 (StepL.base H1 (Step.ck l2 0 (fun _ => False) (by lx) (by lx) (by lx) (by lx) (by lx)
    (by lx) (by lx) (lt1 (by lx))) (by ly) (by ly))
theorem r4 : ReachL C D LC false (l4, H1) :=
  .step r3 (StepL.base H1 (Step.h1c l3 (by lx) ⟨lt1 (by lx), lt1 (by lx)⟩) (by ly) (by ly))
theorem r5 : ReachL C D LC false (l5, H1) :=
  .step r4 (StepL.base H1 (Step.fl l4 0 (by lx)) (by ly) (by ly))
theorem r6 : ReachL C D LC false (l6, H1) :=
  .step r5 (StepL.base H1 (Step.tr l5 1 (by lx) (by ly) rfl (by lx)) (by ly) (by ly))
theorem r7 : ReachL C D LC false (l7, H1) :=
  .step r6 (StepL.base H1 (Step.rS l6 (by lx) (by lx)) (by ly) (by ly))
theorem r8 : ReachL C D LC false (l8, H1) :=
  .step r7 (StepL.base H1 (Step.rB5 l7 0 (by lx) (by lx) (by lx) (by ly)) (by ly) (by ly))
theorem q8 : ∀ x, ¬ l8.q x := by
  intro x
  ly
theorem r9 : ReachL C D LC false (l9, H1) :=
  .step r8 (StepL.base H1 (Step.rQ5 l8 (by lx) (by lx) (lt1 (by lx)) q8 (lt1 (by ly)))
    (by ly) (by ly))
theorem r10 : ReachL C D LC false (l10, H1) :=
  .step r9 (StepL.base H1 (Step.rA5 l9 0 (by lx) (by lx) (by lx) (by lx)) (by ly) (by ly))
theorem r11 : ReachL C D LC false (l11, H1) :=
  .step r10 (StepL.base H1 (Step.rE5 l10 (by lx) (by lx) (lt1 (by lx)) (lt1 (by lx)) (by lx)
    (by lx)) (by ly) (by ly))
theorem r11' : ReachL C D LC false (l11, H2) :=
  .step r11 (StepL.lrel l11 H1 5 (by lx) (fun h => by cases h) (fun _ => ⟨by lx, by ly, by ly⟩))
theorem r12 : ReachL C D LC false (l12, H2) :=
  .step r11' (StepL.base H2 (Step.al l11 0 1 5 (by lx) (by lx) (by ly)
    (by intro u; simp [C]; omega)) (by ly) (by ly))

theorem e12 : l12.slot 0 0 = .ptr 1 1 1 := by ly

/-- **Counterexample (large objects).** With choose's free test applied to tail regions, a
reachable state holds a large object whose head is reachable and marked while its tail region
has been released and holds another live object; an access to the large object is enabled.
The fixed design's invariant (`LInv`, `large_keep`) excludes exactly this. -/
theorem tail_freed :
    ReachL C D LC false (l12, H2) ∧ LC.big 1 ∧ Rch C l12 1 ∧ l12.mark 1 ∧ l12.live 1 ∧
    ¬ H2 (LC.tl 1) ∧ l12.live 5 ∧ C.reg 5 = LC.tl 1 ∧ ¬ LInv C LC l12 H2 ∧
    StepL C D LC false (l12, H2) { mu := fun y => y = 1 } (l12, H2) := by
  have hR : Rch C l12 1 := by
    have h := Rch.ofRoot (C := C) (s := l12) (Or.inl ⟨0, 0, by simp [C], rfl⟩) e12
    have hf : l12.fwdA 1 = 1 := by ly
    rwa [hf] at h
  refine ⟨r12, rfl, hR, by ly, by ly, by ly, by ly, rfl, fun I => ?_,
    StepL.lld l12 H2 0 0 1 1 1 (by lx) (by lx) e12 rfl⟩
  exact I.2 5 5 (I.1 1 rfl (by ly)) (by ly) rfl

end

end CexLarge
end Binman
