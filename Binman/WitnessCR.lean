import Binman.CRBlk
import Binman.CexCR

/-! # Non-vacuity of the block rules

Design: every rule on. Two threads, two CPUs, each address its own region, one bump slot per
region. Thread 0 runs on CPU 0, thread 1 on CPU 1. Both CPUs refill and open a block before H1
(CPU 0 region 5, CPU 1 region 6). H1 starts. CPU 0 acknowledges (thread 0's checkpoint) and
closes its block in the same step. CPU 1 has not acknowledged and allocates inline, white, at
6. CPU 1 then acknowledges and closes. H1 completes; CPU 0 reopens and allocates inline, black
(marked), at 5. Each step is checked against `StepB`; the final state satisfies T1 to T6
(`reachB_W`).
-/

namespace Binman
namespace WitnessCR

open Classical
open CexCR (C2 D B2 lt2)

noncomputable section

def V : CRV := {}

def s1 : St := { init with cpu := upd init.cpu 1 1 }
def k1 : BK := { blk := upd BK.init.blk 0 (some 5), cur := upd BK.init.cur 0 0,
                 bo := upd BK.init.bo 0 true }
def k2 : BK := { blk := upd k1.blk 1 (some 6), cur := upd k1.cur 1 0, bo := upd k1.bo 1 true }
def s2 : St := { s1 with ep := s1.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def s3 : St := ckSt C2 s2 0 (fun _ => False)
def k3 : BK := { k2 with bo := upd k2.bo 0 false }
def s4 : St := inSt C2 V s3 1 0 6
def k4 : BK := { k3 with cur := upd k3.cur 1 1 }
def s5 : St := ckSt C2 s4 1 (fun _ => False)
def k5 : BK := { k4 with bo := upd k4.bo 1 false }
def s6 : St := { s5 with cp := .trace }
def k6 : BK := { k5 with bo := upd k5.bo 0 true }
def s7 : St := inSt C2 V s6 0 1 5
def k7 : BK := { k6 with cur := upd k6.cur 0 1 }

macro "wx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  St.healR, upd, init, C2, D, B2, V, inSt, alWSt, alSt, ckSt, ackSt, healToBuf, pinSet,
  pushSet, isMark, colOf, Ref.good, OpenOK, BK.init, s1, s2, s3, s4, s5, s6, s7, k1, k2, k3, k4,
  k5, k6, k7])

macro "wy" : tactic => `(tactic| (wx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem e2 : s2.live = s1.live := rfl
theorem e3 : s3.live = s2.live := by funext x; wx
theorem e5 : s5.live = s4.live := by funext x; wx
theorem e6 : s6.live = s5.live := rfl

theorem r1 : ReachB C2 D B2 V (s1, BK.init) :=
  .step .init (StepB.lift (fun _ => rfl) (fun _ => rfl)
    (Step.mg init 1 1 (by wx) (by wx) (by wx) (lt2 (by wx) (by wx))))
theorem r1a : ReachB C2 D B2 V (s1, k1) :=
  .step r1 (StepB.rf s1 BK.init 0 5 true (by wx) (fun _ _ => by wx) (by wx) (by wx)
    (by intro u; simp [C2]; omega) (fun _ hm _ => by simp [isMark, s1, init] at hm))
theorem r1b : ReachB C2 D B2 V (s1, k2) :=
  .step r1a (StepB.rf s1 k1 1 6 true (by wx) (fun _ d => by wy) (by wx) (by wx)
    (by intro u; simp [C2]; omega) (fun _ hm _ => by simp [isMark, s1, init] at hm))
theorem r2 : ReachB C2 D B2 V (s2, k2) := by
  have h := StepB.base (C := C2) (D := D) (B := B2) (V := V) k2 k2.bo
    (Step.h1 s1 (by wx) ⟨lt2 (by wx) (by wx), lt2 (by wx) (by wx)⟩ (by wx))
    (fun c r _ => by wx) (fun _ c r b _ hb hb' => absurd hb' hb) (fun _ h => h) (by wy)
  exact .step r1b h
theorem r3 : ReachB C2 D B2 V (s3, k3) :=
  .step r2 (StepB.base k2 k3.bo
    (Step.ck s2 0 (fun _ => False) (by wx) (by wx) (by wx) (by wx) (by wx) (by wx) (by wx)
      (lt2 (by wx) (by wx)))
    (fun c r _ => by wx) (fun _ c r b _ hb hb' => absurd (by rw [e3] at hb'; exact hb') hb) (fun c h => by by_cases hc : c = 0 <;> simp_all [k3, upd]) (by wy))
theorem r4 : ReachB C2 D B2 V (s4, k4) :=
  .step r3 (StepB.inl s3 k3 1 0 6 (by wx) (by wx) (by wx) (by wx) (by wx))
theorem r5 : ReachB C2 D B2 V (s5, k5) :=
  .step r4 (StepB.base k4 k5.bo
    (Step.ck s4 1 (fun _ => False) (by wx) (by wx) (by wx) (by wx) (by wx) (by wx) (by wx)
      (lt2 (by wx) (by wx)))
    (fun c r _ => by wx) (fun _ c r b _ hb hb' => absurd (by rw [e5] at hb'; exact hb') hb) (fun c h => by by_cases hc : c = 1 <;> simp_all [k5, upd]) (by wy))
theorem r6 : ReachB C2 D B2 V (s6, k5) :=
  .step r5 (StepB.base k5 k5.bo (Step.h1c s5 (by wx) ⟨lt2 (by wx) (by wx), lt2 (by wx) (by wx)⟩)
    (fun c r _ => by wx) (fun _ c r b _ hb hb' => absurd (by rw [e6] at hb'; exact hb') hb) (fun _ h => h) (by wy))
theorem r6a : ReachB C2 D B2 V (s6, k6) :=
  .step r6 (StepB.ro s6 k5 0 (by wx) (fun _ h => absurd h (by wx)))
theorem r7 : ReachB C2 D B2 V (s7, k7) :=
  .step r6a (StepB.inl s6 k6 0 1 5 (by wx) (by wx) (by wx) (by wx) (by wx))

/-- **Witness.** In H1, CPU 0 has acknowledged and its block is closed while CPU 1, not yet
acknowledged, allocates white at 6 (live, unmarked, its reference in CPU 1's old colour, nothing
logged). After H1 completes CPU 0 reopens and allocates black at 5. The final state is
`StepW`-reachable, so T1 to T6 apply. -/
theorem witness :
    ReachB C2 D B2 V (s7, k7) ∧
    (s3.cseen 0 = s3.ep ∧ k3.bo 0 = false ∧ k3.bo 1 = true ∧ s3.cseen 1 < s3.ep) ∧
    (s4.cp = .h1wait ∧ s4.live 6 ∧ ¬ s4.mark 6 ∧ s4.slot 1 0 = .ptr 6 0 1 ∧
      (∀ c x, ¬ s4.buf c x)) ∧
    (s7.cp = .trace ∧ k7.bo 0 = true ∧ s7.live 5 ∧ s7.mark 5) ∧
    ReachW C2 D s7 :=
  ⟨r7, ⟨by wx, by wx, by wx, by wx⟩, ⟨by wx, by wx, by wx, by wx, by wy⟩,
    ⟨by wx, by wx, by wx, by wx⟩, (reachB_W rfl rfl rfl r7).1⟩

end

end WitnessCR
end Binman
