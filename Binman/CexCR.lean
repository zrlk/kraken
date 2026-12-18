import Binman.CRBlk
import Binman.Witness

/-! # Counterexamples for the block rules (one rule off at a time)

* `black_unacked` (`V.black`): a CPU that has not acknowledged H1 allocates inline in the global
  phase's colour (black). The state has a marked object during H1, which no `StepW` state has
  (`RInv.nomark`), so the simulation fails. `CexF4` shows how such an object loses a reachable
  object: allocated black during H1, it is stored into, and tracing never scans it.
* `held_free` (`V.share`): refill hands a region to a second CPU while the first still holds it.
  Both cursors stand at the same slot; after the first CPU's bump, the second CPU's next bump is
  enabled at an address that holds a live, reachable object.
* `copy_into_tail` (`V.tail`): the collector's copy lands in the unallocated tail of a CPU's
  block (the same holds for the kernel allocator and spawn); the CPU's next bump is at the
  address of the live copy.
-/

namespace Binman
namespace CexCR

open Classical
open Witness (lt1)

noncomputable section

def C1 : Cfg := { nt := 1, nc := 1, reg := id, nf := 8, tid := fun u => 100 + u }
def C2 : Cfg := { nt := 2, nc := 2, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }
/-- One bump slot per region: the region's own address. -/
def B1 : BCfg C1 := { adr := fun r _ => r, cap := 1, reg_adr := fun _ _ _ => rfl,
                      adr_inj := fun _ i j hi hj _ => by omega }
def B2 : BCfg C2 := { adr := fun r _ => r, cap := 1, reg_adr := fun _ _ _ => rfl,
                      adr_inj := fun _ i j hi hj _ => by omega }
def Vb : CRV := { black := true }
def Vs : CRV := { share := true }
def Vt : CRV := { tail := true }

/-! ## black_unacked -/

def b1 : St := { init with ep := init.ep + 1, cp := .h1wait, mark := fun _ => False,
                           young := fun _ => False, rstage := 0 }
def k1 : BK := { blk := upd BK.init.blk 0 (some 5), cur := upd BK.init.cur 0 0,
                 bo := upd BK.init.bo 0 true }
def b2 : St := inSt C1 Vb b1 0 0 5
def k2 : BK := { k1 with cur := upd k1.cur 0 1 }

macro "crx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  upd, init, C1, C2, D, B1, B2, Vb, Vs, Vt, inSt, alWSt, alSt, isMark, OpenOK, BK.init,
  b1, b2, k1, k2])

theorem rb1 : ReachB C1 D B1 Vb (b1, BK.init) :=
  .step .init (StepB.lift (fun _ => rfl) (fun _ => rfl)
    (Step.h1 init (by crx) ⟨lt1 (by crx), lt1 (by crx)⟩ (by crx)))
theorem rb1' : ReachB C1 D B1 Vb (b1, k1) :=
  .step rb1 (StepB.rf b1 BK.init 0 5 true (by crx) (fun _ _ => by crx) (by crx) (by crx)
    (by intro u; simp [C1]; omega) (fun _ _ _ => by crx))
theorem rb2 : ReachB C1 D B1 Vb (b2, k2) :=
  .step rb1' (StepB.inl b1 k1 0 0 5 (by crx) (by crx) (by crx) (by crx) (by crx))

/-- **Counterexample (black on an unacknowledged CPU).** With inline allocation in the global
colour, a reachable state is in H1 with a marked object: it breaks `RInv.nomark`, so it is no
`StepW` state, and the proofs of T1 to T6 do not apply to it. -/
theorem black_unacked :
    ReachB C1 D B1 Vb (b2, k2) ∧ b2.cp = .h1wait ∧ b2.mark 5 ∧ b2.cseen 0 < b2.ep ∧
    ¬ RInv C1 b2 ∧ ¬ ReachW C1 D b2 := by
  have hm : b2.mark 5 := by crx
  have hc : b2.cp = .h1wait := by crx
  have hn : ¬ RInv C1 b2 := fun I => I.nomark hc 5 hm
  exact ⟨rb2, hc, hm, by crx, hn, fun h => hn (Inv.ofReachW rfl rfl h).r⟩

/-! ## held_free -/

def h1 : St := { init with cpu := upd init.cpu 1 1 }
def j1 : BK := { blk := upd BK.init.blk 0 (some 5), cur := upd BK.init.cur 0 0,
                 bo := upd BK.init.bo 0 true }
def j2 : BK := { blk := upd j1.blk 1 (some 5), cur := upd j1.cur 1 0, bo := upd j1.bo 1 true }
def h2 : St := inSt C2 Vs h1 0 0 5
def j3 : BK := { j2 with cur := upd j2.cur 0 1 }

macro "crh" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  upd, init, C2, D, B2, Vs, inSt, alWSt, isMark, OpenOK, BK.init, h1, h2, j1, j2, j3])

theorem lt2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ u, u < 2 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0
  | 1, _ => exact h1

theorem rh1 : ReachB C2 D B2 Vs (h1, BK.init) :=
  .step .init (StepB.lift (fun _ => rfl) (fun _ => rfl)
    (Step.mg init 1 1 (by crh) (by crh) (by crh) (lt2 (by crh) (by crh))))
theorem rh2 : ReachB C2 D B2 Vs (h1, j1) :=
  .step rh1 (StepB.rf h1 BK.init 0 5 true (by crh) (fun _ _ => by crh) (by crh) (by crh)
    (by intro u; simp [C2]; omega) (fun _ hm _ => by simp [isMark, h1, init] at hm))
theorem rh3 : ReachB C2 D B2 Vs (h1, j2) :=
  .step rh2 (StepB.rf h1 j1 1 5 true (by crh) (fun h => by simp [Vs] at h) (by crh) (by crh)
    (by intro u; simp [C2]; omega) (fun _ hm _ => by simp [isMark, h1, init] at hm))
theorem rh4 : ReachB C2 D B2 Vs (h2, j3) :=
  .step rh3 (StepB.inl h1 j2 0 0 5 (by crh) (by crh) (by crh) (by crh) (by crh))

/-- **Counterexample (a held region refilled).** Two CPUs hold region 5. After CPU 0's bump, the
object at 5 is live and reachable (thread 0's slot 0), and CPU 1's next bump, at address 5, is
enabled: it allocates over the live object. -/
theorem held_free :
    ReachB C2 D B2 Vs (h2, j3) ∧ j3.blk 0 = some 5 ∧ j3.blk 1 = some 5 ∧
    B2.adr 5 (j3.cur 1) = 5 ∧ h2.live 5 ∧ Rch C2 h2 5 ∧ ¬ h2.avail C2 5 ∧
    StepB C2 D B2 Vs (h2, j3) {} (inSt C2 Vs h2 1 0 5,
      { j3 with cur := upd j3.cur 1 (j3.cur 1 + 1) }) := by
  have hR : Rch C2 h2 5 := by
    have h := Rch.ofRoot (C := C2) (s := h2) (Or.inl ⟨0, 0, by simp [C2], rfl⟩)
      (show h2.slot 0 0 = .ptr 5 0 1 by crh)
    have hf : h2.fwdA 5 = 5 := by crh
    rwa [hf] at h
  have hst := StepB.inl (C := C2) (D := D) (B := B2) (V := Vs) h2 j3 1 0 5 (by crh) (by crh)
    (by crh) (by crh) (by crh)
  have e1 : h2.cpu 1 = 1 := by crh
  rw [e1] at hst
  have e2 : j3.cur 1 = 0 := by crh
  refine ⟨rh4, by crh, by crh, rfl, by crh, hR, fun h => h.1 (by crh), ?_⟩
  simpa [B2, e2] using hst

/-! ## copy_into_tail -/

def Bw : BCfg Witness.C := { adr := fun r _ => r, cap := 1, reg_adr := fun _ _ _ => rfl,
                             adr_inj := fun _ i j hi hj _ => by omega }

/-- The witness's copy phase (`Witness.w20`), with region 3 held, closed, by CPU 0. -/
def kt : BK := { blk := upd BK.init.blk 0 (some 3), cur := upd BK.init.cur 0 0,
                 bo := upd BK.init.bo 0 false }

theorem rt20 : ReachB Witness.C Witness.D Bw Vt (Witness.w20, BK.init) :=
  ReachB.ofReach Witness.r20
theorem rt20' : ReachB Witness.C Witness.D Bw Vt (Witness.w20, kt) :=
  .step rt20 (StepB.rf Witness.w20 BK.init 0 3 false (by simp [Witness.C])
    (fun _ _ => by simp [BK.init])
    (by intro a ha; simp [Witness.C] at ha; subst ha; cy)
    (by cy) (by intro u; simp [Witness.C]; omega) (fun h => by cases h))
theorem rt21 : ReachB Witness.C Witness.D Bw Vt (Witness.w21, kt) :=
  .step rt20' (StepB.base kt kt.bo
    (Step.cpy Witness.w20 1 3 (by cx) (by cx) (by cx) (by cy) (by cx) (by cx)
      (by intro u; simp [Witness.C]; omega))
    (fun c r h => by
      by_cases hc : c = 0
      · subst hc; simp [kt, upd] at h; subst h; cy
      · simp [kt, upd, BK.init, hc] at h)
    (fun h => by simp [Vt] at h) (fun _ h => h) (fun c h => by simp [kt, upd, BK.init] at h))

/-- **Counterexample (a copy into a block's tail).** Without G10 the collector copies object 1
to address 3, the next slot of CPU 0's block: once the block reopens (`ro`), its next bump is at
the address of the live copy. -/
theorem copy_into_tail :
    ReachB Witness.C Witness.D Bw Vt (Witness.w21, kt) ∧ kt.blk 0 = some 3 ∧
    Bw.adr 3 (kt.cur 0) = 3 ∧ kt.cur 0 < Bw.cap ∧ Witness.w21.live 3 ∧
    Witness.w21.cop 1 = some 3 :=
  ⟨rt21, by simp [kt, upd], rfl, by simp [kt, upd, BK.init, Bw], by cy, by cy⟩

end

end CexCR
end Binman
