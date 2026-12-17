/-
**The location relation at the frame's slots** (x86-64).

An IR register's cell is its slot offset (`rsOf`); in a well-formed frame
(`FrameOk`) the cells are negative multiples of 8 inside the frame and
different registers have different cells, so a write to one register's
cell keeps every other register's value (`LocOk`, `Spike.Lib.Form`).

- `rsOf_bounds`, `rsOf_inj`: a cell's bounds; the cells are injective.
- `locOk_bind_rsOf`: binding `d` at its cell keeps the location relation.
-/
import Spike.Lib.LowerX64.Construct
import Spike.Lib.LowerNode

namespace Spike.Lib.LowerX64

open Spike.Lib
open Scc.Lower.InvX64
open Spike.Lib.LowerNode (setV locOk_bind)

/-- A slot's bounds: a negative multiple of 8 inside the frame. -/
theorem rsOf_bounds {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) {r : Scc.IR.Reg} {k : Int}
    (h : rsOf fr r = some k) : k ≤ -8 ∧ k % 8 = 0 ∧ -k ≤ (fr.size : Int) := by
  obtain ⟨areas, f, hsl, hsz⟩ := hf
  unfold rsOf at h
  cases h1 : fr.slotOff r {} with
  | error _ => simp [h1] at h
  | ok q =>
    obtain ⟨o, s'⟩ := q
    simp only [h1, Option.some.injEq] at h
    subst h
    obtain ⟨h8, hm, hle, hsize⟩ := slotOff_bounds hsl hsz h1
    refine ⟨h8, hm, by omega⟩

/-- Different IR registers have different cells. -/
theorem rsOf_inj {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) {r d : Scc.IR.Reg} {k : Int}
    (hr : rsOf fr r = some k) (hd : rsOf fr d = some k) : r = d := by
  obtain ⟨areas, f, hsl, -⟩ := hf
  unfold rsOf at hr hd
  cases h1 : fr.slotOff r {} with
  | error _ => simp [h1] at hr
  | ok q1 =>
    cases h2 : fr.slotOff d {} with
    | error _ => simp [h2] at hd
    | ok q2 =>
      obtain ⟨o1, s1⟩ := q1
      obtain ⟨o2, s2⟩ := q2
      simp only [h1, h2, Option.some.injEq] at hr hd
      subst hr hd
      exact slotOff_inj hsl h1 h2

/-- **Binding `d` at its slot keeps the location relation** (`LocOk` at
`rsOf`, the slots injective in a well-formed frame). -/
theorem locOk_bind_rsOf {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) {ι : Scc.IR.Reg → Option Nat}
    {sl : Int → BitVec 64} {d : Scc.IR.Reg} {k : Int} (h : Spike.Lib.Form.LocOk (rsOf fr) ι sl)
    (hd : rsOf fr d = some k) (w : BitVec 64) :
    Spike.Lib.Form.LocOk (rsOf fr) (setV ι d w.toNat) (upd sl k w) :=
  locOk_bind h hd (fun _ _ _ hrd hr => hrd (rsOf_inj hf hr hd)) w

end Spike.Lib.LowerX64
