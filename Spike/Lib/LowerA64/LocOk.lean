/-
**The location relation at the frame's slots** (AArch64).

An IR register's cell is its slot offset less the frame size (`rsOf`);
different registers have different cells, so a write to one register's
cell keeps every other register's value (`LocOk`, `Spike.Lib.Form`).

- `rsOf_inj`: the cells are injective.
- `locOk_bind_rsOf`: binding `d` at its cell keeps the location relation.
-/
import Spike.Lib.LowerA64.Construct
import Spike.Lib.LowerNode

namespace Spike.Lib.LowerA64

open Spike.Lib
open Scc.Emit.A64 Scc.Lower.InvA64
open Spike.Lib.LowerNode (setV locOk_bind)

/-- Different IR registers have different cells. -/
theorem rsOf_inj {cx : FnCtx} {r d : Scc.IR.Reg} {k : Int} (hr : rsOf cx r = some k) (hd : rsOf cx d = some k) :
    r = d := by
  unfold rsOf at hr hd
  cases h1 : cx.slotOff r with
  | error _ => simp [h1] at hr
  | ok o1 =>
    cases h2 : cx.slotOff d with
    | error _ => simp [h2] at hd
    | ok o2 =>
      simp only [h1, h2, Option.some.injEq] at hr hd
      exact slotOff_inj h1 (by rw [h2]; congr 1; omega)

/-- **Binding `d` at its slot keeps the location relation** (`LocOk` at
`rsOf`, the slots injective). -/
theorem locOk_bind_rsOf {cx : FnCtx} {ι : Scc.IR.Reg → Option Nat} {sl : Int → BitVec 64} {d : Scc.IR.Reg}
    {k : Int} (h : Spike.Lib.Form.LocOk (rsOf cx) ι sl) (hd : rsOf cx d = some k) (w : BitVec 64) :
    Spike.Lib.Form.LocOk (rsOf cx) (setV ι d w.toNat) (upd sl k w) :=
  locOk_bind h hd (fun _ _ _ hrd hr => hrd (rsOf_inj hr hd)) w

end Spike.Lib.LowerA64
