/-
**The single-thread source parameters** of the compiler theorems
(`Spike/Lib/LowerA64/Correct.lean`, `Spike/Lib/LowerX64/Correct.lean`):
`srcP1 arch b`, the memory model `arch`, one thread (`cap := 1`), the start at
`main` at label base `b` (`init := mainInit b`), no extern step (`hooks = none`).
A certificate states them at its program's label base, `srcP1 arch (labelBase p)`;
the compiler theorems hold at every base.

They restrict the source semantics to one thread running `main` from its
start, with no spawn and no extern call: the programs `Accepted0` admits.
`ret0.w`'s parameters `ret0P` (`Spike/Lib/Ret0Src.lean`) are these
(`srcP1_eq_ret0P`); nothing in them is specific to `ret0`.
-/
import Spike.Lib.Ret0Src

namespace Spike.Lib

open Scc.Sem

/-- **The single-thread source parameters**: the memory model `arch`, one
thread, the `main` start at label base `b`, no extern step. -/
def srcP1 (arch : WeakMem.Arch) (b : Nat) : SrcSem.SrcParams where
  arch := arch
  cap := 1
  init := SrcSem.mainInit b

theorem srcP1_hooks (arch : WeakMem.Arch) (b : Nat) : (srcP1 arch b).hooks = SrcSem.SrcHooks.none := rfl

/-- The start of `srcP1 arch b` is `main`'s at label base `b` (`A64Consumer.s0 b`). -/
theorem srcP1_init (arch : WeakMem.Arch) (b : Nat) :
    (srcP1 arch b).init { SrcSem.mainStart with lbase := b } :=
  rfl

/-- `ret0.w`'s source parameters are the single-thread ones. -/
theorem srcP1_eq_ret0P : srcP1 = Spike.Lib.Ret0Src.ret0P := rfl

end Spike.Lib
