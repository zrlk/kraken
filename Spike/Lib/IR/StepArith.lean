/-
**Scalar IR instructions as steps** (ISA-free): the zero extension of the
low 32 bits, the wrapping `+` and `*`, and the unsigned `select`, over an IR
valuation `ι`. These are the instructions of `print`'s argument block
(`Scc/Lower/Term.lean`, `callBlock`'s `.print` case), which `Scc.Lower`
emits as `ext false .w32`, `bin .add`, `bin .mul` and `select .ult`.

- `IRArith i ι o`: instruction `i` at `ι` has outcome `o` (a next valuation).
- `IRArith.det`: deterministic.
-/
import Spike.Lib.IR.Step

namespace Spike.Lib.IR

open Scc.IR
open Spike.Lib.Form (irVal)
open Spike.Lib.LowerNode (setV)

/-- **A scalar instruction's step**: `d` takes the low 32 bits of `a`, the
sum or product modulo `2^64`, or `t`'s value when `a`'s is below `b`'s and
`f`'s otherwise. -/
inductive IRArith : Inst → (Reg → Option Nat) → IROut → Prop
  | ext32 {d : Reg} {a : Operand} {ι : Reg → Option Nat} {va : Nat} (ha : irVal ι a = some va) :
      IRArith (.ext false .w32 d a) ι (.next (setV ι d (va % 2 ^ 32)))
  | add {d : Reg} {a b : Operand} {ι : Reg → Option Nat} {va vb : Nat}
      (ha : irVal ι a = some va) (hb : irVal ι b = some vb) :
      IRArith (.bin .add d a b) ι (.next (setV ι d ((va + vb) % 2 ^ 64)))
  | mul {d : Reg} {a b : Operand} {ι : Reg → Option Nat} {va vb : Nat}
      (ha : irVal ι a = some va) (hb : irVal ι b = some vb) :
      IRArith (.bin .mul d a b) ι (.next (setV ι d ((va * vb) % 2 ^ 64)))
  | selUlt {d : Reg} {a b t f : Operand} {ι : Reg → Option Nat} {va vb vt vf : Nat}
      (ha : irVal ι a = some va) (hb : irVal ι b = some vb) (ht : irVal ι t = some vt)
      (hf : irVal ι f = some vf) :
      IRArith (.select .ult d a b t f) ι (.next (setV ι d (if va < vb then vt else vf)))

/-- **Scalar steps are deterministic.** -/
theorem IRArith.det {i : Inst} {ι : Reg → Option Nat} {o o' : IROut} (h : IRArith i ι o)
    (h' : IRArith i ι o') : o = o' := by
  cases h with
  | ext32 ha => cases h' with | ext32 ha' => rw [ha] at ha'; cases ha'; rfl
  | add ha hb => cases h' with | add ha' hb' => rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'; rfl
  | mul ha hb => cases h' with | mul ha' hb' => rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'; rfl
  | selUlt ha hb ht hf =>
    cases h' with
    | selUlt ha' hb' ht' hf' =>
      rw [ha] at ha'; rw [hb] at hb'; rw [ht] at ht'; rw [hf] at hf'
      cases ha'; cases hb'; cases ht'; cases hf'; rfl

end Spike.Lib.IR
