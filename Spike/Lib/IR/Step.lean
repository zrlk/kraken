/-
**IR steps over a valuation** (ISA-free).

A small-step reading of the IR instructions and terminators the lowered
bodies use, over an IR valuation `ι : Reg → Option Nat` (a register's value,
when defined). An instruction step moves to a new valuation or aborts; a
terminator step jumps to a label or returns values.

- `IRStep i ι o`: instruction `i` at `ι` has outcome `o` (`mov`, `addChk`,
  `subSat`).
- `IRTerm t ι o`: terminator `t` at `ι` has outcome `o` (`jmp`, `br eq`,
  `ret`, `tail`).
- `IRStep.det`, `IRTerm.det`: both are deterministic.
-/
import Spike.Lib.LowerNode

namespace Spike.Lib.IR

open Scc.IR
open Spike.Lib.Form (irVal)
open Spike.Lib.LowerNode (setV)

/-- **An IR step's outcome**: the next valuation, a jump with a valuation,
an abort, a return with values, or a tail call of `f` with values. -/
inductive IROut
  | next (ι : Reg → Option Nat)
  | jump (l : Scc.IR.Label) (ι : Reg → Option Nat)
  | abort (k : AbortKind)
  | ret (vs : List Nat)
  | tcall (f : Sym) (vs : List Nat)

/-- **An instruction's step**: `mov` copies a defined value; the checked
`+` stores the sum below `2^64` and aborts with `overflow` at or above it;
the saturating `-` stores the truncated difference. -/
inductive IRStep : Inst → (Reg → Option Nat) → IROut → Prop
  | mov {d : Reg} {s : Operand} {ι : Reg → Option Nat} {v : Nat} (hs : irVal ι s = some v) :
      IRStep (.mov d s) ι (.next (setV ι d v))
  | addOk {d : Reg} {a b : Operand} {ι : Reg → Option Nat} {va vb : Nat}
      (ha : irVal ι a = some va) (hb : irVal ι b = some vb) (hlt : va + vb < 2 ^ 64) :
      IRStep (.addChk d a b) ι (.next (setV ι d (va + vb)))
  | addOvf {d : Reg} {a b : Operand} {ι : Reg → Option Nat} {va vb : Nat}
      (ha : irVal ι a = some va) (hb : irVal ι b = some vb) (hge : 2 ^ 64 ≤ va + vb) :
      IRStep (.addChk d a b) ι (.abort .overflow)
  | subSat {d : Reg} {a b : Operand} {ι : Reg → Option Nat} {va vb : Nat}
      (ha : irVal ι a = some va) (hb : irVal ι b = some vb) :
      IRStep (.subSat d a b) ι (.next (setV ι d (va - vb)))

/-- **The values of a list of operands**, all defined. -/
def irVals (ι : Reg → Option Nat) : List Operand → Option (List Nat)
  | [] => some []
  | o :: os => do
    let v ← irVal ι o
    let vs ← irVals ι os
    pure (v :: vs)

/-- **A terminator's step**: `jmp` jumps; `br eq` jumps to its first label
when the operands are equal and to its second otherwise; `ret` returns its
operands' values; `tail f` tail-calls `f` with its operands' values. -/
inductive IRTerm : Term → (Reg → Option Nat) → IROut → Prop
  | jmp {l : Scc.IR.Label} {ι : Reg → Option Nat} : IRTerm (.jmp l) ι (.jump l ι)
  | brEq {a b : Operand} {t f : Scc.IR.Label} {ι : Reg → Option Nat} {va vb : Nat}
      (ha : irVal ι a = some va) (hb : irVal ι b = some vb) :
      IRTerm (.br .eq a b t f) ι (.jump (if va = vb then t else f) ι)
  | ret {os : List Operand} {ι : Reg → Option Nat} {vs : List Nat} (h : irVals ι os = some vs) :
      IRTerm (.ret os) ι (.ret vs)
  | tail {f : Sym} {os : List Operand} {ι : Reg → Option Nat} {vs : List Nat} (h : irVals ι os = some vs) :
      IRTerm (.tail f os) ι (.tcall f vs)

theorem irVals_nil (ι : Reg → Option Nat) : irVals ι [] = some [] := rfl

theorem irVals_cons {ι : Reg → Option Nat} {o : Operand} {os : List Operand} {v : Nat} {vs : List Nat}
    (h : irVal ι o = some v) (hs : irVals ι os = some vs) : irVals ι (o :: os) = some (v :: vs) := by
  simp [irVals, h, hs]

theorem irVals_length {ι : Reg → Option Nat} {os : List Operand} {vs : List Nat} (h : irVals ι os = some vs) :
    vs.length = os.length := by
  induction os generalizing vs with
  | nil => simp [irVals] at h; subst h; rfl
  | cons o os ih =>
    simp only [irVals, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, -, vs', hs, rfl⟩ := h
    simp [ih hs]

/-- **Instruction steps are deterministic.** -/
theorem IRStep.det {i : Inst} {ι : Reg → Option Nat} {o o' : IROut} (h : IRStep i ι o) (h' : IRStep i ι o') :
    o = o' := by
  cases h with
  | mov hs => cases h' with | mov hs' => rw [hs] at hs'; cases hs'; rfl
  | addOk ha hb hlt =>
    cases h' with
    | addOk ha' hb' _ => rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'; rfl
    | addOvf ha' hb' hge => rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'; omega
  | addOvf ha hb hge =>
    cases h' with
    | addOk ha' hb' hlt => rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'; omega
    | addOvf => rfl
  | subSat ha hb => cases h' with | subSat ha' hb' => rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'; rfl

/-- **Terminator steps are deterministic.** -/
theorem IRTerm.det {t : Term} {ι : Reg → Option Nat} {o o' : IROut} (h : IRTerm t ι o) (h' : IRTerm t ι o') :
    o = o' := by
  cases h with
  | jmp => cases h'; rfl
  | brEq ha hb => cases h' with | brEq ha' hb' => rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'; rfl
  | ret hs => cases h' with | ret hs' => rw [hs] at hs'; cases hs'; rfl
  | tail hs => cases h' with | tail hs' => rw [hs] at hs'; cases hs'; rfl

end Spike.Lib.IR
