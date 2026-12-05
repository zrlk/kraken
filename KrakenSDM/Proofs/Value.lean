module

public import KrakenSDM.Statement

/-!
# `ConstExpr.value` is Kraken's evaluation

The statement values an instruction's constants with `ConstExpr.value`, a pure copy of Kraken's
`ConstExpr.interp`. If the copy disagreed, the encoder would write different numbers from the ones
Kraken computes with; if it gave `none` too often, theorems would be vacuous. `interp_value` says
neither happens: Kraken proves something about a constant exactly when `value` gives it a value,
and then about that value.
-/

@[expose] public section

namespace KrakenSDM

theorem interp_value [Labels] (e : ConstExpr) (p : Std.Rco Int64) (ret : Int64 → Effects)
    (post : MachineState → Prop) :
    (e.interp p ret).All post ↔ ∃ v, e.value p = some v ∧ (ret v).All post := by
  induction e generalizing ret with
  | label l =>
    simp only [ConstExpr.interp, Effects.All_resolve_label, ConstExpr.value]
    cases label? l <;> simp
  | int64 i => simp [ConstExpr.interp, ConstExpr.value]
  | before_current_instruction => simp [ConstExpr.interp, ConstExpr.value]
  | after_current_instruction => simp [ConstExpr.interp, ConstExpr.value]
  | add a b iha ihb =>
    simp only [ConstExpr.interp, ConstExpr.value, iha, ihb]
    cases a.value p <;> cases b.value p <;> simp [Option.bind]
  | sub a b iha ihb =>
    simp only [ConstExpr.interp, ConstExpr.value, iha, ihb]
    cases a.value p <;> cases b.value p <;> simp [Option.bind]

end KrakenSDM
