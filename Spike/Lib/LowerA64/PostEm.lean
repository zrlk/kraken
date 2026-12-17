/-
**scc's AArch64 emission with its instruction list replaced** (untrusted;
the twin of `Spike/Lib/LowerX64/PostEm.lean`): `lowerAllW cfg p pr` is
`lowerAll cfg p` with the instruction list `pr` where the lowering succeeds
(and the empty list where it fails, so that A11 still refutes the failed
lowering). Its IR, data sections and stack need table are `lowerAll`'s by
definition.

- `lowerAllW_self`: at `lowerAll`'s own instruction list it is `lowerAll`.
- `lowerAll?_ok_of_placeOKW`, `lowerAllW_ok`: the lowering succeeds on an
  output passing `placeOKAt`.
- `ofEmittedW_final`: the output after the granule pass (`ofFinal`) is
  `Out.ofEmitted` of `lowerAllW` at the pass's loaded program.
-/
import Spike.Lib.LowerA64.CorrectFinal

namespace Spike.Lib.LowerA64

open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64

/-- **The instruction list `pr` where the lowering succeeds**, empty where it
fails. Irreducible: unfolding it would evaluate the lowering. -/
@[irreducible] def progW (cfg : Scc.Config) (p : CoreTerm.Prog) (pr : _root_.Program) : _root_.Program :=
  match Scc.Lower.A64.lowerAll? cfg p with
  | .ok _ => pr
  | .error _ => []

/-- **Where the lowering succeeds, `progW` is `pr`.** -/
theorem progW_ok {cfg : Scc.Config} {p : CoreTerm.Prog} {pr : _root_.Program} {em : Scc.Lower.A64.Emitted}
    (h : Scc.Lower.A64.lowerAll? cfg p = .ok em) : progW cfg p pr = pr := by
  simp only [progW, h]

/-- **scc's emission with the instruction list `pr`** where the lowering
succeeds (module docstring). -/
abbrev lowerAllW (cfg : Scc.Config) (p : CoreTerm.Prog) (pr : _root_.Program) : Scc.Lower.A64.Emitted :=
  { Scc.Lower.A64.lowerAll cfg p with prog := progW cfg p pr }

/-- **The output names the lowering's IR** (`lowerAll_place_ir` at `lowerAllW`). -/
theorem lowerAllW_place_ir (cfg : Scc.Config) (p : CoreTerm.Prog) (pr : _root_.Program) :
    (Out.ofEmitted (lowerAllW cfg p pr)).place.ir = some (Scc.Lower.A64.lowerAll cfg p).low.ir := rfl

/-- **At its own instruction list, `lowerAllW` is `lowerAll`.** -/
theorem lowerAllW_self (cfg : Scc.Config) (p : CoreTerm.Prog) :
    lowerAllW cfg p (Scc.Lower.A64.lowerAll cfg p).prog = Scc.Lower.A64.lowerAll cfg p := by
  unfold lowerAllW
  cases he : Scc.Lower.A64.lowerAll? cfg p with
  | ok e => simp only [progW, Scc.Lower.A64.lowerAll, he]
  | error _ => simp only [progW, Scc.Lower.A64.lowerAll, he]; rfl

/-- **The lowering succeeds on an output passing `placeOKAt`**
(`lowerAll?_ok_of_placeOKC` at `lowerAllW`). -/
theorem lowerAll?_ok_of_placeOKW {cfg : Scc.Config} {p : CoreTerm.Prog} {pr : _root_.Program}
    {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (lowerAllW cfg p pr)) = true) :
    ∃ em, Scc.Lower.A64.lowerAll? cfg p = .ok em := by
  cases he : Scc.Lower.A64.lowerAll? cfg p with
  | ok em => exact ⟨em, rfl⟩
  | error _ =>
    have hd : lowerAllW cfg p pr = default := by
      unfold lowerAllW Scc.Lower.A64.lowerAll
      simp only [progW, he]
      rfl
    rw [hd] at h
    have h0 : placeOKAt pcfg Λ (Out.ofEmitted (default : Scc.Lower.A64.Emitted)) = false := by
      simp [placeOKAt, Checks.ok, checks, show a11 (Out.ofEmitted (default : Scc.Lower.A64.Emitted)) ⟨Λ⟩ = false
        from rfl]
    exact absurd h (by rw [h0]; decide)

/-- `lowerAll?_ok_of_placeOKW` under the name the W copies use. -/
theorem lowerAllW_ok {cfg : Scc.Config} {p : CoreTerm.Prog} {pr : _root_.Program}
    {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (lowerAllW cfg p pr)) = true) :
    ∃ em, Scc.Lower.A64.lowerAll? cfg p = .ok em :=
  lowerAll?_ok_of_placeOKW h

/-- **The post-pass output is `Out.ofEmitted` of `lowerAllW`** at the pass's
loaded program, given the stages of the lowering and the emitter. -/
theorem ofEmittedW_final {cfg : Scc.Config} {p : CoreTerm.Prog} {ir : Scc.IR.Program} {setup : Bool}
    {items final tits : List Scc.Emit.A64.Item} {sps : List Scc.Emit.A64.Safepoint}
    {tbl : List Kraken.DataImage.Item}
    (h1 : lowered1 cfg p = some (ir, setup)) (h2 : Scc.Emit.A64.emitItemsMaps ir = .ok (items, sps))
    (h3 : Scc.Lower.A64.tablesOf ir items cfg.gcWit = .ok (tits, tbl)) :
    Out.ofEmitted (lowerAllW cfg p (Scc.Cert.Granule.A64.textCells final)) =
      Scc.Cert.Granule.A64.ofFinal (ir, items, sps, tbl, (Scc.Lower.stackNeed .arm ir).toOption, setup) final := by
  unfold lowered1 at h1
  split at h1
  · rename_i l hl
    cases h1
    unfold lowerAllW Scc.Lower.A64.lowerAll
    simp only [progW, Scc.Lower.A64.lowerAll?, hl, bind, Except.bind, Scc.Lower.A64.emitAll, h2, h3,
      Scc.Lower.A64.tblOf, pure, Except.pure]
    rfl
  · cases h1

end Spike.Lib.LowerA64

/-- info: 'Spike.Lib.LowerA64.ofEmittedW_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.ofEmittedW_final
