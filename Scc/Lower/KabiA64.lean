import Scc.Emit.Kabi
import Scc.Lower.SpecA64

/-!
# `--host raw`, AArch64: the routine table in the unit

A `--host raw` unit holds its own routine table (`Scc.Emit.Kabi`), and the trampoline of slot `n`
forms the address of its slot's word pc-relatively, loads it and branches: `adrp x16, scc_kabi_n;
add x16, x16, :lo12:scc_kabi_n; ldr x16, [x16]; br x16` (`Scc.Emit.A64.addrOf`). This is the
only raw form scc writes.

The emitter itself (`Scc.Emit.A64.kabiItems`) still writes trampolines that read the TCB
(`mrs x16, tpidr_el0; ldr x16, [x16, #96]; ldr x16, [x16, #8n]; br x16`); `toUnit` rewrites the
emitter's items: it replaces those trampolines (exactly `kabiItems`) by the unit ones
(`unitKabi`), and puts the table's section (`tableItems`) right after `scc_text_end`. Everything
else is the emitter's; the labels of the text are the same, so `kabiFirst` and the safepoints
are unchanged. `unitE` applies it to an emission, and `emitAllUnit` is `Scc.Lower.A64.emitAll`
followed by `unitE`. `scc-arm` runs `unitE` on every raw emission.

Untrusted: raw units are not certified (`Scc.Lower.Raw`).
-/

namespace Scc.Lower.A64.KabiUnit

open Scc.IR Scc.Emit.A64

/-- The unit trampolines: as `kabiItems`, but the trampoline of slot `n` loads its routine
from the unit's table, at the label `Scc.Emit.Kabi.slotSym n`. -/
def unitKabi : List Item :=
  [.raw s!".globl {Tcb.kabiStartSym}", lbl Tcb.kabiStartSym] ++
  Tcb.kabiSlots.flatMap (fun (f, n) =>
    [.raw s!".type {f}, %function", lbl f] ++
    addrOf scratch0 (Scc.Emit.Kabi.slotSym n) ++
    ldrOff .W64 scratch0 (xs scratch0) 0 ++
    [tailReg scratch0, .raw s!".size {f}, .-{f}"]) ++
  [.raw s!".globl {Tcb.kabiEndSym}", lbl Tcb.kabiEndSym]

/-- The table's items (`Scc.Emit.Kabi.lines`). -/
def tableItems : List Item :=
  (Scc.Emit.Kabi.lines "%progbits").map fun
    | .inl s => .raw s
    | .inr l => lbl l

/-- Whether an item is the label `l`. -/
def isLabel (l : String) : Item → Bool
  | .d (.label m) => m == l
  | _ => false

/-- The printed line of an item, to compare item lists (`Item` has no `BEq`). -/
def line (it : Item) : Option String := (render [it]).toOption

/-- **The unit form of a raw unit's items**: the default trampolines (which must be exactly
`kabiItems`) replaced by `unitKabi`, and the table (`tableItems`) right after the label
`scc_text_end`. Fails when either is not found. -/
def toUnit (its : List Item) : Except String (List Item) := do
  let old := kabiItems
  let pre := its.takeWhile (!isLabel Tcb.kabiStartSym ·)
  -- `kabiItems` starts with its `.globl` line, just before the start label
  let some (.raw g) := pre.getLast? | throw "raw routine table: no default trampolines"
  unless g == s!".globl {Tcb.kabiStartSym}" do throw "raw routine table: no default trampolines"
  let pre := pre.dropLast
  let rest := its.drop pre.length
  let seg := rest.take old.length
  unless seg.map line == old.map line do
    throw "raw routine table: the trampolines are not the default ones"
  let rest := rest.drop old.length
  let body := rest.takeWhile (!isLabel StackMap.textEndSym ·)
  let tail := rest.drop body.length
  let some endL := tail.head? | throw s!"raw routine table: no {StackMap.textEndSym}"
  pure (pre ++ unitKabi ++ body ++ endL :: tableItems ++ tail.drop 1)

/-- **An emission in the unit form**: the items of the raw emission `e` through `toUnit`, every
field computed from the items recomputed (so it composes with the other item rewrites, such as
`Scc.Lower.A64.Restricted.foldChecks`). Fails unless the program is a raw one. -/
def unitE (e : Emitted) (gw : Option (List (Array (List Int) × List (List Nat))) := none) :
    Except String Emitted := do
  if e.low.ir.host != .raw then throw "raw routine table: needs --host raw"
  let items ← toUnit e.items
  let tables := tablesOf e.low.ir items gw
  pure { e with items, prog := textDirectives items,
                secs := Scc.Emit.Data.Secs.ofProgram e.low.ir.data
                  (if e.low.ir.growth.isSome then some e.safepoints else none) (tblOf tables),
                tables }

/-- **The AArch64 emission of a raw unit with its own routine table**: `emitAll`, with the items
in the unit form (`unitE`). Fails unless the program is a raw one. -/
def emitAllUnit (l : Lowered) (gw : Option (List (Array (List Int) × List (List Nat))) := none) :
    Except String Emitted := do
  unitE (← emitAll l gw) gw

end Scc.Lower.A64.KabiUnit
