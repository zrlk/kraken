import Scc.Emit.Kabi
import Scc.Lower.SpecX64

/-!
# `--host raw`, x86-64: the routine table in the unit

A `--host raw` unit holds its own routine table (`Scc.Emit.Kabi`), and the trampoline of slot `n`
is one jump through its slot's word, `pc`-relatively: `jmp *scc_kabi_n(%rip)` (6 bytes, `FF /4`
with a `%rip` base and a 32-bit displacement). This is the only raw form scc writes.

The emitter itself (`Scc.Emit.X64.emitKabi`, which proofs about the emitter unfold) still writes
trampolines that read the table's address from the TCB (`movq %fs:96, %r11; jmp *8n(%r11)`);
`toUnit` rewrites the emitter's items: it replaces those trampolines (exactly `emitKabi`'s items,
from `scc_kabi_start` to `scc_kabi_end`) by the unit ones (`unitKabi`), and puts the table's
section (`tableItems`) right after `scc_text_end`. Everything else is the emitter's, byte for
byte; the labels of the text are the same but for the three trampolines of `Tcb.kabiSlotsDev`
(which `kabiFirst` accepts), so `kabiFirst` and the safepoints are unchanged.
`unitE` applies it to an emission (the GC tables are recomputed from the rewritten items, since
the text's sizes change), and `emitAllUnit` is `Scc.Lower.X64.emitAll` followed by `unitE`.
`scc-x64` runs `unitE` on every raw emission.

Every unit has the 17 slots of `Tcb.kabiSlotsX64`, whether or not it uses device memory: the
trampolines of `Tcb.kabiSlotsDev` come after the others, still between `scc_kabi_start` and
`scc_kabi_end`, and the table has 17 slots. The slot count is the ISA's, never the unit's.

Untrusted: raw units are not certified (`Scc.Lower.Raw`).
-/

namespace Scc.Lower.X64.KabiUnit

open Scc.IR Scc.Emit.X64

/-- The items an `E` action writes, in order. -/
def itemsOf (m : E Unit) : Except String (List Item) := do
  let ((), s) ← m.run {}
  pure s.out.reverse

/-- The unit trampolines: as `emitKabi`, but the trampoline of slot `n` is
`jmp *scc_kabi_n(%rip)` (`Scc.Emit.Kabi.slotSym`), one per slot of `Tcb.kabiSlotsX64` (so the
trampolines of `Tcb.kabiSlotsDev` too). -/
def unitKabi : E Unit := do
  dir s!".globl {Tcb.kabiStartSym}"
  lbl Tcb.kabiStartSym
  for (f, n) in Tcb.kabiSlotsX64 do
    dir s!".type {f}, @function"
    lbl f
    ins (i64 (.jmp (.mem (ripSym (Scc.Emit.Kabi.slotSym n)))))
    dir s!".size {f}, .-{f}"
  dir s!".globl {Tcb.kabiEndSym}"
  lbl Tcb.kabiEndSym

/-- The table's items (`Scc.Emit.Kabi.lines` with the slots of `Tcb.kabiSlotsX64`), after a
blank line. -/
def tableItems : List Item :=
  .blank :: (Scc.Emit.Kabi.lines "@progbits" Tcb.kabiSlotsX64).map fun
    | .inl s => .dir s
    | .inr l => .d (.label l)

/-- Whether an item is the label `l`. -/
def isLabel (l : String) : Item → Bool
  | .d (.label m) => m == l
  | _ => false

/-- The printed line of an item, to compare item lists (`Item` has no `BEq`). -/
def line (it : Item) : Option String := (render [it]).toOption

/-- **The unit form of a raw unit's items**: the default trampolines (which must be exactly
`emitKabi`'s items) replaced by `unitKabi`'s, and the table (`tableItems`) right after the
label `scc_text_end`. Fails when either is not found. -/
def toUnit (its : List Item) : Except String (List Item) := do
  let old ← itemsOf (emitKabi)
  let new ← itemsOf unitKabi
  let pre := its.takeWhile (!isLabel Tcb.kabiStartSym ·)
  -- `emitKabi` starts with its `.globl` line, just before the start label
  let some (.dir g) := pre.getLast? | throw "raw routine table: no default trampolines"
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
  pure (pre ++ new ++ body ++ endL :: tableItems ++ tail.drop 1)

/-- **An emission in the unit form**: the items of the raw emission `e` through `toUnit`, every
field computed from the items recomputed (so it composes with the other item rewrites, such as
`Scc.Lower.X64.Restricted.foldChecks`). Fails unless the program is a raw one. -/
def unitE (e : Emitted) (gw : Option (List (Array (List Int) × List (List Nat))) := none) :
    Except String Emitted := do
  if e.low.ir.host != .raw then throw "raw routine table: needs --host raw"
  let items ← toUnit e.items
  let tables := tablesOf e.low.ir items gw
  pure { e with items, prog := textDirectives items,
                secs := Scc.Emit.Data.Secs.ofProgram e.low.ir.data
                  (if e.low.ir.growth.isSome then some e.safepoints else none) (tblOf tables),
                tables }

/-- **The x86-64 emission of a raw unit with its own routine table**: `emitAll`, with the items
in the unit form (`unitE`). Fails unless the program is a raw one. -/
def emitAllUnit (l : Lowered) (gw : Option (List (Array (List Int) × List (List Nat))) := none) :
    Except String Emitted := do
  unitE (← emitAll l gw) gw

end Scc.Lower.X64.KabiUnit
