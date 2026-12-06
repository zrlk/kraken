import Scc.Lower.Raw
import Scc.Lower.KabiX64
import Scc.Cert.MapsCheckX64
import Scc.Test.Src

/-!
# Tests of the `--host raw` routine table, x86-64 (`Scc.Lower.X64.KabiUnit`)

On `hello1.w` and `hello.w`, the raw unit with its own routine table (`emitAllUnit`):

* its trampolines are `jmp *scc_kabi_n(%rip)`, one per slot of `Tcb.kabiSlotsX64` (17, though
  neither source uses device memory) in slot order, between
  `scc_kabi_start` and `scc_kabi_end`, 6 bytes each (`FF /4`, `%rip` base, 32-bit displacement);
* the table follows `scc_text_end`: section `.scc_kabi`, 4 KiB aligned, `scc_kabi`, the magic, the
  slot count, one zero word per slot labelled `scc_kabi_n`, padding to 4 KiB;
* every other item is the emitter's (`emitAll`), and the text's labels are the same but for the
  trampolines of `Tcb.kabiSlotsDev`, before `scc_kabi_end`;
* every item re-parses with Kraken's parser, the tables check passes (`MapsX64.checkTables`), the
  trampolines precede every block entry (`kabiFirst`), and the listing is printed;
* without `--host raw`, or on items without the emitter's trampolines, it is refused.
-/

namespace Scc.Test.RawKabiX64

open Scc.IR Scc.Emit.X64

def hello1Src : String := w_src% "Scc/Test/hello1.w"
def helloSrc : String := w_src% "Scc/Test/hello.w"

/-- The lowering of a source for `host`. -/
def lowered (src : String) (host : Host) : Except String Lower.Lowered := do
  let c ← match Frontend.run src with
    | .ok c => pure c
    | .error _ => throw "frontend error"
  Lower.lowerIRHost { arch := .x64, host } c.prog

/-- The default raw emission and the unit one. -/
def both (src : String) : Except String (Lower.X64.Emitted × Lower.X64.Emitted) := do
  let l ← lowered src .raw
  pure (← Lower.X64.emitAll l, ← Lower.X64.KabiUnit.emitAllUnit l)

def hello1 := both hello1Src
def hello := both helloSrc

/-- The text items: up to `scc_text_end`. -/
def textOf (its : List Item) : List Item :=
  its.takeWhile fun | .d (.label l) => l != StackMap.textEndSym | _ => true

/-- Whether an item is the label `l`. -/
def isEnd (l : String) : Item → Bool
  | .d (.label m) => m == l
  | _ => false

/-- The labels of the text. -/
def labels (its : List Item) : List String :=
  (textOf its).filterMap fun | .d (.label l) => some l | _ => none

/-- The items after the trampolines (`scc_kabi_end`), with the table's items right after
`scc_text_end` dropped when they are there. -/
def afterKabi (its : List Item) : List (Option String) :=
  let r := (its.dropWhile fun (it : Item) => !isEnd Tcb.kabiEndSym it).drop 1
  let t := r.takeWhile fun (it : Item) => !isEnd StackMap.textEndSym it
  let rest := r.drop t.length
  let tbl := Lower.X64.KabiUnit.tableItems
  let after := rest.drop 1
  let hasTbl := (after.take tbl.length).map (·.line?) == tbl.map (·.line?)
  (t ++ rest.take 1 ++ (if hasTbl then after.drop tbl.length else after)).map (·.line?)

/-- The default emission's text labels with the trampolines of `Tcb.kabiSlotsDev` before
`scc_kabi_end`, where the unit has them. -/
def withDev (ls : List String) : List String :=
  ls.flatMap fun l => if l == Tcb.kabiEndSym then Tcb.kabiSlotsDev.map (·.1) ++ [l] else [l]

/-- The facts of the module docstring for one source. -/
def allOk (r : Except String (Lower.X64.Emitted × Lower.X64.Emitted)) : Bool :=
  match r with
  | .ok (d, u) =>
    labels u.items == withDev (labels d.items) &&
      afterKabi u.items == afterKabi d.items &&
      -- each of the 14 default trampolines (5 items) becomes 4 items; the 3 device-memory ones are new
      u.items.length == d.items.length + Lower.X64.KabiUnit.tableItems.length +
        4 * Tcb.kabiSlotsDev.length - Tcb.kabiSlots.length &&
      u.items.all (·.roundTrips) &&
      (Scc.Cert.MapsX64.checkTables { arch := .x64, host := .raw } u.low.ir u.items u.safepoints).toOption.isSome &&
      (kabiFirst u.items).toOption.isSome &&
      u.listing.toOption.isSome
  | .error _ => false

#guard allOk hello1
#guard allOk hello

-- The first two trampolines, then the last one.
/--
info: scc_kabi_start:
scc_rt_alloc:
	jmp *scc_kabi_0(%rip)
scc_rt_alloc_tcb:
	jmp *scc_kabi_1(%rip)
-/
#guard_msgs in
#eval match hello1 with
  | .ok (_, u) =>
    let ds := ((textOf u.items).filter fun (it : Item) => match it with | .d _ => true | _ => false)
    IO.println (String.intercalate "\n" (((ds.drop 1).take 5).filterMap Item.line?))
  | .error e => IO.println e

-- The table, as printed (the slot words between the second and the last elided).
/--
info: scc_text_end:

	.section .scc_kabi,"aw",@progbits
	.balign 4096
	.globl scc_kabi
scc_kabi:
	.quad 3551442629361353555
	.quad 17
scc_kabi_0:
	.quad 0
scc_kabi_1:
	.quad 0
…
scc_kabi_16:
	.quad 0
	.balign 4096
-/
#guard_msgs in
#eval match hello1 with
  | .ok (_, u) =>
    let r := u.items.dropWhile fun (it : Item) => !isEnd StackMap.textEndSym it
    let ls := (r.take (1 + Lower.X64.KabiUnit.tableItems.length)).filterMap Item.line?
    IO.println (String.intercalate "\n" (ls.take 12 ++ ["…"] ++ (ls.drop (ls.length - 3))))
  | .error e => IO.println e

-- The trampoline's jump is 6 bytes (`ff 25 <rel32>`), as GNU `as` assembles it.
#guard Size.sizeOf (i64 (.jmp (.mem (ripSym "scc_kabi_0")))) false == some 6
#guard Size.sizeOf (i64 (.jmp (.mem (ripSym "scc_kabi_0")))) true == some 6

-- The tables reader classifies the unit trampolines' `jmp *scc_kabi_n(%rip)` only in
-- `[scc_kabi_start, scc_kabi_end)`: the same jump right after `scc_rt_main`'s symbol leaves the
-- text unclassified (`Scc.Cert.MapsX64.classifyIn`, unchanged).
#guard match hello1 with
  | .ok (_, u) =>
    let jm : Item := .d (i64 (.jmp (.mem (ripSym "scc_kabi_0"))))
    let ins := u.items.flatMap fun it => match it with
      | .d (.label "scc_rt_main") => [it, jm]
      | _ => [it]
    ins.length == u.items.length + 1 &&
      (Scc.Cert.MapsX64.itemsOf u.items (Scc.Cert.MapsX64.unitSizes u.items)).toOption.isSome &&
      (Scc.Cert.MapsX64.itemsOf ins (Scc.Cert.MapsX64.unitSizes ins)).toOption.isNone
  | .error _ => false

-- Refusals: a Linux program; items without the default trampolines (twice in a row: the
-- unit items themselves).
/-- info: "raw routine table: needs --host raw" -/
#guard_msgs in
#eval match lowered hello1Src .linux >>= (Lower.X64.KabiUnit.emitAllUnit ·) with
  | .ok _ => "accepted" | .error e => e
/-- info: "raw routine table: the trampolines are not the default ones" -/
#guard_msgs in
#eval match hello1 with
  | .ok (_, u) => match Lower.X64.KabiUnit.toUnit u.items with
    | .ok _ => "accepted" | .error e => e
  | .error e => e

end Scc.Test.RawKabiX64
