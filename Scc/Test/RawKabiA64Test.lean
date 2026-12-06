import Scc.Lower.Raw
import Scc.Lower.KabiA64
import Scc.Cert.MapsCheckA64
import Scc.Test.Src

/-!
# Tests of the `--host raw` routine table, AArch64 (`Scc.Lower.A64.KabiUnit`)

On `hello1.w` and `hello.w`, the raw unit with its own routine table (`emitAllUnit`):

* its trampolines are `adrp x16, scc_kabi_n; add x16, x16, :lo12:scc_kabi_n; ldr x16, [x16];
  br x16`, one per slot in slot order, between `scc_kabi_start` and `scc_kabi_end`;
* the table follows `scc_text_end`: section `.scc_kabi`, 4 KiB aligned, `scc_kabi`, the magic, the
  slot count, one zero word per slot labelled `scc_kabi_n`, padding to 4 KiB;
* every other item is the emitter's (`emitAll`), and the text's labels are the same;
* the items re-parse with Kraken's parser (`roundTrips`), the tables check passes
  (`MapsA64.checkTables`), the trampolines precede every block entry (`kabiFirst`), and the
  listing is printed;
* without `--host raw`, or on items without the emitter's trampolines, it is refused.
-/

namespace Scc.Test.RawKabiA64

open Scc.IR Scc.Emit.A64

def hello1Src : String := w_src% "Scc/Test/hello1.w"
def helloSrc : String := w_src% "Scc/Test/hello.w"

/-- The lowering of a source for `host`. -/
def lowered (src : String) (host : Host) : Except String Lower.Lowered := do
  let c ← match Frontend.run src with
    | .ok c => pure c
    | .error _ => throw "frontend error"
  Lower.lowerIRHost { arch := .arm, host } c.prog

/-- The default raw emission and the unit one. -/
def both (src : String) : Except String (Lower.A64.Emitted × Lower.A64.Emitted) := do
  let l ← lowered src .raw
  pure (← Lower.A64.emitAll l, ← Lower.A64.KabiUnit.emitAllUnit l)

def hello1 := both hello1Src
def hello := both helloSrc

/-- Whether an item is the label `l`. -/
def isEnd (l : String) : Item → Bool
  | .d (.label m) => m == l
  | _ => false

/-- The text items: up to `scc_text_end`. -/
def textOf (its : List Item) : List Item :=
  its.takeWhile fun (it : Item) => !isEnd StackMap.textEndSym it

/-- The labels of the text. -/
def labels (its : List Item) : List String :=
  (textOf its).filterMap fun | .d (.label l) => some l | _ => none

/-- The items after the trampolines (`scc_kabi_end`), with the table's items right after
`scc_text_end` dropped when they are there. -/
def afterKabi (its : List Item) : List String :=
  let r := (its.dropWhile fun (it : Item) => !isEnd Tcb.kabiEndSym it).drop 1
  let t := r.takeWhile fun (it : Item) => !isEnd StackMap.textEndSym it
  let rest := r.drop t.length
  let tbl := Lower.A64.KabiUnit.tableItems
  let after := rest.drop 1
  let hasTbl := (after.take tbl.length).map (·.render) == tbl.map (·.render)
  (t ++ rest.take 1 ++ (if hasTbl then after.drop tbl.length else after)).map (·.render)

/-- The facts of the module docstring for one source. -/
def allOk (r : Except String (Lower.A64.Emitted × Lower.A64.Emitted)) : Bool :=
  match r with
  | .ok (d, u) =>
    labels u.items == labels d.items &&
      afterKabi u.items == afterKabi d.items &&
      u.items.length == d.items.length + Lower.A64.KabiUnit.tableItems.length &&
      roundTrips u.items &&
      (Scc.Cert.MapsA64.checkTables { arch := .arm, host := .raw } u.low.ir u.items u.safepoints).toOption.isSome &&
      (kabiFirst u.items).toOption.isSome &&
      u.listing.toOption.isSome
  | .error _ => false

#guard allOk hello1
#guard allOk hello

-- The first two trampolines.
/--
info: scc_kabi_start:
scc_rt_alloc:
	adrp x16, scc_kabi_0
	add x16, x16, :lo12:scc_kabi_0
	ldr x16, [x16]
	br x16
scc_rt_alloc_tcb:
	adrp x16, scc_kabi_1
	add x16, x16, :lo12:scc_kabi_1
	ldr x16, [x16]
	br x16
-/
#guard_msgs in
#eval match hello1 with
  | .ok (_, u) =>
    let ds := ((textOf u.items).filter fun (it : Item) => match it with | .d _ => true | _ => false)
    IO.println (String.intercalate "\n" (((ds.drop 1).take 11).map Item.render))
  | .error e => IO.println e

-- The table, as printed (the slot words between the second and the last elided).
/--
info: scc_text_end:
	.section .scc_kabi,"aw",%progbits
	.balign 4096
	.globl scc_kabi
scc_kabi:
	.quad 3551442629361353555
	.quad 14
scc_kabi_0:
	.quad 0
scc_kabi_1:
	.quad 0
…
scc_kabi_13:
	.quad 0
	.balign 4096
-/
#guard_msgs in
#eval match hello1 with
  | .ok (_, u) =>
    let r := u.items.dropWhile fun (it : Item) => !isEnd StackMap.textEndSym it
    let ls := (r.take (1 + Lower.A64.KabiUnit.tableItems.length)).map Item.render
    IO.println (String.intercalate "\n" (ls.take 11 ++ ["…"] ++ (ls.drop (ls.length - 3))))
  | .error e => IO.println e

-- Refusals: a Linux program; items without the default trampolines (the unit items
-- themselves).
/-- info: "raw routine table: needs --host raw" -/
#guard_msgs in
#eval match lowered hello1Src .linux >>= (Lower.A64.KabiUnit.emitAllUnit ·) with
  | .ok _ => "accepted" | .error e => e
/-- info: "raw routine table: the trampolines are not the default ones" -/
#guard_msgs in
#eval match hello1 with
  | .ok (_, u) => match Lower.A64.KabiUnit.toUnit u.items with
    | .ok _ => "accepted" | .error e => e
  | .error e => e

end Scc.Test.RawKabiA64
