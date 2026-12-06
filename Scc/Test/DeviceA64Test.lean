import Scc.Emit.A64
import Scc.Test.BarPage

/-!
# Tests of device accesses and the bounds check, AArch64 (`Scc.Lower.Device`, `Scc.Emit.A64.narrowStore`)

On `Scc.Test.BarPage.goldenProg` and `barProg`:

* the exact instruction text of the bounds check `bc_<s>` for `s = 1, 2, 4, 8`: three compares
  (`cmp`/`b.cc`, `cmp`/`b.hi`, `and`+`cmp`/`b.ne`; no alignment test for `s = 1`), one `sub`, one
  `and`, one wrapping `add`, and no abort, call, system call or `adds`;
* the exact text of the split check (size 0) `sc_1`, `sc_off4`, `sc_addr4`: no length test, the
  alignment test (mask 3) on the offset before the address computation, or on the address after it;
* a device byte or halfword store is `strb`/`strh`; an ordinary one keeps the doubleword
  read-modify-write;
* every device load, plain or acquire, is the load of its width and then `dsb ld` (`loadsFn`,
  `ordFn`); an ordinary load and a device store have no `dsb`;
* every item re-parses, for both programs;
* `Scc.Lower.Device.check`'s refusals;
* single-width cells (`BarPage.cellFn`, a cell register): the exact text, `ldrb`/`ldrh`/`strb`/
  `strh` and `ldar<w>; dmb ld`, `dmb sy; stlr<w>` (`stlrb`, `stlrh`, `stlr w`, `stlr x`), no
  read-modify-write; the cell refusals (mixed width, overlap, `rmw`, a device and cell register,
  the shared register rules); `cellLayout`; `has` for cells.
-/

namespace Scc.Test.DeviceA64

open Scc.IR Scc.Emit.A64 Scc.Test.BarPage

/-- The printed lines of a function's items (from its label to the next function or the end of the
text). -/
def fnLines (its : List Item) (f : String) : List String :=
  let r := its.dropWhile fun it => it.render != s!"{f}:"
  ((r.take 1) ++ (r.drop 1).takeWhile fun it =>
    !(it.render.startsWith "\t.p2align" || it.render == s!"{IR.StackMap.textEndSym}:")).map (·.render)

def goldenItems : List Item := (emitItems goldenProg).toOption.getD []

/-- No abort edge, call or system call in the lines: no abort label or routine, no `bl`, `svc`,
`adds` or `b.cs` (the checked addition's carry branch). -/
def noAbortLines (ls : List String) : Bool :=
  ls.all fun l => !(l.contains "abort" || l.contains "scc_rt" || l.startsWith "\tbl " ||
    l.startsWith "\tblr" || l.startsWith "\tsvc" || l.startsWith "\tadds" || l.startsWith "\tb.cs" ||
    l.startsWith "\tb.hs")

/-- The bounds sequence of `bc_<s>`: its lines from the check's entry label `chk` to the success
exit `ok` (exclusive). -/
def seqLines (s : Nat) : List String :=
  ((fnLines goldenItems s!"bc_{s}").dropWhile (!·.endsWith "chk:")).takeWhile (!·.endsWith "ok:")

/-- The split check of `f` (`Scc.Test.BarPage.splitFns`): its lines from `chk` to `ok` (exclusive). -/
def scLines (f : String) : List String :=
  ((fnLines goldenItems f).dropWhile (!·.endsWith "chk:")).takeWhile (!·.endsWith "ok:")

#guard !goldenItems.isEmpty
#guard roundTrips goldenItems
#guard (emitItems barProg).toOption.any roundTrips
#guard [1, 2, 4, 8].all fun s => noAbortLines (fnLines goldenItems s!"bc_{s}")
#guard ["sc_1", "sc_off4", "sc_addr4"].all fun f => noAbortLines (fnLines goldenItems f) && !(scLines f).isEmpty
#guard [1, 2, 4, 8].all fun s => !(seqLines s).isEmpty

/-- info: .L2_bc_1.1_chk:
	ldr x9, [sp, #8]
	movz x10, #1
	subs xzr, x9, x10
	b.lo .L2_bc_1.5_fail
	b .L2_bc_1.2_chk_off
.L2_bc_1.2_chk_off:
	ldr x9, [sp, #8]
	movz x10, #1
	sub x9, x9, x10
	str x9, [sp, #24]
	ldr x9, [sp, #16]
	ldr x10, [sp, #24]
	subs xzr, x9, x10
	b.hi .L2_bc_1.5_fail
	b .L2_bc_1.3_chk_addr
.L2_bc_1.3_chk_addr:
	ldr x9, [sp]
	ldr x10, [sp, #16]
	add x9, x9, x10
	str x9, [sp, #32]
	b .L2_bc_1.4_ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (seqLines 1))
/-- info: .L3_bc_2.1_chk:
	ldr x9, [sp, #8]
	movz x10, #2
	subs xzr, x9, x10
	b.lo .L3_bc_2.6_fail
	b .L3_bc_2.2_chk_off
.L3_bc_2.2_chk_off:
	ldr x9, [sp, #8]
	movz x10, #2
	sub x9, x9, x10
	str x9, [sp, #24]
	ldr x9, [sp, #16]
	ldr x10, [sp, #24]
	subs xzr, x9, x10
	b.hi .L3_bc_2.6_fail
	b .L3_bc_2.3_chk_al
.L3_bc_2.3_chk_al:
	ldr x9, [sp, #16]
	movz x10, #1
	and x9, x9, x10
	str x9, [sp, #24]
	ldr x9, [sp, #24]
	movz x10, #0
	subs xzr, x9, x10
	b.ne .L3_bc_2.6_fail
	b .L3_bc_2.4_chk_addr
.L3_bc_2.4_chk_addr:
	ldr x9, [sp]
	ldr x10, [sp, #16]
	add x9, x9, x10
	str x9, [sp, #32]
	b .L3_bc_2.5_ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (seqLines 2))
/-- info: .L4_bc_4.1_chk:
	ldr x9, [sp, #8]
	movz x10, #4
	subs xzr, x9, x10
	b.lo .L4_bc_4.6_fail
	b .L4_bc_4.2_chk_off
.L4_bc_4.2_chk_off:
	ldr x9, [sp, #8]
	movz x10, #4
	sub x9, x9, x10
	str x9, [sp, #24]
	ldr x9, [sp, #16]
	ldr x10, [sp, #24]
	subs xzr, x9, x10
	b.hi .L4_bc_4.6_fail
	b .L4_bc_4.3_chk_al
.L4_bc_4.3_chk_al:
	ldr x9, [sp, #16]
	movz x10, #3
	and x9, x9, x10
	str x9, [sp, #24]
	ldr x9, [sp, #24]
	movz x10, #0
	subs xzr, x9, x10
	b.ne .L4_bc_4.6_fail
	b .L4_bc_4.4_chk_addr
.L4_bc_4.4_chk_addr:
	ldr x9, [sp]
	ldr x10, [sp, #16]
	add x9, x9, x10
	str x9, [sp, #32]
	b .L4_bc_4.5_ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (seqLines 4))
/-- info: .L5_bc_8.1_chk:
	ldr x9, [sp, #8]
	movz x10, #8
	subs xzr, x9, x10
	b.lo .L5_bc_8.6_fail
	b .L5_bc_8.2_chk_off
.L5_bc_8.2_chk_off:
	ldr x9, [sp, #8]
	movz x10, #8
	sub x9, x9, x10
	str x9, [sp, #24]
	ldr x9, [sp, #16]
	ldr x10, [sp, #24]
	subs xzr, x9, x10
	b.hi .L5_bc_8.6_fail
	b .L5_bc_8.3_chk_al
.L5_bc_8.3_chk_al:
	ldr x9, [sp, #16]
	movz x10, #7
	and x9, x9, x10
	str x9, [sp, #24]
	ldr x9, [sp, #24]
	movz x10, #0
	subs xzr, x9, x10
	b.ne .L5_bc_8.6_fail
	b .L5_bc_8.4_chk_addr
.L5_bc_8.4_chk_addr:
	ldr x9, [sp]
	ldr x10, [sp, #16]
	add x9, x9, x10
	str x9, [sp, #32]
	b .L5_bc_8.5_ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (seqLines 8))
/-- info: .L6_sc_1.1_chk:
	b .L6_sc_1.2_chk_off
.L6_sc_1.2_chk_off:
	ldr x9, [sp, #16]
	ldr x10, [sp, #8]
	subs xzr, x9, x10
	b.hi .L6_sc_1.5_fail
	b .L6_sc_1.3_chk_addr
.L6_sc_1.3_chk_addr:
	ldr x9, [sp]
	ldr x10, [sp, #16]
	add x9, x9, x10
	str x9, [sp, #24]
	b .L6_sc_1.4_ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (scLines "sc_1"))
/-- info: .L7_sc_off4.1_chk:
	b .L7_sc_off4.2_chk_off
.L7_sc_off4.2_chk_off:
	ldr x9, [sp, #16]
	ldr x10, [sp, #8]
	subs xzr, x9, x10
	b.hi .L7_sc_off4.6_fail
	b .L7_sc_off4.3_chk_al
.L7_sc_off4.3_chk_al:
	ldr x9, [sp, #16]
	movz x10, #3
	and x9, x9, x10
	str x9, [sp, #24]
	ldr x9, [sp, #24]
	movz x10, #0
	subs xzr, x9, x10
	b.ne .L7_sc_off4.6_fail
	b .L7_sc_off4.4_chk_addr
.L7_sc_off4.4_chk_addr:
	ldr x9, [sp]
	ldr x10, [sp, #16]
	add x9, x9, x10
	str x9, [sp, #32]
	b .L7_sc_off4.5_ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (scLines "sc_off4"))
/-- info: .L8_sc_addr4.1_chk:
	b .L8_sc_addr4.2_chk_off
.L8_sc_addr4.2_chk_off:
	ldr x9, [sp, #16]
	ldr x10, [sp, #8]
	subs xzr, x9, x10
	b.hi .L8_sc_addr4.5_fail
	b .L8_sc_addr4.3_chk_addr
.L8_sc_addr4.3_chk_addr:
	ldr x9, [sp]
	ldr x10, [sp, #16]
	add x9, x9, x10
	str x9, [sp, #24]
	ldr x9, [sp, #24]
	movz x10, #3
	and x9, x9, x10
	str x9, [sp, #32]
	ldr x9, [sp, #32]
	movz x10, #0
	subs xzr, x9, x10
	b.ne .L8_sc_addr4.5_fail
	b .L8_sc_addr4.4_ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (scLines "sc_addr4"))
/-- info: st_narrow:
	sub sp, sp, #48
	str x29, [sp, #32]
	str x30, [sp, #40]
	add x29, sp, #32
	str x0, [sp]
	str x1, [sp, #8]
	str x2, [sp, #16]
.L9_st_narrow.0_entry:
	ldr x9, [sp, #16]
	ldr x10, [sp]
	add x10, x10, #1
	strb w9, [x10]
	ldr x9, [sp, #16]
	ldr x10, [sp]
	add x10, x10, #2
	strh w9, [x10]
	ldr x9, [sp, #16]
	ldr x10, [sp, #8]
	add x10, x10, #1
	and x11, x10, #-8
	ubfm x12, x10, #61, #2
	ldr x13, [x11]
	movz x14, #255
	lslv x14, x14, x12
	bic x13, x13, x14
	ubfm x9, x9, #0, #7
	lslv x9, x9, x12
	orr x13, x13, x9
	str x13, [x11]
	ldr x9, [sp, #16]
	ldr x10, [sp, #8]
	add x10, x10, #2
	and x11, x10, #-8
	ubfm x12, x10, #61, #2
	ldr x13, [x11]
	movz x14, #65535
	lslv x14, x14, x12
	bic x13, x13, x14
	ubfm x9, x9, #0, #15
	lslv x9, x9, x12
	orr x13, x13, x9
	str x13, [x11]
	ldr x29, [sp, #32]
	ldr x30, [sp, #40]
	add sp, sp, #48
.L9_st_narrow.x4:
	ret -/
#guard_msgs in
#eval IO.println ("\n".intercalate (fnLines goldenItems "st_narrow"))

/-! ## `Scc.Lower.Device.check` refusals -/

def oneFn (f : Func) : IR.Program := { goldenProg with funcs := goldenProg.funcs ++ [f] }

def errOf (p : IR.Program) : String :=
  match Lower.Device.check p with | .ok () => "accepted" | .error e => e

/-- A device register also written as something else. -/
def twice : Func :=
  { name := "twice", params := ["a"], checkStack := false, devRegs := ["d"],
    blocks := [⟨"entry", [.mov "d" (r "a"), .store .plain .w8 ⟨"d", 0⟩ (k 1), .la "d" "g_start"],
      .ret []⟩] }

/-- A device parameter that is also written. -/
def paramW : Func :=
  { name := "paramW", params := ["d"], checkStack := false, devRegs := ["d"],
    blocks := [⟨"entry", [.mov "d" (k 0)], .ret []⟩] }

/-- A device register that is never written and not a parameter. -/
def undef : Func :=
  { name := "undef", params := [], checkStack := false, devRegs := ["d"],
    blocks := [⟨"entry", [.load .plain .w32 "v" ⟨"d", 0⟩], .ret []⟩] }

/-- A release device store and an acquire device load (accepted: `dmb sy; str`, `ldr; dsb ld`),
an acquire device store and a release device load (refused), an atomic device access (refused). -/
def relStore : Func :=
  { name := "relStore", params := ["d"], checkStack := false, devRegs := ["d"],
    blocks := [⟨"entry", [.store .rel .w32 ⟨"d", 0⟩ (k 1)], .ret []⟩] }
def acqLoad : Func :=
  { name := "acqLoad", params := ["d"], checkStack := false, devRegs := ["d"],
    blocks := [⟨"entry", [.load .acq .w32 "v" ⟨"d", 0⟩], .ret []⟩] }
def acqStore : Func :=
  { name := "acqStore", params := ["d"], checkStack := false, devRegs := ["d"],
    blocks := [⟨"entry", [.store .acq .w32 ⟨"d", 0⟩ (k 1)], .ret []⟩] }
def relLoad : Func :=
  { name := "relLoad", params := ["d"], checkStack := false, devRegs := ["d"],
    blocks := [⟨"entry", [.load .rel .w32 "v" ⟨"d", 0⟩], .ret []⟩] }
def rmwDev : Func :=
  { name := "rmwDev", params := ["d"], checkStack := false, devRegs := ["d"],
    blocks := [⟨"entry", [.rmw .xchg "v" ⟨"d", 0⟩ (k 1)], .ret []⟩] }
def casDev : Func :=
  { name := "casDev", params := ["d"], checkStack := false, devRegs := ["d"],
    blocks := [⟨"entry", [.cas "v" ⟨"d", 0⟩ (k 0) (k 1)], .ret []⟩] }

/-- A device register that is a stack or a trace register. -/
def stackDev : Func :=
  { name := "stackDev", params := ["d"], checkStack := false, devRegs := ["d"], stackRegs := ["d"],
    blocks := [⟨"entry", [], .ret []⟩] }
def heapDev : Func :=
  { name := "heapDev", params := ["d"], checkStack := false, devRegs := ["d"], heapRegs := ["d"],
    blocks := [⟨"entry", [], .ret []⟩] }

/-- info: twice: device register d is written 2 time(s), not once
paramW: device register d is a parameter and is written 1 time(s)
undef: device register d is written 0 time(s), not once
accepted
accepted
acqStore: acquire device store through d
relLoad: release device load through d
rmwDev: atomic read-modify-write through device register d
casDev: compare-and-swap through device register d
stackDev: device register d is a stack register
heapDev: device register d is a trace register -/
#guard_msgs in
#eval IO.println ("\n".intercalate ([twice, paramW, undef, relStore, acqLoad, acqStore, relLoad, rmwDev, casDev, stackDev,
  heapDev].map (errOf ∘ oneFn)))

/-! ## Ordered device accesses: `ldr<w>; dsb ld` and `dmb sy; str<w>` -/

/-- An acquire device load and a release device store of each width, and an ordinary acquire
load and release store (still `ldar`/`stlr`). -/
def ordFn : Func :=
  { name := "ordDev", params := ["d", "m"], checkStack := false, devRegs := ["d"],
    blocks := [⟨"entry",
      [.load .acq .w8 "a" ⟨"d", 0⟩, .load .acq .w16 "b" ⟨"d", 2⟩, .load .acq .w32 "c" ⟨"d", 4⟩,
       .load .acq .w64 "e" ⟨"d", 8⟩,
       .store .rel .w8 ⟨"d", 0⟩ (k 1), .store .rel .w16 ⟨"d", 2⟩ (k 2), .store .rel .w32 ⟨"d", 4⟩ (k 3),
       .store .rel .w64 ⟨"d", 8⟩ (k 4),
       .load .acq .w64 "f" ⟨"m", 0⟩, .store .rel .w64 ⟨"m", 0⟩ (k 5)], .ret []⟩],
    scalarRegs := ["d", "m", "a", "b", "c", "e", "f"] }

def ordItems : List Item := (emitItems (oneFn ordFn)).toOption.getD []

#guard Lower.Device.check (oneFn ordFn) matches .ok _
#guard roundTrips ordItems

/-- info: ordDev:
	sub sp, sp, #80
	str x29, [sp, #64]
	str x30, [sp, #72]
	add x29, sp, #64
	str x0, [sp]
	str x1, [sp, #8]
.L10_ordDev.0_entry:
	ldr x10, [sp]
	ldrb w9, [x10]
	dsb ld
	str x9, [sp, #16]
	ldr x10, [sp]
	ldrh w9, [x10, #2]
	dsb ld
	str x9, [sp, #24]
	ldr x10, [sp]
	ldr w9, [x10, #4]
	dsb ld
	str x9, [sp, #32]
	ldr x10, [sp]
	ldr x9, [x10, #8]
	dsb ld
	str x9, [sp, #40]
	dmb sy
	movz x9, #1
	ldr x10, [sp]
	strb w9, [x10]
	dmb sy
	movz x9, #2
	ldr x10, [sp]
	add x10, x10, #2
	strh w9, [x10]
	dmb sy
	movz x9, #3
	ldr x10, [sp]
	str w9, [x10, #4]
	dmb sy
	movz x9, #4
	ldr x10, [sp]
	str x9, [x10, #8]
	ldr x10, [sp, #8]
	ldar x9, [x10]
	str x9, [sp, #48]
	movz x9, #5
	ldr x10, [sp, #8]
	stlr x9, [x10]
	ldr x29, [sp, #64]
	ldr x30, [sp, #72]
	add sp, sp, #80
.L10_ordDev.x10:
	ret -/
#guard_msgs in
#eval IO.println ("\n".intercalate (fnLines ordItems "ordDev"))

/-! ## Device loads wait for their value: `ldr<w>; dsb ld` -/

def loadsItems : List Item := (emitItems (oneFn loadsFn)).toOption.getD []

#guard Lower.Device.check (oneFn loadsFn) matches .ok _
#guard roundTrips loadsItems
-- six device loads, six `dsb ld`, no `dmb`; the ordinary acquire load is still `ldar`
#guard (fnLines loadsItems "ld_dev").count "\tdsb ld" == 6
#guard (fnLines loadsItems "ld_dev").all fun l => !l.startsWith "\tdmb"
#guard ((fnLines loadsItems "ld_dev").filter (·.startsWith "\tldar")).length == 1

/-- info: ld_dev:
	sub sp, sp, #96
	str x29, [sp, #80]
	str x30, [sp, #88]
	add x29, sp, #80
	str x0, [sp]
	str x1, [sp, #8]
.L10_ld_dev.0_entry:
	ldr x10, [sp]
	ldrb w9, [x10, #1]
	dsb ld
	str x9, [sp, #16]
	ldr x10, [sp]
	ldrh w9, [x10, #2]
	dsb ld
	str x9, [sp, #24]
	ldr x10, [sp]
	ldr w9, [x10, #4]
	dsb ld
	str x9, [sp, #32]
	ldr x10, [sp]
	ldr x9, [x10, #8]
	dsb ld
	str x9, [sp, #40]
	ldr x10, [sp]
	ldr w9, [x10, #4]
	dsb ld
	str x9, [sp, #48]
	ldr x10, [sp]
	ldr x9, [x10, #8]
	dsb ld
	str x9, [sp, #56]
	ldr x10, [sp, #8]
	ldr x9, [x10]
	str x9, [sp, #64]
	ldr x10, [sp, #8]
	add x10, x10, #8
	ldar x9, [x10]
	str x9, [sp, #72]
	ldr x9, [sp, #32]
	ldr x10, [sp]
	str w9, [x10, #4]
	ldr x29, [sp, #80]
	ldr x30, [sp, #88]
	add sp, sp, #96
.L10_ld_dev.x9:
	ret -/
#guard_msgs in
#eval IO.println ("\n".intercalate (fnLines loadsItems "ld_dev"))

-- A program without device registers: no device code anywhere, `has` is false.
#guard !Lower.Device.has { goldenProg with funcs := goldenProg.funcs.filter (·.devRegs.isEmpty) }
#guard Lower.Device.has goldenProg && Lower.Device.has barProg

/-! ## Single-width cells (`IR.Func.cellRegs`): exact width, `ldar<w>; dmb ld`, `dmb sy; stlr<w>` -/

def cellItems : List Item := (emitItems (oneFn cellFn)).toOption.getD []
def cellLines : List String := fnLines cellItems "cellDev"

#guard Lower.Device.check (oneFn cellFn) matches .ok _
#guard roundTrips cellItems
-- a byte or halfword store through a cell register is `strb`/`strh`/`stlrb`/`stlrh`, never the
-- doubleword read-modify-write
#guard !cellLines.isEmpty && !(cellLines.any fun l => l.startsWith "\tbic" || l.startsWith "\tlslv")

/-- info: cellDev:
	sub sp, sp, #80
	str x29, [sp, #64]
	str x30, [sp, #72]
	add x29, sp, #64
	str x0, [sp]
.L10_cellDev.0_entry:
	ldr x10, [sp]
	ldrb w9, [x10]
	str x9, [sp, #8]
	ldr x10, [sp]
	ldrh w9, [x10, #2]
	str x9, [sp, #16]
	ldr x10, [sp]
	add x10, x10, #1
	ldarb w9, [x10]
	dmb ld
	str x9, [sp, #24]
	ldr x10, [sp]
	add x10, x10, #4
	ldarh w9, [x10]
	dmb ld
	str x9, [sp, #32]
	ldr x10, [sp]
	add x10, x10, #8
	ldar w9, [x10]
	dmb ld
	str x9, [sp, #40]
	ldr x10, [sp]
	add x10, x10, #16
	ldar x9, [x10]
	dmb ld
	str x9, [sp, #48]
	movz x9, #1
	ldr x10, [sp]
	add x10, x10, #1
	strb w9, [x10]
	movz x9, #2
	ldr x10, [sp]
	add x10, x10, #4
	strh w9, [x10]
	dmb sy
	movz x9, #3
	ldr x10, [sp]
	stlrb w9, [x10]
	dmb sy
	movz x9, #4
	ldr x10, [sp]
	add x10, x10, #2
	stlrh w9, [x10]
	dmb sy
	movz x9, #5
	ldr x10, [sp]
	add x10, x10, #8
	stlr w9, [x10]
	dmb sy
	movz x9, #6
	ldr x10, [sp]
	add x10, x10, #16
	stlr x9, [x10]
	ldr x29, [sp, #64]
	ldr x30, [sp, #72]
	add sp, sp, #80
.L10_cellDev.x12:
	ret -/
#guard_msgs in
#eval IO.println ("\n".intercalate cellLines)

/-- A cell accessed at two widths. -/
def cellMixed : Func :=
  { name := "cellMixed", params := ["c"], checkStack := false, cellRegs := ["c"],
    blocks := [⟨"entry", [.load .plain .w16 "v" ⟨"c", 0⟩, .store .plain .w8 ⟨"c", 0⟩ (k 1)], .ret []⟩] }
/-- Overlapping accesses at different displacements (a halfword at 2, a byte at 3). -/
def cellOverlap : Func :=
  { name := "cellOverlap", params := ["c"], checkStack := false, cellRegs := ["c"],
    blocks := [⟨"entry", [.store .plain .w16 ⟨"c", 2⟩ (k 1), .load .plain .w8 "v" ⟨"c", 3⟩], .ret []⟩] }
/-- An atomic access to a cell. -/
def cellRmw : Func :=
  { name := "cellRmw", params := ["c"], checkStack := false, cellRegs := ["c"],
    blocks := [⟨"entry", [.rmw .xchg "v" ⟨"c", 0⟩ (k 1)], .ret []⟩] }
/-- A compare-and-swap on a cell. -/
def cellCas : Func :=
  { name := "cellCas", params := ["c"], checkStack := false, cellRegs := ["c"],
    blocks := [⟨"entry", [.cas "v" ⟨"c", 0⟩ (k 0) (k 1)], .ret []⟩] }
/-- A register that is both a device and a cell register. -/
def cellDevBoth : Func :=
  { name := "cellDevBoth", params := ["c"], checkStack := false, devRegs := ["c"], cellRegs := ["c"],
    blocks := [⟨"entry", [], .ret []⟩] }
/-- A cell register that is a stack register; one written twice; an acquire cell store; a release
cell load. -/
def cellStack : Func :=
  { name := "cellStack", params := ["c"], checkStack := false, cellRegs := ["c"], stackRegs := ["c"],
    blocks := [⟨"entry", [], .ret []⟩] }
def cellTwice : Func :=
  { name := "cellTwice", params := ["a"], checkStack := false, cellRegs := ["c"],
    blocks := [⟨"entry", [.mov "c" (r "a"), .mov "c" (r "a")], .ret []⟩] }
def cellAcqStore : Func :=
  { name := "cellAcqStore", params := ["c"], checkStack := false, cellRegs := ["c"],
    blocks := [⟨"entry", [.store .acq .w16 ⟨"c", 0⟩ (k 1)], .ret []⟩] }
def cellRelLoad : Func :=
  { name := "cellRelLoad", params := ["c"], checkStack := false, cellRegs := ["c"],
    blocks := [⟨"entry", [.load .rel .w16 "v" ⟨"c", 0⟩], .ret []⟩] }

/-- info: accepted
cellMixed: cell register c: the cell at 0 is accessed at 2 and at 1 bytes
cellOverlap: cell register c: the accesses at 2 (2 bytes) and at 3 (1 bytes) overlap
cellRmw: atomic read-modify-write through cell register c
cellCas: compare-and-swap through cell register c
cellDevBoth: register c is both a device and a cell register
cellStack: cell register c is a stack register
cellTwice: cell register c is written 2 time(s), not once
cellAcqStore: acquire cell store through c
cellRelLoad: release cell load through c -/
#guard_msgs in
#eval IO.println ("\n".intercalate ([cellFn, cellMixed, cellOverlap, cellRmw, cellCas, cellDevBoth, cellStack,
  cellTwice, cellAcqStore, cellRelLoad].map (errOf ∘ oneFn)))

-- The layout rule: declared order, natural alignment, size a multiple of 8.
#guard Lower.Device.cellLayout [.w16, .w16, .w32, .w8, .w8, .w16, .w64] == ([0, 2, 4, 8, 9, 10, 16], 24)
#guard Lower.Device.cellLayout [.w8, .w32, .w8, .w16] == ([0, 4, 8, 10], 16)
#guard Lower.Device.cellLayout [.w8, .w8, .w8] == ([0, 1, 2], 8)
#guard Lower.Device.cellLayout [.w64] == ([0], 8)
#guard Lower.Device.cellLayout [] == ([], 0)
#guard Lower.Device.cellLayout recWidths == ([0, 1, 2, 4, 8, 16], 24)

-- A program whose only marked registers are cell registers is not certified either (`has`).
#guard Lower.Device.has { goldenProg with funcs := goldenProg.funcs.filter (·.devRegs.isEmpty) ++ [cellFn] }

end Scc.Test.DeviceA64
