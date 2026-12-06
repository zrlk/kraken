import Scc.Lower.Device

/-!
# The "BAR page" test programs: device accesses and the bounds check on a mapped page

IR programs (no source language form exists yet) that use device registers (`IR.Func.devRegs`)
and the window bounds check (`Scc.Lower.Device.boundsBlocks`). A Linux process stands in for a
device: the "BAR" is one ordinary anonymous page that the routine `scc_test_bar_map` maps
(`Scc/Test/barpage/stub_x64.s`, `stub_a64.s`: a raw `mmap` system call; the IR has no `mmap`).
`Scc/Test/barpage/barpage.sh` assembles and runs the programs on both ISAs.

* `boundsFn w`: the bounds check alone, `bc_<s>(base, len, off)`, returning the address or 0; the
  emitter goldens of `Scc.Test.DeviceA64` and `Scc.Test.DeviceX64` print it.
* `splitFns`: the split check alone (size 0), `sc_1`, `sc_off4`, `sc_addr4` (alignment 1, 4 on
  the offset, 4 on the address), also printed by the goldens.
* `storesFn`: one device store and one ordinary store of each sub-word width, for the AArch64
  goldens (`strb`/`strh` against the doubleword read-modify-write).
* `loadsFn`: device loads (plain of each width, acquire), ordinary loads and a device store, for
  the goldens of both ISAs: each device load is followed by its wait (`dsb ld`, `lfence`).
* `cellFn`: single-width cells through a cell register (`IR.Func.cellRegs`), every width and
  order, for the emitter goldens (not in `goldenProg`; the tests add it).
* `cellWriteFn`, `cellReadFn`, `recFn`: the run test's cell cases (`cp_w<s>`, `cp_r<s>`, `cp_rec`):
  release stores and acquire loads of consecutive cells on the page at offset 520, each at its
  one width, and a record laid out by `Lower.Device.cellLayout` at offset 544.
* `barProg`: the run test. `bp_w<s>(base, len, off, v)` checks the access and makes one device
  store, returning 1, or returns 0 when the check fails; `bp_r<s>(base, len, off)` returns the
  loaded value and 1, or 0 and 0; `bp_s1`, `bp_soff4`, `bp_saddr4` are run-time splits
  (`splitFn`). `bp_main` maps the page and runs the cases of `cases`, printing
  one character per case: `k` (the check passed), `f` (it failed), `y`/`n` (a value read back
  matched or not; `x` a split with a wrong result); then a newline, and it exits with status 0.
-/

namespace Scc.Test.BarPage

open Scc.IR

def r (x : Reg) : Operand := .reg x
def k (n : Nat) : Operand := .imm n.toUInt64

/-- The symbol of the page-mapping routine (`Scc/Test/barpage/stub_*.s`): no arguments, returns
the address of a fresh zero-filled read-write page of 4096 bytes. -/
def mapSym : Sym := "scc_test_bar_map"

/-- The bounds check alone: `bc_<s>(base, len, off)` returns `base + off` if the access of width
`w` is in range, and 0 otherwise. -/
def boundsFn (w : Width) : Func :=
  { name := s!"bc_{w.bytes}", params := ["base", "len", "off"], checkStack := false,
    blocks := [⟨"entry", [], .jmp "chk"⟩] ++
      Lower.Device.boundsBlocks "chk" "base" "len" "off" "addr" "t" w "ok" "fail" ++
      [⟨"ok", [], .ret [r "addr"]⟩, ⟨"fail", [], .ret [k 0]⟩],
    scalarRegs := ["base", "len", "off", "addr", "t"] }

/-- The split check alone: `<name>(base, len, off)` returns `base + off` if `checkBlocks` with size
0 and alignment `align` on `on` passes, and 0 otherwise. -/
def splitCheckFn (name : Sym) (align : Nat) (on : Lower.Device.AlignOn) : Func :=
  { name, params := ["base", "len", "off"], checkStack := false,
    blocks := [⟨"entry", [], .jmp "chk"⟩] ++
      Lower.Device.checkBlocks "chk" "base" "len" "off" "addr" "t" 0 align on "ok" "fail" ++
      [⟨"ok", [], .ret [r "addr"]⟩, ⟨"fail", [], .ret [k 0]⟩],
    scalarRegs := ["base", "len", "off", "addr", "t"] }

/-- The split check functions of the goldens: no alignment, alignment 4 on the offset, alignment 4
on the address. -/
def splitFns : List Func :=
  [splitCheckFn "sc_1" 1 .off, splitCheckFn "sc_off4" 4 .off, splitCheckFn "sc_addr4" 4 .addr]

/-- `<name>(base, len, off)`: a run-time split at `off` (size 0, alignment `align` on `on`):
returns `(s, base + s, len - s)` with `s = off` if the check passes and `s = 0` otherwise. -/
def splitFn (name : Sym) (align : Nat) (on : Lower.Device.AlignOn) : Func :=
  { name, params := ["base", "len", "off"], checkStack := false,
    blocks := [⟨"entry", [], .jmp "chk"⟩] ++
      Lower.Device.checkBlocks "chk" "base" "len" "off" "addr" "t" 0 align on "ok" "fail" ++
      [⟨"ok", [.bin .sub "rest" (r "len") (r "off")], .ret [r "off", r "addr", r "rest"]⟩,
       ⟨"fail", [], .ret [k 0, r "base", r "len"]⟩] }

/-- A device store and an ordinary store of each sub-word width (AArch64 goldens). -/
def storesFn : Func :=
  { name := "st_narrow", params := ["dev", "mem", "v"], checkStack := false,
    blocks := [⟨"entry",
      [.store .plain .w8 ⟨"dev", 1⟩ (r "v"), .store .plain .w16 ⟨"dev", 2⟩ (r "v"),
       .store .plain .w8 ⟨"mem", 1⟩ (r "v"), .store .plain .w16 ⟨"mem", 2⟩ (r "v")],
      .ret []⟩],
    devRegs := ["dev"] }

/-- Device loads and ordinary loads (emitter goldens of both ISAs): a plain device load of each
width and an acquire device load of 32 and 64 bits, each followed by its wait (`dsb ld` on AArch64,
`lfence` on x86-64; `Scc.Lower.Device`); a plain and an acquire load through the ordinary register
`mem` (no wait); and a plain device store (no wait). -/
def loadsFn : Func :=
  { name := "ld_dev", params := ["dev", "mem"], checkStack := false,
    blocks := [⟨"entry",
      [.load .plain .w8 "a" ⟨"dev", 1⟩, .load .plain .w16 "b" ⟨"dev", 2⟩,
       .load .plain .w32 "c" ⟨"dev", 4⟩, .load .plain .w64 "e" ⟨"dev", 8⟩,
       .load .acq .w32 "f" ⟨"dev", 4⟩, .load .acq .w64 "g" ⟨"dev", 8⟩,
       .load .plain .w64 "h" ⟨"mem", 0⟩, .load .acq .w64 "i" ⟨"mem", 8⟩,
       .store .plain .w32 ⟨"dev", 4⟩ (r "c")],
      .ret []⟩],
    devRegs := ["dev"] }

/-- A record of single-width cells through the cell register `c` (`IR.Func.cellRegs`), laid out by
`Lower.Device.cellLayout [w8, w8, w16, w16, w32, w64]` (offsets 0, 1, 2, 4, 8, 16): plain and
acquire loads, plain and release stores, each cell at its one width (emitter goldens: exact-width
accesses, `ldar<w>; dmb ld`, `dmb sy; stlr<w>`; no `dsb ld`: a cell is memory, not a device
register). -/
def cellFn : Func :=
  { name := "cellDev", params := ["c"], checkStack := false, cellRegs := ["c"],
    blocks := [⟨"entry",
      [.load .plain .w8 "a" ⟨"c", 0⟩, .load .plain .w16 "b" ⟨"c", 2⟩,
       .load .acq .w8 "e" ⟨"c", 1⟩, .load .acq .w16 "f" ⟨"c", 4⟩, .load .acq .w32 "g" ⟨"c", 8⟩,
       .load .acq .w64 "h" ⟨"c", 16⟩,
       .store .plain .w8 ⟨"c", 1⟩ (k 1), .store .plain .w16 ⟨"c", 4⟩ (k 2),
       .store .rel .w8 ⟨"c", 0⟩ (k 3), .store .rel .w16 ⟨"c", 2⟩ (k 4), .store .rel .w32 ⟨"c", 8⟩ (k 5),
       .store .rel .w64 ⟨"c", 16⟩ (k 6)], .ret []⟩],
    scalarRegs := ["c", "a", "b", "e", "f", "g", "h"] }

/-- `cp_w<s>(base, off, v)`: a release store of width `w` through the cell register `c = base + off`;
returns 1. -/
def cellWriteFn (w : Width) : Func :=
  { name := s!"cp_w{w.bytes}", params := ["base", "off", "v"], checkStack := false,
    blocks := [⟨"entry", [.bin .add "c" (r "base") (r "off"), .store .rel w ⟨"c", 0⟩ (r "v")],
      .ret [k 1]⟩],
    cellRegs := ["c"] }

/-- `cp_r<s>(base, off)`: an acquire load of width `w` through the cell register `c = base + off`. -/
def cellReadFn (w : Width) : Func :=
  { name := s!"cp_r{w.bytes}", params := ["base", "off"], checkStack := false,
    blocks := [⟨"entry", [.bin .add "c" (r "base") (r "off"), .load .acq w "v" ⟨"c", 0⟩],
      .ret [r "v"]⟩],
    cellRegs := ["c"] }

/-- The record of `cp_rec`: the cells' widths and the values stored in them. -/
def recWidths : List Width := [.w8, .w8, .w16, .w16, .w32, .w64]
def recVals : List Nat := [0x5A, 0xA5, 0x1234, 0xFEDC, 0x89ABCDEF, 0x0F1E2D3C4B5A6978]

/-- `cp_rec(base)`: the record `recWidths` at `base` (`Lower.Device.cellLayout`) through one cell
register: a plain store of each cell, then an acquire load of each cell at its width; returns the
number of cells that read back their value. -/
def recFn : Func :=
  let cells := (recWidths.zip recVals).zip (Lower.Device.cellLayout recWidths).1
  { name := "cp_rec", params := ["base"], checkStack := false, cellRegs := ["c"],
    blocks := [⟨"entry",
      [.mov "c" (r "base"), .mov "n" (k 0)] ++
      cells.map (fun ((w, v), o) => .store .plain w ⟨"c", (o : Int)⟩ (k v)) ++
      (cells.zip (List.range cells.length)).flatMap (fun (((w, v), o), i) =>
        [.load .acq w s!"l{i}" ⟨"c", (o : Int)⟩, .setc .eq s!"e{i}" (r s!"l{i}") (k v),
         .bin .add "n" (r "n") (r s!"e{i}")]),
      .ret [r "n"]⟩] }

/-- `bp_w<s>(base, len, off, v)`: the checked device store of width `w`. -/
def writeFn (w : Width) : Func :=
  { name := s!"bp_w{w.bytes}", params := ["base", "len", "off", "v"], checkStack := false,
    blocks := [⟨"entry", [], .jmp "chk"⟩] ++
      Lower.Device.boundsBlocks "chk" "base" "len" "off" "addr" "t" w "ok" "fail" ++
      [⟨"ok", [.store .plain w ⟨"addr", 0⟩ (r "v")], .ret [k 1]⟩, ⟨"fail", [], .ret [k 0]⟩],
    devRegs := ["addr"] }

/-- `bp_r<s>(base, len, off)`: the checked device load of width `w`. -/
def readFn (w : Width) : Func :=
  { name := s!"bp_r{w.bytes}", params := ["base", "len", "off"], checkStack := false,
    blocks := [⟨"entry", [], .jmp "chk"⟩] ++
      Lower.Device.boundsBlocks "chk" "base" "len" "off" "addr" "t" w "ok" "fail" ++
      [⟨"ok", [.load .plain w "v" ⟨"addr", 0⟩], .ret [r "v", k 1]⟩,
       ⟨"fail", [], .ret [k 0, k 0]⟩],
    devRegs := ["addr"] }

/-- One case of the run test. `base` is the page's address plus `dBase`. -/
inductive Case
  /-- A checked store; prints `k` or `f`. -/
  | wr (w : Width) (dBase len off v : Nat)
  /-- A checked load; prints `k` or `f`. -/
  | rd (w : Width) (dBase len off : Nat)
  /-- A checked load whose value must be `v`; prints `y` or `n` (and `f` if the check fails). -/
  | eq (w : Width) (dBase len off v : Nat)
  /-- A run-time split (`splitFn`: `bp_s1`, `bp_soff4` or `bp_saddr4`) at `off`; prints `k` if it
  split at `off`, `f` if it returned `s = 0` with the window unchanged, `x` otherwise. -/
  | sp (fn : Sym) (dBase len off : Nat)
  /-- A release store of width `w` through a cell register at the page plus `off` (`cp_w<s>`);
  prints `k`. -/
  | cw (w : Width) (off v : Nat)
  /-- An acquire load of width `w` through a cell register at the page plus `off` (`cp_r<s>`),
  whose value must be `v`; prints `y` or `n`. -/
  | ce (w : Width) (off v : Nat)
  /-- The record `cp_rec` at the page plus `off`; prints `y` if every cell read back its value. -/
  | record (off : Nat)

def page : Nat := 4096
def w64 : Width := .w64

/-- The cases, in order, with the characters they must print (`expected`). -/
def cases : List Case :=
  -- exact-width stores into one doubleword, then the doubleword and each part read back
  [.wr .w64 0 page 0 0x1122334455667788, .wr .w8 0 page 1 0xAA, .wr .w16 0 page 2 0xBBCC,
   .wr .w32 0 page 4 0xDDEEFF00,
   .eq .w64 0 page 0 0xDDEEFF00BBCCAA88, .eq .w8 0 page 1 0xAA, .eq .w16 0 page 2 0xBBCC,
   .eq .w32 0 page 4 0xDDEEFF00,
   -- a byte store leaves its neighbours alone
   .wr .w64 0 page 8 0x0102030405060708, .wr .w8 0 page 9 0x5A, .eq .w64 0 page 8 0x0102030405065A08,
   -- the last accesses in range
   .wr .w64 0 page 4088 7, .wr .w8 0 page 4095 9, .eq .w64 0 page 4088 0x0900000000000007,
   -- out of range or misaligned: the check fails and nothing is accessed
   .wr .w64 0 page 4089 1, .wr .w64 0 page 4096 1, .wr .w8 0 page 4096 1, .wr .w16 0 page 3 1,
   .wr .w32 0 page 2 1, .wr .w8 0 page (2 ^ 64 - 1) 1, .wr .w64 0 page (2 ^ 64 - 8) 1,
   .rd .w64 0 page 4092,
   -- a window shorter than the access (`len < s`), and an empty one: nothing is written
   .wr .w64 16 4 0 0xFFFFFFFFFFFFFFFF, .wr .w8 24 0 0 0xFF, .eq .w64 16 page 0 0, .eq .w64 24 page 0 0,
   -- a window of exactly one access
   .wr .w32 32 4 0 0x12345678, .eq .w32 32 4 0 0x12345678,
   -- run-time splits (size 0): `off = len` splits, `off = len + 1` and `2^64 - 1` do not
   .sp "bp_s1" 0 16 16, .sp "bp_s1" 0 16 0, .sp "bp_s1" 0 16 17, .sp "bp_s1" 0 16 (2 ^ 64 - 1),
   -- alignment 4 on the offset: 8 splits, 6 does not; at base + 1, offset 3 does not
   .sp "bp_soff4" 0 16 8, .sp "bp_soff4" 0 16 6, .sp "bp_soff4" 1 16 3,
   -- alignment 4 on the address: at base + 1, offset 3 (address base + 4) splits, 4 does not
   .sp "bp_saddr4" 1 16 3, .sp "bp_saddr4" 1 16 4, .sp "bp_saddr4" 0 16 (2 ^ 64 - 1),
   -- consecutive single-width cells at offset 520 (ordinary memory), each accessed at its one
   -- width only: release stores, two cells rewritten, then acquire loads of every cell (the
   -- neighbours of a rewritten byte or halfword keep their values)
   .cw .w8 520 0x11, .cw .w8 521 0x22, .cw .w16 522 0x3344, .cw .w32 524 0x55667788,
   .cw .w64 528 0x0102030405060708, .cw .w8 521 0x99, .cw .w16 522 0xAABB,
   .ce .w8 520 0x11, .ce .w8 521 0x99, .ce .w16 522 0xAABB, .ce .w32 524 0x55667788,
   .ce .w64 528 0x0102030405060708,
   -- a record of cells laid out by `cellLayout`, through one cell register
   .record 544]

/-- The characters `cases` must print, then a newline. -/
def expected : String := "kkkkyyyykkykkyffffffffffyykykkffkffkffkkkkkkkyyyyyy\n"

/-- The instructions of one case (registers `p` the page, `b`, `st`, `v`, `ch`). -/
def caseInsts : Case → List Inst
  | .wr w d len off v =>
    [.bin .add "b" (r "p") (k d), .call ["st"] s!"bp_w{w.bytes}" [r "b", k len, k off, k v],
     .select .eq "ch" (r "st") (k 1) (k 'k'.toNat) (k 'f'.toNat), .call [] "bp_say" [r "ch"]]
  | .rd w d len off =>
    [.bin .add "b" (r "p") (k d), .call ["v", "st"] s!"bp_r{w.bytes}" [r "b", k len, k off],
     .select .eq "ch" (r "st") (k 1) (k 'k'.toNat) (k 'f'.toNat), .call [] "bp_say" [r "ch"]]
  | .eq w d len off v =>
    [.bin .add "b" (r "p") (k d), .call ["v", "st"] s!"bp_r{w.bytes}" [r "b", k len, k off],
     .select .eq "ch" (r "v") (k v) (k 'y'.toNat) (k 'n'.toNat),
     .select .eq "ch" (r "st") (k 1) (r "ch") (k 'f'.toNat), .call [] "bp_say" [r "ch"]]
  | .sp fn d len off =>
    -- ok: s = off, rb = b + off, rest = len - off; failed: s = 0, rb = b, rest = len
    [.bin .add "b" (r "p") (k d), .call ["s", "rb", "rest"] fn [r "b", k len, k off],
     .bin .add "e" (r "b") (k off), .bin .sub "el" (k len) (k off),
     .setc .eq "c1" (r "s") (k off), .setc .eq "c2" (r "rb") (r "e"), .setc .eq "c3" (r "rest") (r "el"),
     .bin .and "c1" (r "c1") (r "c2"), .bin .and "c1" (r "c1") (r "c3"),
     .setc .eq "f1" (r "s") (k 0), .setc .eq "f2" (r "rb") (r "b"), .setc .eq "f3" (r "rest") (k len),
     .bin .and "f1" (r "f1") (r "f2"), .bin .and "f1" (r "f1") (r "f3"),
     .select .ne "ch" (r "f1") (k 0) (k 'f'.toNat) (k 'x'.toNat),
     .select .ne "ch" (r "c1") (k 0) (k 'k'.toNat) (r "ch"), .call [] "bp_say" [r "ch"]]
  | .cw w off v =>
    [.call ["st"] s!"cp_w{w.bytes}" [r "p", k off, k v],
     .select .eq "ch" (r "st") (k 1) (k 'k'.toNat) (k 'f'.toNat), .call [] "bp_say" [r "ch"]]
  | .ce w off v =>
    [.call ["v"] s!"cp_r{w.bytes}" [r "p", k off],
     .select .eq "ch" (r "v") (k v) (k 'y'.toNat) (k 'n'.toNat), .call [] "bp_say" [r "ch"]]
  | .record off =>
    [.bin .add "b" (r "p") (k off), .call ["v"] "cp_rec" [r "b"],
     .select .eq "ch" (r "v") (k recWidths.length) (k 'y'.toNat) (k 'n'.toNat),
     .call [] "bp_say" [r "ch"]]

/-- The run test (see the module docstring). -/
def barProg : Program where
  start := "bp_main"
  abortFn := "bp_abort"
  data := [{ name := "bp_buf", init := .zero 8 }]
  funcs := [
    { name := "bp_main", params := [], checkStack := false, blocks := [
      ⟨"entry", [.call ["p"] mapSym []] ++ cases.flatMap caseInsts ++
        [.call [] "bp_say" [k '\n'.toNat], .syscall "z" .exitGroup [k 0]], .unreachable⟩] },
    { name := "bp_say", params := ["c"], checkStack := false, blocks := [
      ⟨"entry", [.la "a" "bp_buf", .store .plain .w64 ⟨"a", 0⟩ (r "c"),
        .syscall "n" .write [k 1, r "a", k 1]], .ret []⟩] },
    { name := "bp_abort", params := ["code"], checkStack := false, blocks := [
      ⟨"entry", [.syscall "z" .exitGroup [k abortExitCode]], .unreachable⟩] }] ++
    [Width.w8, .w16, .w32, .w64].flatMap (fun w => [writeFn w, readFn w]) ++
    [splitFn "bp_s1" 1 .off, splitFn "bp_soff4" 4 .off, splitFn "bp_saddr4" 4 .addr] ++
    [Width.w8, .w16, .w32, .w64].flatMap (fun w => [cellWriteFn w, cellReadFn w]) ++ [recFn]

/-- The bounds-check functions and the narrow stores, as a program for the emitter goldens. -/
def goldenProg : Program where
  start := "g_start"
  abortFn := "g_abort"
  data := []
  funcs := [
    { name := "g_start", params := [], checkStack := false, blocks := [
      ⟨"entry", [.syscall "z" .exitGroup [k 0]], .unreachable⟩] },
    { name := "g_abort", params := ["code"], checkStack := false, blocks := [
      ⟨"entry", [.syscall "z" .exitGroup [k abortExitCode]], .unreachable⟩] }] ++
    [Width.w8, .w16, .w32, .w64].map boundsFn ++ splitFns ++ [storesFn]

-- Both programs keep the device rules.
#guard (Lower.Device.check barProg).toOption.isSome
#guard (Lower.Device.check goldenProg).toOption.isSome

-- The bounds blocks have no abort edge, for each size, alignment and alignment target.
#guard [0, 1, 2, 4, 8].all fun s => [1, 2, 4, 8].all fun a => [Lower.Device.AlignOn.off, .addr].all fun on =>
  Lower.Device.noAbort (Lower.Device.checkBlocks "chk" "base" "len" "off" "addr" "t" s a on "ok" "fail")

-- One character per case.
#guard expected.length == cases.length + 1

end Scc.Test.BarPage
