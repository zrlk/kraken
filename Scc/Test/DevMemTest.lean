import Scc.DriverX64
import Scc.Lower.LvbProgram

/-!
# Tests of device memory (`Scc.Lower.DevMem`): `devNew` and `Ptr dev` cells, x86-64 `--host raw`

The programs are WeakCore texts, parsed and type-checked by WeakCore's checker, then lowered by
`Scc.Lower.lowerCheckedLvb` and emitted by `scc-x64`'s `Scc.DriverX64.emit`. They bypass the
frontend's fragment check, so these tests do not depend on the frontend's admission of device
memory (`Frontend.modeBad`, `Frontend.opBad`).

* `devNew[U32]`: the call `scc_rt_devmem_create(h, 8, 8)` (kernel routine slot 14), `ifnull`'s
  two arms, a 32-bit store and load through cell registers (`movl`);
* `devNew[U8 * (U16 * (U32 * U64))]`: `(h, 16, 8)`; each field through a chain of `fld`s at its
  `Device.cellLayout` offset 0, 2, 4, 8 and its exact width (`movb`/`movw`/`movl`/`movq`, loads
  zero-extended by `movzbl`/`movzwl`), release and acquire included (plain `mov`s on x86-64, no
  fence); a whole-record load, one access per cell;
* the unit's routine table: 24 slots and the trampolines of slots 14-23 in every x86-64 unit,
  whether or not it creates device memory (a unit that does not has no call to them);
* refusals: `--host linux`, `--arch arm`, a `Ptr dev` to a non-cell type, a `Loc dev` record whose
  cells at a register offset depend on its place, and (WeakCore's checker) an array cell;
* `Device.has` holds for a `devNew` whose cells are never accessed.
-/

namespace Scc.Test.DevMem

open Scc Scc.IR

/-- A WeakCore text, parsed and type-checked, without the frontend's fragment check. -/
def checkedOf (src : String) : Except String Frontend.Checked := do
  let p ← (Frontend.parse src).mapError (·.msg)
  (Frontend.typecheck src p).mapError (·.msg)
  let entry ← (Frontend.entryOf src p).mapError (·.msg)
  pure { prog := p, entry, externs := [], adds := Frontend.addSites src p }

/-- The lowering of a WeakCore text under `cfg`. -/
def lowerSrc (cfg : Config) (src : String) : Except String Lower.Lowered := do
  Lower.lowerCheckedLvb .off cfg (← checkedOf src)

def rawCfg : Config := { host := .raw }

/-- `scc-x64`'s `--host raw` listing of a WeakCore text. -/
def listing (src : String) : Except String String := do
  pure (← DriverX64.emit true (← lowerSrc rawCfg src)).text

/-- The lines of function `f` in a listing, from its label to its `.size` line. -/
def fnLines (txt : String) (f : String) : List String :=
  ((txt.splitOn "\n").dropWhile (· != s!"{f}:")).takeWhile (· != s!"\t.size {f}, .-{f}")

/-- The error of an `Except`, or `"ok"`. -/
def errOf {α : Type} : Except String α → String
  | .ok _ => "ok"
  | .error e => e

/-- The IR function `f` of a lowering. -/
def irFn (l : Lower.Lowered) (f : String) : Option Func := l.ir.funcs.find? (·.name == f)

/-- The calls of the device-memory creation routine in `f`: their argument operands. -/
def createCalls (f : Func) : List (List Operand) :=
  (Lower.Device.insts f).filterMap fun
    | .call _ g as => if g == Tcb.devmemCreateSym then some as else none
    | _ => none

/-- The cell accesses of `f` (base a cell register): displacement and width in bytes. -/
def cellAccesses (f : Func) : List (Int × Nat) :=
  (Lower.Device.insts f).filterMap fun
    | .load _ w _ a | .store _ w a _ => if f.cellRegs.contains a.base then some (a.disp, w.bytes) else none
    | _ => none

def u32Src : String := "
def mk{d}(h : Dev[d]) : Int =
  let q = devNew[U32] h
  ifnull q then
    ret 2
  else p =>
    let v = cvt U32 7
    let s = store p v
    let w = load p
    let x = toInt w
    if x = 7 then
      ret 0
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
"

def recSrc : String := "
def mk{d}(h : Dev[d]) : Int =
  let q = devNew[U8 * (U16 * (U32 * U64))] h
  ifnull q then
    ret 2
  else p =>
    let f0 = fld 0 p
    let r1 = fld 1 p
    let f1 = fld 0 r1
    let r2 = fld 1 r1
    let f2 = fld 0 r2
    let f3 = fld 1 r2
    let v0 = cvt U8 165
    let v1 = cvt U16 48879
    let v2 = cvt U32 3735928559
    let v3 = cvt U64 81985529216486895
    let s0 = store f0 v0
    let s1 = store f1 v1
    let s2 = store rel f2 v2
    let s3 = store f3 v3
    let w0 = load f0
    let w1 = load f1
    let w2 = load acq f2
    let w3 = load f3
    let all = load p
    let x0 = toInt w0
    if x0 = 165 then
      ret 0
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
"

/-- No device memory: the same unit shape without `devNew`. -/
def plainSrc : String := "
def main(u : Unit) : Int =
  ret 0
"

/-! ## The IR -/

def u32Low : Option Lower.Lowered := (lowerSrc rawCfg u32Src).toOption
def recLow : Option Lower.Lowered := (lowerSrc rawCfg recSrc).toOption

#guard errOf (lowerSrc rawCfg u32Src) == "ok"
#guard errOf (lowerSrc rawCfg recSrc) == "ok"
-- the creation call: (handle, size by `cellLayout`, alignment 8)
#guard (u32Low.bind (irFn · "wc_mk")).map (fun f => (createCalls f).map (·.drop 1)) ==
  some [[.imm 8, .imm 8]]
#guard (recLow.bind (irFn · "wc_mk")).map (fun f => (createCalls f).map (·.drop 1)) ==
  some [[.imm 16, .imm 8]]
-- one cell register per access: U32 store and load; the record's four stores, four loads and
-- the whole-record load (four cells through one register)
#guard (u32Low.bind (irFn · "wc_mk")).map (·.cellRegs.length) == some 2
#guard (recLow.bind (irFn · "wc_mk")).map (·.cellRegs.length) == some 9
#guard (u32Low.bind (irFn · "wc_mk")).map cellAccesses == some [(0, 4), (0, 4)]
#guard (recLow.bind (irFn · "wc_mk")).map cellAccesses == some
  [(0, 1), (2, 2), (4, 4), (8, 8), (0, 1), (2, 2), (4, 4), (8, 8), (0, 1), (2, 2), (4, 4), (8, 8)]
-- the device and single-width rules hold, and the program counts as device code
#guard (recLow.map fun l => errOf (Lower.Device.check l.ir)) == some "ok"
#guard (recLow.map fun l => Lower.Device.has l.ir) == some true
#guard (recLow.map fun l => Lower.Device.createsDevMem l.ir) == some true

/-! ## The x86-64 text -/

#guard errOf (listing u32Src) == "ok"
#guard errOf (listing recSrc) == "ok"

/-- The creation call and the cell accesses of `wc_mk` (every line through `%rcx`, the cell
register's copy), in order. -/
def accessLines (src : String) : List String :=
  match listing src with
  | .ok t => (fnLines t "wc_mk").filter fun l =>
      l.contains "(%rcx)" || l.contains "devmem" || l.startsWith "\tmovz" ||
      l.startsWith "\tmovq $16, %rsi" || l.startsWith "\tmovq $8, %r"
  | .error e => [e]

/-- info: 	movq $8, %rsi
	movq $8, %rdx
	call scc_rt_devmem_create
	movl %eax, (%rcx)
	movl (%rcx), %eax -/
#guard_msgs in #eval IO.println ("\n".intercalate (accessLines u32Src))

/-- info: 	movq $16, %rsi
	movq $8, %rdx
	call scc_rt_devmem_create
	movzbl %al, %eax
	movzwl %ax, %eax
	movb %al, (%rcx)
	movw %ax, 2(%rcx)
	movl %eax, 4(%rcx)
	movq %rax, 8(%rcx)
	movb (%rcx), %al
	movzbl %al, %eax
	movw 2(%rcx), %ax
	movzwl %ax, %eax
	movl 4(%rcx), %eax
	movq 8(%rcx), %rax
	movb (%rcx), %al
	movzbl %al, %eax
	movw 2(%rcx), %ax
	movzwl %ax, %eax
	movl 4(%rcx), %eax
	movq 8(%rcx), %rax -/
#guard_msgs in #eval IO.println ("\n".intercalate (accessLines recSrc))

-- no fence on x86-64 cells (release and acquire are plain `mov`s)
#guard (listing recSrc).toOption.any fun t => (fnLines t "wc_mk").all (!·.contains "fence")
-- `ifnull`'s two arms: the compare with 0 and both labels
#guard (listing u32Src).toOption.any fun t =>
  let ls := fnLines t "wc_mk"
  ls.contains "\tje .Lwc_mk.null1" && ls.contains ".Lwc_mk.null1:" && ls.contains ".Lwc_mk.nonnull2:"

/-! ## The routine table (slots 14-23 in every x86-64 unit) -/

/-- The table's slot count line and the device-memory trampoline jumps of a listing. -/
def kabiLines (src : String) : List String :=
  match listing src with
  | .ok t =>
      let ls := t.splitOn "\n"
      let tbl := (ls.dropWhile (· != "scc_kabi:")).take 3
      tbl.drop 2 ++ ls.filter fun l => l.contains "jmp *scc_kabi_1" && l.length > 20
  | .error e => [e]

/-- info: 	.quad 24
	jmp *scc_kabi_1(%rip)
	jmp *scc_kabi_10(%rip)
	jmp *scc_kabi_11(%rip)
	jmp *scc_kabi_12(%rip)
	jmp *scc_kabi_13(%rip)
	jmp *scc_kabi_14(%rip)
	jmp *scc_kabi_15(%rip)
	jmp *scc_kabi_16(%rip)
	jmp *scc_kabi_17(%rip)
	jmp *scc_kabi_18(%rip)
	jmp *scc_kabi_19(%rip) -/
#guard_msgs in #eval IO.println ("\n".intercalate (kabiLines recSrc))

/-- info: 	.quad 24
	jmp *scc_kabi_1(%rip)
	jmp *scc_kabi_10(%rip)
	jmp *scc_kabi_11(%rip)
	jmp *scc_kabi_12(%rip)
	jmp *scc_kabi_13(%rip)
	jmp *scc_kabi_14(%rip)
	jmp *scc_kabi_15(%rip)
	jmp *scc_kabi_16(%rip)
	jmp *scc_kabi_17(%rip)
	jmp *scc_kabi_18(%rip)
	jmp *scc_kabi_19(%rip) -/
#guard_msgs in #eval IO.println ("\n".intercalate (kabiLines plainSrc))

-- the same table, but only the unit that creates device memory calls a device-memory routine
#guard (listing recSrc).toOption.any fun t => t.contains "call scc_rt_devmem_create"
#guard (listing plainSrc).toOption.any fun t => !t.contains "call scc_rt_devmem"

/-! ## Refusals -/

/-- info: "device memory (`Ptr dev`, `devNew`) needs --host raw: a Linux process has no device memory" -/
#guard_msgs in #eval errOf (lowerSrc {} u32Src)

/-- info: "device memory (`Ptr dev`, `devNew`) is lowered for x86-64 only" -/
#guard_msgs in #eval errOf (lowerSrc { arch := .arm, host := .raw } u32Src)

/-- A `Ptr dev` parameter is device memory too (no `devNew`). -/
def ptrSrc : String := "
def peek(p : Ptr dev U32) : Int =
  let v = load p
  ret 0

def main(u : Unit) : Int =
  ret 0
"

#guard errOf (lowerSrc rawCfg ptrSrc) == "ok"
/-- info: "device memory (`Ptr dev`, `devNew`) needs --host raw: a Linux process has no device memory" -/
#guard_msgs in #eval errOf (lowerSrc {} ptrSrc)

/-- info: "device memory holds only 8/16/32/64-bit integer cells, records of them and arrays of those, not CoreLang.Ty.int" -/
#guard_msgs in #eval errOf (lowerSrc rawCfg "
def peek(p : Ptr dev Int) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
")

-- a `Loc dev` parameter has a register offset: an integer cell is at the offset itself
#guard errOf (lowerSrc rawCfg "
def peek(l : Loc dev U32) : Int =
  let v = load l
  ret 0

def main(u : Unit) : Int =
  ret 0
") == "ok"

-- ... but the cells of {U32, U64} there depend on the record's place in its slot (0 and 8 from
-- byte 0, 4 and 8 from byte 4)
/-- info: "load: at a run-time device-memory offset, the cells of CoreLang.Ty.prod (CoreLang.Ty.fix false (CoreLang.Wd.w32)) (CoreLang.Ty.fix false (CoreLang.Wd.w64)) are not at fixed places" -/
#guard_msgs in #eval errOf (lowerSrc rawCfg "
def peek(l : Loc dev (U32 * U64)) : Int =
  let v = load l
  ret 0

def main(u : Unit) : Int =
  ret 0
")

/-- info: "type error in 'f': devNew: device memory holds only 8/16/32/64-bit integer cells and records of them" -/
#guard_msgs in #eval errOf (lowerSrc rawCfg "
def f{d}(h : Dev[d]) : Int =
  let q = devNew[Array[4] U32] h
  ret 0

def main(u : Unit) : Int =
  ret 0
")

/-! ## Device arrays (`DevMem`, "Arrays") and map/unmap ("Mapping")

* `devNew[U16] h n` at a run-time length: bytes `2·n`, or 0 (so `null`) past `arrBytesMax`
  (a `select`); `ifnull` binds the device buffer; `b[i]` at a run-time `i` moves the address by
  `2·i` (stride `DevMem.stride`, no bounds check), then `store rel`/`load acq` at 16 bits
  (`movw`); `devMap` (slot 15) on the handle and the buffer's address, `devUnmap` (slot 16) on
  the handle and the bus word;
* `devNew[U32 * U32] h n` at a literal length 4: bytes 32, folded; a constant index 3 folds to
  the constant offsets 24 and 28 (`fld 0`, `fld 1`); at a run-time index `fld 1` adds 4 to the
  offset register, and each access forms `base + offset` in its own cell register;
* `devNew[U8]` with `b[i]`: `movb`, stride 1;
* a buffer passed to a function (its offset a register word): `b[i]` adds `i·stride` to it;
* the locative of `b[i]` at a run-time `i` keeps the creation's base, unchanged, in its trace word
  and the byte offset in its scalar word: stored in an object, it is loaded back and used by
  another function after the call;
* refusals: WeakCore's (`load b[i]`, `xchg b[i]`, `cas` on a device slot, an array of arrays), and
  scc's own for the shapes WeakCore refuses (`loadAt`, `xchgAt`, `bufInit` on device memory,
  lowered without the checker).
-/

/-- A WeakCore text, parsed but not type-checked: scc's own refusals of shapes WeakCore refuses. -/
def lowerUnchecked (src : String) : Except String Lower.Lowered := do
  let p ← (Frontend.parse src).mapError (·.msg)
  let entry ← (Frontend.entryOf src p).mapError (·.msg)
  Lower.lowerCheckedLvb .off rawCfg { prog := p, entry, externs := [], adds := Frontend.addSites src p }

def uncheckedOp (op : String) : String := s!"
def f(a : (\{Loc dev Array[4] U32 | ini >= 4} * Int) * U32) : Int =
  let (bt, v) = a
  let (b, i) = bt
  let x = {op}
  ret 0

def main(u : Unit) : Int =
  ret 0
"

def arrSrc : String := "
def arr{d}(a : Dev[d] * (Int * Int)) : Int =
  let (h, p) = a
  let (s, t) = p
  let n = nameI s
  let q = devNew[U16] h n
  ifnull q then
    ret 2
  else b =>
    let m = nameI t
    iflt m < n as i then
      let c = b[i]
      let v = cvt U16 4660
      let w = store rel c v
      let x = load acq c
      let hb = (h, b)
      let bw = devMap[d, U16, n] hb
      let hw = (h, bw)
      let u = devUnmap[d] hw
      ret 0
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
"

def recArrSrc : String := "
def ra{d}(a : Dev[d] * (Int * Int)) : Int =
  let (h, p) = a
  let (s, t) = p
  let n = nameI s
  let q = devNew[U32 * U32] h n
  ifnull q then
    ret 2
  else b =>
    let m = nameI t
    iflt m < n as i then
      let e = b[i]
      let g0 = fld 0 e
      let g1 = fld 1 e
      let v = cvt U32 7
      let s0 = store g0 v
      let s1 = store rel g1 v
      let w0 = load g0
      let w1 = load acq g1
      ret 0
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
"

def u8ArrSrc : String := "
def ub{d}(a : Dev[d] * (Int * Int)) : Int =
  let (h, p) = a
  let (s, t) = p
  let n = nameI s
  let q = devNew[U8] h n
  ifnull q then
    ret 2
  else b =>
    let m = nameI t
    iflt m < n as i then
      let c = b[i]
      let v = cvt U8 90
      let w = store c v
      ret 0
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
"

/-- Literal length and index (lowered without WeakCore's checker, which takes bounds from
index variables only): the byte count and the slot's offset fold to constants. -/
def litArrSrc : String := "
def lit{d}(h : Dev[d]) : Int =
  let q = devNew[U32 * U32] h 4
  ifnull q then
    ret 2
  else b =>
    let c = b[3]
    let f0 = fld 0 c
    let f1 = fld 1 c
    let v = cvt U32 7
    let s0 = store f0 v
    let s1 = store f1 v
    ret 0

def main(u : Unit) : Int =
  ret 0
"

/-- The buffer comes in as a parameter (its offset word a register). -/
def paramArrSrc : String := "
def pa{n}(a : ({Loc dev Array[n] U16 | ini >= n} * Int[n]) * Int) : Int =
  let (bk, t) = a
  let (b, k) = bk
  let m = nameI t
  iflt m < k as i then
    let c = b[i]
    let x = load c
    ret 0
  else
    ret 1

def main(u : Unit) : Int =
  ret 0
"

def arrLow : Option Lower.Lowered := (lowerSrc rawCfg arrSrc).toOption

#guard errOf (lowerSrc rawCfg arrSrc) == "ok"
#guard errOf (lowerSrc rawCfg recArrSrc) == "ok"
#guard errOf (lowerSrc rawCfg u8ArrSrc) == "ok"
#guard errOf (lowerSrc rawCfg paramArrSrc) == "ok"
-- the creation call at a run-time length: (handle, the selected byte count, alignment 8)
#guard (arrLow.bind (irFn · "wc_arr")).map (fun f => (createCalls f).map fun as =>
  (as.length, as.getLast? == some (.imm 8))) == some [(3, true)]
-- the byte count: `2·n` when `n ≤ arrBytesMax / 2`, else 0
#guard (arrLow.bind (irFn · "wc_arr")).any fun f => (Lower.Device.insts f).any fun
  | .select .ule _ _ (.imm m) _ (.imm 0) => m.toNat == Lower.DevMem.arrBytesMax / 2
  | _ => false
-- a literal length folds: 4 records of 8 bytes; slot 3's fields at the constant offsets 24, 28
#guard errOf (lowerUnchecked litArrSrc) == "ok"
#guard ((lowerUnchecked litArrSrc).toOption.bind (irFn · "wc_lit")).map (fun f =>
  (createCalls f).map (·.drop 1)) == some [[.imm 32, .imm 8]]
#guard ((lowerUnchecked litArrSrc).toOption.bind (irFn · "wc_lit")).map cellAccesses ==
  some [(24, 4), (28, 4)]
-- `U8`: stride 1, so the cap is `arrBytesMax` itself
#guard ((lowerSrc rawCfg u8ArrSrc).toOption.bind (irFn · "wc_ub")).any fun f =>
  (Lower.Device.insts f).any fun
    | .select .ule _ _ (.imm m) _ (.imm 0) => m.toNat == Lower.DevMem.arrBytesMax
    | _ => false
-- the record array at a run-time index: each field through its own cell register (base + offset,
-- base + offset + 4), at displacement 0
#guard ((lowerSrc rawCfg recArrSrc).toOption.bind (irFn · "wc_ra")).map cellAccesses ==
  some [(0, 4), (0, 4), (0, 4), (0, 4)]
#guard (arrLow.bind (irFn · "wc_arr")).map cellAccesses == some [(0, 2), (0, 2)]
#guard ((lowerSrc rawCfg u8ArrSrc).toOption.bind (irFn · "wc_ub")).map cellAccesses ==
  some [(0, 1)]
#guard ((lowerSrc rawCfg paramArrSrc).toOption.bind (irFn · "wc_pa")).map cellAccesses ==
  some [(0, 2)]

/-- A slot's locative at a run-time index, stored in an object; `rd` loads it back and reads the
slot through it (after the call of `rd`). -/
def keepSrc : String := "
def rd(o : Ptr own (Loc dev U16)) : Int =
  let c = load o
  let w = load c
  let x = toInt w
  ret x

def keep{n}(a : ({Loc dev Array[n] U16 | ini >= n} * Int[n]) * Int) : Int =
  let (bk, t) = a
  let (b, k) = bk
  let m = nameI t
  iflt m < k as i then
    let c = b[i]
    let o = new[Loc dev U16] c
    let x = rd(o)
    ret x
  else
    ret 1

def main(u : Unit) : Int =
  ret 0
"

def keepLow : Option Lower.Lowered := (lowerSrc rawCfg keepSrc).toOption

/-- The words `keep` stores into the object (the `new`'s 64-bit stores), in order. -/
def keepStores (f : Func) : List Operand :=
  (Lower.Device.insts f).filterMap fun
    | .store _ .w64 _ v => some v
    | _ => none

#guard errOf (lowerSrc rawCfg keepSrc) == "ok"
-- the object holds the buffer's base, the parameter word `a.0` unchanged (the trace word), and a
-- register offset `i·2` (the scalar word): no interior address is stored
#guard (keepLow.bind (irFn · "wc_keep")).map (fun f => (keepStores f).length) == some 2
#guard (keepLow.bind (irFn · "wc_keep")).any fun f =>
  (keepStores f).contains (.reg "a.0") && (keepStores f).all fun
    | .reg r => r == "a.0" || r.startsWith "off%"
    | _ => false
-- `rd` reads the slot through a cell register holding base + offset, at 16 bits
#guard (keepLow.bind (irFn · "wc_rd")).map cellAccesses == some [(0, 2)]
#guard (keepLow.map fun l => errOf (Lower.Device.check l.ir)) == some "ok"
-- map and unmap: slots 15 and 16, in the runtime's argument order
#guard (arrLow.bind (irFn · "wc_arr")).map (fun f => (Lower.Device.insts f).filterMap fun
  | .call ds g as => if g == Lower.Names.devmemMap || g == Lower.Names.devmemUnmap then
      some (ds.length, g, as.length) else none
  | _ => none) ==
  some [(1, Lower.Names.devmemMap, 2), (0, Lower.Names.devmemUnmap, 2)]
#guard (arrLow.map fun l => errOf (Lower.Device.check l.ir)) == some "ok"
-- a unit that maps or unmaps without creating also gets slots 14-23
#guard ((lowerSrc rawCfg "
def um{d}(a : Dev[d] * U64) : Int =
  let v = devUnmap[d] a
  ret 0

def main(u : Unit) : Int =
  ret 0
").toOption.map fun l => Lower.Device.createsDevMem l.ir) == some true

#guard errOf (listing arrSrc) == "ok"

/-- The device-memory lines of function `f` (creation, map, unmap, cell accesses, the stride). -/
def arrLines (src : String) (f : String) : List String :=
  match listing src with
  | .ok t => (fnLines t f).filter fun l =>
      l.contains "(%rcx)" || l.contains "devmem" || l.contains "cmov" || l.contains "imul" ||
      l.startsWith "\taddq"
  | .error e => [e]

/-- info: 	imulq %rcx, %rax
	cmovbe %rdx, %rax
	call scc_rt_devmem_create
	imulq %rcx, %rax
	addq %rcx, %rax
	movw %ax, (%rcx)
	addq %rcx, %rax
	movw (%rcx), %ax
	call scc_rt_devmem_map
	call scc_rt_devmem_unmap -/
#guard_msgs in #eval IO.println ("\n".intercalate (arrLines arrSrc "wc_arr"))

/-- info: 	imulq %rcx, %rax
	cmovbe %rdx, %rax
	call scc_rt_devmem_create
	imulq %rcx, %rax
	addq %rcx, %rax
	addq %rcx, %rax
	movl %eax, (%rcx)
	addq %rcx, %rax
	movl %eax, (%rcx)
	addq %rcx, %rax
	movl (%rcx), %eax
	addq %rcx, %rax
	movl (%rcx), %eax -/
#guard_msgs in #eval IO.println ("\n".intercalate (arrLines recArrSrc "wc_ra"))

/-- info: 	imulq %rcx, %rax
	cmovbe %rdx, %rax
	call scc_rt_devmem_create
	imulq %rcx, %rax
	addq %rcx, %rax
	movb %al, (%rcx) -/
#guard_msgs in #eval IO.println ("\n".intercalate (arrLines u8ArrSrc "wc_ub"))

/-- info: 	imulq %rcx, %rax
	addq %rcx, %rax
	addq %rcx, %rax
	movw (%rcx), %ax -/
#guard_msgs in #eval IO.println ("\n".intercalate (arrLines paramArrSrc "wc_pa"))

/-- info: 	imulq %rcx, %rax
	addq %rcx, %rax
	movq %rax, -16(%rcx)
	movq %rax, (%rcx) -/
#guard_msgs in #eval IO.println ("\n".intercalate (arrLines keepSrc "wc_keep"))

/-- info: 	movq -16(%rcx), %rax
	movq (%rcx), %rax
	addq %rcx, %rax
	movw (%rcx), %ax -/
#guard_msgs in #eval IO.println ("\n".intercalate (arrLines keepSrc "wc_rd"))

/-! ### Refusals -/

/-- info: "type error in 'f': loadAt works on own buffers; use idx on a shared one" -/
#guard_msgs in #eval errOf (lowerSrc rawCfg "
def f{d}(a : Dev[d] * (Int * Int)) : Int =
  let (h, p) = a
  let (s, t) = p
  let n = nameI s
  let q = devNew[U32] h n
  ifnull q then
    ret 2
  else b =>
    let m = nameI t
    iflt m < n as i then
      let x = load b[i]
      ret 0
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
")

/-- info: "type error in 'f': xchgAt works on own buffers; use idx on a shared one" -/
#guard_msgs in #eval errOf (lowerSrc rawCfg "
def f{d}(a : Dev[d] * (Int * Int)) : Int =
  let (h, p) = a
  let (s, t) = p
  let n = nameI s
  let q = devNew[U32] h n
  ifnull q then
    ret 2
  else b =>
    let m = nameI t
    iflt m < n as i then
      let v = cvt U32 1
      let x = xchg b[i] v
      ret 0
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
")

/-- info: "type error in 'f': cas needs a protocol word or a pub cell" -/
#guard_msgs in #eval errOf (lowerSrc rawCfg "
def f{d}(a : Dev[d] * (Int * Int)) : Int =
  let (h, p) = a
  let (s, t) = p
  let n = nameI s
  let q = devNew[U32] h n
  ifnull q then
    ret 2
  else b =>
    let m = nameI t
    iflt m < n as i then
      let c = b[i]
      let v = cvt U32 1
      cas c v -> v as r then ret 0 else ret 1
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
")

/-- info: "type error in 'f': devNew: device memory holds only 8/16/32/64-bit integer cells and records of them" -/
#guard_msgs in #eval errOf (lowerSrc rawCfg "
def f{d}(a : Dev[d] * Int) : Int =
  let (h, t) = a
  let n = nameI t
  let q = devNew[Array[4] U32] h n
  ret 0

def main(u : Unit) : Int =
  ret 0
")

/-- info: "load b[i]: not on device memory" -/
#guard_msgs in #eval errOf (lowerUnchecked (uncheckedOp "load b[i]"))

/-- info: "xchg b[i]: not on device memory" -/
#guard_msgs in #eval errOf (lowerUnchecked (uncheckedOp "xchg b[i] v"))

/-- info: "bufInit: not on device memory" -/
#guard_msgs in #eval errOf (lowerUnchecked (uncheckedOp "bufInit b i v"))

/-! ## `Device.has` without an access -/

def createOnlySrc : String := "
def f{d}(h : Dev[d]) : Int =
  let q = devNew[U64] h
  ret 0

def main(u : Unit) : Int =
  ret 0
"

#guard ((lowerSrc rawCfg createOnlySrc).toOption.map fun l =>
  (Lower.Device.has l.ir, l.ir.funcs.all (·.cellRegs.isEmpty))) == some (true, true)
#guard ((lowerSrc rawCfg plainSrc).toOption.map fun l => Lower.Device.has l.ir) == some false

end Scc.Test.DevMem
