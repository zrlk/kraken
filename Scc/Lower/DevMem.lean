import Scc.Lower.Device
import Scc.Config
import WeakCore.CoreTerm

/-!
# Device memory: WeakCore's `devNew` and `Ptr dev` cells (`--host raw`, x86-64; uncertified)

WeakCore's `devNew hd none τ` creates one zero-filled cell of device memory for the device `hd`
(`Dev[d]`), as `Ptr? dev τ`, `null` when creation fails. `τ` is an 8/16/32/64-bit integer cell
or a record of them (`Ty.devMemCellOK`). `devNew hd (some n) τ` creates `k` such slots, the
value `k` of `n`, as `Ptr? dev Array[k] τ`; there are no arrays of arrays and no pointers in
device memory. Loads and stores through `Ptr dev`/`Loc dev` reach the cells; WeakCore's reads of
device memory are havoc reads, which a real load refines.

**Creation.** `devNew` is a call of kernel routine slot 14, `scc_rt_devmem_create(device
handle, bytes, alignment)` (the runtime's `SccRtDevmemCreate`), which returns the memory's
address, or 0 (`null`) when it creates nothing. The handle is the `Dev[d]` word (a device object
of the kernel); `bytes` is the record's size by `Device.cellLayout`; the alignment is 8 (the
runtime gives at least 4096). The runtime zero-fills the pages, as WeakCore's creation does.

**Arrays.** The slots of a device array follow each other at `stride τ` bytes (decision D1:
the element's C `sizeof` at natural alignment, so `U8` 1, `U16` 2, `U32` 4, `{U64, U32}` 16).
`stride` is the one definition every array access and every creation uses. An array of `k`
slots is `k · stride τ` bytes, created by the same routine (alignment 8); a `k` with more than
`arrBytesMax` bytes, and `k = 0`, create nothing (the routine returns 0 for 0 bytes): `null`,
which WeakCore's creation may return. Slot `i` is at `base + i · stride τ`, a register address
for a run-time `i`, and the slot's cells at constant offsets from it (`cellsAt`). No bounds
check: WeakCore's checker accepts `b[i]` only when `i < k` is provable.

**Mapping.** WeakCore's `devMap` and `devUnmap` are calls of kernel routine slots 15 and 16,
`scc_rt_devmem_map(device handle, base)` (the bus word, or 0) and
`scc_rt_devmem_unmap(device handle, bus word)` (the runtime's `SccRtDevmemMap`/`Unmap`).

**Lending.** WeakCore's lending operations (the core forms its parser writes for
`let x = lnNew[d, τ] h n else F` and `let p = lend[d, τ] h b n else F`, and `takeBack`, `devMapO`)
are calls of kernel routine slots 18-23. A lendable buffer is an own array of `k` one-word cells
(`U64`, `I64`, lanes: the front end refuses records), laid out as every array (`Scc/LAYOUT.md`
§3): the cells from `b`, the header at `b − 8`. The routines (the runtime's, which keeps each
buffer's length and mapping):

* `scc_rt_ln_try(h, k)` (18) and `scc_rt_lend_try(h, k)` (21): the status word, 0 when the
  runtime cannot create, or the device cannot take, `k` cells; the program takes its `else` branch;
* `scc_rt_ln_new(h, k)` (19): the cells' address `b` of a new zero-filled lendable buffer of `k`
  cells, with the word at `b − 8` free for the header; it does not return when it cannot (it is
  called only after a nonzero `scc_rt_ln_try`); the lowering then stores the array header there;
* `scc_rt_lend(h, q)` (20): `q = b` the cells' address; the bus word for the device. It does not
  return when `q` is not the start of one of its own lendable buffers (WeakCore's `lend` never
  fails, and memory of the heap must never be mapped). The token `Lent[d, c, k]` is `q` itself,
  one scalar word;
* `scc_rt_take_back(t, k)` (22): the cells' address of the buffer the token `t` names, now the
  program's again; the lowering stores the header again (the device can reach its page);
* `scc_rt_devmap_o(h, q)` (23): a read-only mapping of the own buffer at `q` for the device, its
  bus word or 0; the buffer stays the program's (WeakCore peeks the argument). Unmap is slot 16.

`check` keeps them to `--host raw` and x86-64 (`opTys`), as every device-memory routine.

**Layout.** The integer cells of `τ` (`leaves`, in declared order, nested records flattened) are
laid out flat by `Device.cellLayout`: each at its natural alignment, little-endian, the record
padded to a multiple of 8 bytes. A nested record is not aligned as a whole, as a C struct would
be: in `{U8, {U8, U32}}` the cells are at 0, 1 and 4 (C: 0, 4, 8). A sub-record that starts at
byte `s` of the record has its cells at `layoutFrom s` (the same fold, continued), so a chain of
`fld`s reaches each cell at its `cellLayout` offset.

**Values.** A `Ptr dev τ` is one word, the cell's address; a `Loc dev τ` is `(base, offset)` with
the byte offset in the offset word's scalar half, as every locative (`Scc.Obj`). The base is
always the address the creation returned; a slot at a run-time index keeps it and has a register
offset, and the address `base + offset` is formed right before each access (`Scc.Lower.devSlot`).
With a constant offset the cells' places are known (`cellsAt`); with a register offset they are
taken from the value's first cell (`relCells`), and refused when they depend on the value's
place in its slot. A device-memory address sits in a trace word, as every `Ptr`: there is no
collector yet (`--gc none`), so nothing reads it as a heap reference; a collector must skip the
device-memory pool.

**Accesses.** Each `load` and `store` through device memory gets a fresh cell register
(`IR.Func.cellRegs`) holding the base, its one definition, and makes one access of exactly its
width per cell (`Scc.Lower.Device`, "Single-width cells"): on x86-64 `movb`/`movw`/`movl`/`movq`,
loads zero-extended (`movzx`), which is a `fix` value's representation.

**Where.** `check` refuses device memory on `--host linux` (a Linux process has no device memory,
and no routine creates it) and on AArch64 (only the x86-64 units' routine table has the device
memory slots, `Tcb.kabiSlotsX64`, `Scc.Lower.X64.KabiUnit`). So a program with device memory is never certified
(certification is Linux only); `Device.has` also counts the creation calls.
-/

open CoreLang CoreTerm
open Scc.IR

namespace Scc.Lower.DevMem

/-- The IR width of a WeakCore width. -/
def width : Wd → Width
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64

/-- The integer cells of a device-memory type, in declared order (nested records flattened);
`none` unless the type is `Ty.devMemCellOK`. -/
def leaves : Ty → Option (List Width)
  | .fix _ w => some [width w]
  | .prod a b => do pure ((← leaves a) ++ (← leaves b))
  | _ => none

/-- **The cells of widths `ws` laid out from byte `s`**: each cell's byte offset, at its natural
alignment, and the byte after the last cell. `Device.cellLayout ws` is `layoutFrom 0 ws`, with
the end rounded up to 8 (`cellLayout_eq`). -/
def layoutFrom (s : Nat) (ws : List Width) : List Nat × Nat :=
  ws.foldl (init := (([] : List Nat), s)) fun (offs, at_) w =>
    let o := (at_ + w.bytes - 1) / w.bytes * w.bytes
    (offs ++ [o], o + w.bytes)

theorem cellLayout_eq (ws : List Width) :
    Device.cellLayout ws = ((layoutFrom 0 ws).1, ((layoutFrom 0 ws).2 + 7) / 8 * 8) := rfl

/-- The size in bytes of a device-memory cell of type `τ` (`Device.cellLayout`). -/
def size (τ : Ty) : Option Nat := (leaves τ).map fun ws => (Device.cellLayout ws).2

/-- The cells of a value of type `u` at byte `s`: each cell's byte offset and width, in order. -/
def cellsAt (s : Nat) (u : Ty) : Option (List (Nat × Width)) :=
  (leaves u).map fun ws => (layoutFrom s ws).1.zip ws

/-- The byte offset of the second field of a record `prod c1 c2` that starts at byte `s`: after
`c1`'s cells laid out from `s`, at the natural alignment of `c2`'s first cell. -/
def fld1At (s : Nat) (c1 c2 : Ty) : Option Nat := do
  let w1 ← leaves c1
  let w2 ← leaves c2
  let e := (layoutFrom s w1).2
  match w2 with
  | [] => pure e
  | w :: _ => pure ((e + w.bytes - 1) / w.bytes * w.bytes)

/-- **The stride of a device array of element type `τ`** (decision D1, the one definition):
the end of `τ`'s cells (`layoutFrom 0`) rounded up to the largest cell's alignment, C's
`sizeof` at natural alignment. A one-cell `devNew` keeps `size` (rounded up to 8). -/
def stride (τ : Ty) : Option Nat := do
  let ws ← leaves τ
  let a := ws.foldl (fun m w => max m w.bytes) 1
  let e := (layoutFrom 0 ws).2
  pure ((e + a - 1) / a * a)

/-- The most bytes a device array may have: a longer one creates nothing (`null`). The pool is
far smaller; the bound keeps `k · stride` below `2^64`. -/
def arrBytesMax : Nat := 2 ^ 40

/-- A device-memory target scc lowers: a `Ty.devMemCellOK` cell, or an array of them. -/
def targetOK : Ty → Bool
  | .array _ t => t.devMemCellOK
  | t => t.devMemCellOK

/-- The places, modulo 8, at which a value of type `u` may start within its slot: the multiples
of its first cell's width below 8. A slot starts at a multiple of every cell's alignment (`stride`)
and `fld` aligns a field's first cell, so a value starts at such a place; the layout from `s`
depends only on `s mod 8` (every alignment divides 8). -/
def starts (u : Ty) : List Nat :=
  match leaves u with
  | some (w :: _) => (List.range 8).filter (· % w.bytes == 0)
  | _ => [0]

/-- `f s` for every place `s` of `starts u`, when they all agree; else `none`. -/
def agreeOn {α : Type} [BEq α] (u : Ty) (f : Nat → Option α) : Option α := do
  let vs ← (starts u).mapM f
  let v ← vs.head?
  if vs.all (· == v) then some v else none

/-- **The cells of a value of type `u` at a register offset** (a slot at a run-time index): each
cell's byte offset from the value's first cell, and its width; `none` when they depend on the
value's place in its slot (`starts`). -/
def relCells (u : Ty) : Option (List (Nat × Width)) :=
  agreeOn u fun s => (cellsAt s u).map (·.map fun (d, w) => (d - s, w))

/-- The byte offset of field 1 of a pair `c1 × c2` from the pair's first cell, at a register offset;
`none` when it depends on the pair's place in its slot. -/
def relFld1 (c1 c2 : Ty) : Option Nat :=
  agreeOn (.prod c1 c2) fun s => (fld1At s c1 c2).map (· - s)

-- The record of the tests: {U8, U16, U32, U64} at 0, 2, 4, 8, 16 bytes.
private def u8 : Ty := .fix false .w8
private def u16 : Ty := .fix false .w16
private def u32 : Ty := .fix false .w32
private def u64 : Ty := .fix false .w64
private def rec4 : Ty := .prod u8 (.prod u16 (.prod u32 u64))
#guard leaves rec4 == some [.w8, .w16, .w32, .w64]
#guard Device.cellLayout [.w8, .w16, .w32, .w64] == ([0, 2, 4, 8], 16)
#guard size rec4 == some 16
#guard size u32 == some 8
#guard cellsAt 0 rec4 == some [(0, .w8), (2, .w16), (4, .w32), (8, .w64)]
-- a chain of `fld`s reaches the `cellLayout` offsets
#guard fld1At 0 u8 (.prod u16 (.prod u32 u64)) == some 2
#guard fld1At 2 u16 (.prod u32 u64) == some 4
#guard fld1At 4 u32 u64 == some 8
#guard cellsAt 8 u64 == some [(8, .w64)]
-- nested records are flat: {U8, {U8, U32}} has its cells at 0, 1, 4 (a C struct: 0, 4, 8)
#guard Device.cellLayout ((leaves (.prod u8 (.prod u8 u32))).getD []) == ([0, 1, 4], 8)
#guard fld1At 0 u8 (.prod u8 u32) == some 1
#guard cellsAt 1 (.prod u8 u32) == some [(1, .w8), (4, .w32)]
-- the same leaves nested the other way: {{U8, U8}, U32}
#guard fld1At 0 (.prod u8 u8) u32 == some 4
#guard (Device.cellLayout [.w16, .w16, .w32, .w8, .w8, .w16, .w64]).1 ==
  (layoutFrom 0 [.w16, .w16, .w32, .w8, .w8, .w16, .w64]).1
-- not device memory
#guard leaves .int == none
#guard leaves (.prod u8 (.ptr .own u8)) == none
#guard leaves (.array (.lit 2) u8) == none
-- array strides: the element's `sizeof` at natural alignment (D1)
#guard stride u8 == some 1
#guard stride u16 == some 2
#guard stride u32 == some 4
#guard stride u64 == some 8
#guard stride rec4 == some 16
#guard stride (.prod u32 u32) == some 8
#guard stride (.prod u64 (.prod u32 (.prod u16 u16))) == some 16
#guard stride (.prod u64 u32) == some 16
#guard stride (.prod u16 u8) == some 4
#guard stride (.prod u8 (.prod u8 u8)) == some 3
#guard stride .int == none
#guard stride (.array (.lit 2) u8) == none
#guard targetOK (.array (.lit 2) u16) && targetOK (.array (.var 0) rec4) && targetOK u8
#guard !targetOK (.array (.lit 2) (.array (.lit 2) u8)) && !targetOK (.array (.lit 2) (.ptr .dev u8))
-- cells at a register offset: an integer cell at 0; {U32, U32} at 0 and 4 wherever it starts;
-- {U32, U64} (0 and 8 from 0, 4 and 8 from 4) and {U8, {U8, U32}} depend on the place: refused
#guard starts u16 == [0, 2, 4, 6]
#guard relCells u16 == some [(0, .w16)]
#guard relCells (.prod u32 u32) == some [(0, .w32), (4, .w32)]
#guard relCells (.prod u32 u64) == none
#guard relCells (.prod u8 (.prod u8 u32)) == none
#guard relCells (.prod u64 (.prod u32 u32)) == some [(0, .w64), (8, .w32), (12, .w32)]
#guard relFld1 u32 u32 == some 4
#guard relFld1 u64 (.prod u32 u32) == some 8
#guard relFld1 u32 u64 == none

/-! ## Where device memory is lowered -/

/-- Whether a type mentions device memory (mode `dev`). -/
def Ty.hasDev : Ty → Bool
  | .ptr μ t | .ptrOpt μ t | .loc μ t => μ == .dev || Ty.hasDev t
  | .prod a b | .sum a b | .code a b _ => Ty.hasDev a || Ty.hasDev b
  | .array _ t | .refine t _ | .iex t | .tex _ t | .mu t | .iall t => Ty.hasDev t
  | _ => false

/-- The device-memory targets in a type (`τ` of each `Ptr dev τ`, `Ptr? dev τ`, `Loc dev τ`). -/
def Ty.devTargets : Ty → List Ty
  | .ptr μ t | .ptrOpt μ t | .loc μ t => (if μ == .dev then [t] else []) ++ Ty.devTargets t
  | .prod a b | .sum a b | .code a b _ => Ty.devTargets a ++ Ty.devTargets b
  | .array _ t | .refine t _ | .iex t | .tex _ t | .mu t | .iall t => Ty.devTargets t
  | _ => []

/-- The types an operation names (those through which a device-memory value can enter a block:
its creation, `null`, `zero`, packages, buffers). -/
def opTys : Op → List Ty
  | .devNew _ none τ => [.ptrOpt .dev τ]
  -- the length's index is not known here; the target's shape is what `check` needs
  | .devNew _ (some _) τ => [.ptrOpt .dev (.array (.lit 0) τ)]
  -- map and unmap call device-memory routines: they count as naming device memory (unmap names
  -- no type; its bus word is a 64-bit cell's address), so `check` keeps them to `--host raw`
  | .ext (.devMap _ τ _) _ => [.ptr .dev τ]
  | .ext (.devUnmap _) _ => [.ptr .dev (.fix false .w64)]
  -- the lending operations call the lending routines (slots 18-23): they count as naming device
  -- memory, so `check` keeps them to `--host raw` and x86-64 (the buffer is an own array, and its
  -- cells, lanes included, need not be device-memory cells: the bus word stands for the target)
  | .ext (.lnTry ..) _ | .ext (.lnNew ..) _ | .ext (.lend ..) _ | .ext (.lendTry ..) _
  | .ext (.takeBack ..) _ | .ext (.devMapO ..) _ => [.ptr .dev (.fix false .w64)]
  -- the window operations: their accesses and checks are lowered for `--host raw`, x86-64 only
  -- (AArch64 until its device accesses are single aligned loads and stores of the declared width)
  | .ext (.winSplit ..) _ | .ext (.winReg ..) _ | .ext (.winSplitD ..) _ | .ext (.winReadAtD ..) _
  | .ext (.winShare ..) _ | .ext (.winReadS ..) _ => [.ptr .dev (.fix false .w64)]
  -- handler binding's `rebind` calls the kernel routine of slot 17: kept to `--host raw`, x86-64
  | .call "rebind" _ _ _ => [.ptr .dev (.fix false .w64)]
  | .null μ τ => [.ptrOpt μ τ]
  | .zero τ | .newBuf _ τ | .pack _ _ τ => [τ]
  | .packT _ σ τ => [σ, τ]
  | _ => []

/-- The types an expression names (`opTys` of each operation, in every branch). -/
def exprTys : Expr → List Ty
  | .let_ _ op e => opTys op ++ exprTys e
  | .split _ _ _ e | .unpack _ _ _ e | .unpackT _ _ _ e | .region _ _ _ _ e
  | .openPub _ _ _ _ e => exprTys e
  | .case _ _ e₁ _ e₂ | .ifnull _ e₁ _ e₂ | .parity _ _ e₁ e₂ | .ifeq _ _ e₁ e₂
  | .iflt _ _ _ e₁ e₂ | .cas _ _ _ _ _ _ e₁ e₂ | .casp _ _ _ _ _ _ _ _ e₁ e₂ =>
      exprTys e₁ ++ exprTys e₂
  | .ret _ => []
  | .tail _ _ _ ts => ts

/-- The types a program names: every block's argument and result types, and `exprTys` of its
body. -/
def progTys (p : Prog) : List Ty :=
  p.flatMap fun d => d.argTy :: d.retTy :: exprTys d.body

/-- **Where device memory is lowered** (see the module docstring): the identity on a program
that names no device memory; otherwise refused unless `--host raw` and x86-64, and every
device-memory target must be a `Ty.devMemCellOK` cell or an array of them (`targetOK`). -/
def check (cfg : Config) (p : Prog) : Except String Unit := do
  let tys := progTys p
  unless tys.any Ty.hasDev do return
  if cfg.host != .raw then
    throw "device memory (`Ptr dev`, `devNew`) needs --host raw: a Linux process has no device memory"
  if cfg.arch != .x64 then
    throw "device memory (`Ptr dev`, `devNew`) is lowered for x86-64 only"
  if let some t := (tys.flatMap Ty.devTargets).find? (!targetOK ·) then
    throw s!"device memory holds only 8/16/32/64-bit integer cells, records of them and arrays of those, not {repr t}"

end Scc.Lower.DevMem
