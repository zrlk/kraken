import Scc.IR.StackMap

/-!
# Device accesses and the window bounds check (uncertified)

**Device registers.** An IR function marks the registers that hold device addresses
(`IR.Func.devRegs`); every `load` and `store` whose address base is one of them is a *device
access*. The emitters make each device access as exactly one access of its width: x64 always does
(a `mov` of the access width), and on AArch64 a byte or halfword device store is `strb`/`strh`
(`Scc.Emit.A64.narrowStore`), never the doubleword read-modify-write of an ordinary sub-word store,
which would read and rewrite neighbouring device registers. The term lowering gives each
device-indexed register access (WeakCore's `mmioReadD`, `mmioWriteD`) a fresh device register
holding the register's address (`Scc.Lower.devReg`); the BAR page tests build them by hand.

The marker is per register, not per access, so a device address must have a register of its own.
`check` enforces the rules the emitters rely on:

* a device register is not a stack register or a trace register (`Func.stackRegs`,
  `Func.heapRegs`): a device address is a plain word that the stack maps never rewrite;
* it has a single definition: either it is a parameter that no instruction writes, or it is not a
  parameter and exactly one instruction writes it (this keeps one register from holding a device
  address at one point and a memory address at another);
* no `rmw` goes through it (no atomic read-modify-write on a device);
* a device load has order `plain` or `acq`, a device store `plain` or `rel` (WeakCore's
  `mmioReadD`/`mmioWriteD` admit no others). The AArch64 emitter makes a `rel` device store
  `dmb sy` and then the store of its width (`Scc.Emit.A64.FnCtx.inst`): a DMB orders accesses to
  Device memory (Arm ARM DDI 0487 M.d, B2.10.2; B2.4.1.1, Peripheral arrival order), `dmb sy`
  every earlier access before every later one (C6.2.150). x64 makes every device store a plain
  `mov` (TSO; uncached device memory is strongly ordered).

**Device loads wait for their value.** WeakCore's rule for certified programs assumes that a
thread's accesses to one device arrive at it in program order, reads included. Over PCI Express
that is not given: a non-posted request may pass another non-posted request (a read passes a
read), and a posted request must be able to pass a non-posted one (a write passes an earlier
read); only write-write and write-then-read are ordered (PCIe 6.0, §2.4.1, Table 2-42, B3, A3/A4,
A2a, B2a). The Arm architecture leaves such reordering outside its scope (Arm ARM M.d B2.10:
"Some interconnect fabrics, such as PCIe, perform very limited reordering"), and a DMB only
orders; it does not wait for a read's value. So every device load, plain or `acq`, waits for its
value before the thread's next instruction:

* AArch64: the load of its width, then `dsb ld` (`Scc.Emit.A64.FnCtx.inst`). No instruction after
  a DSB performs any part of its functionality until the DSB completes, and a DSB for reads
  completes when the earlier explicit reads are complete (B2.6). `dsb ld` is at least as strong as
  the `dmb ld` an `acq` load needs (C6.2.150), so it replaces it.
* x64: the `mov` of its width, then `lfence` (`Scc.Emit.X64.emitInst`). A load before an LFENCE
  receives its data before the LFENCE completes, and no later instruction begins execution until
  the LFENCE completes (Intel SDM, LFENCE).

Device stores are unchanged: PCIe keeps write-write and write-then-read order only within one
Traffic Class and without Relaxed or ID-Based Ordering (`Kraken/Litmus/KNOWN_GAPS.md`, "Device
windows"), and the wait after each load covers a store after a load. Cell registers (below) are
unchanged too: a cell is memory, not a device register.

**Single-width cells.** An IR function also marks the registers that address narrow
*device-memory cells* (`IR.Func.cellRegs`): integer cells of 8, 16, 32 or 64 bits, laid out by
`cellLayout` (fields in declared order, each at its natural alignment, little-endian, the record
padded to a multiple of 8 bytes whose padding is never accessed; the layout rule WeakCore confirmed
as a trust item on our lowering). Every `load` and `store` through a cell register is one access
of exactly its width: x64 as for device registers; on AArch64 `ldrb`/`ldrh`/`ldr` and
`strb`/`strh`/`str` (`Scc.Emit.A64.narrowStore`, never the doubleword read-modify-write). Unlike a
device register (Device memory), a cell is memory, so its ordered accesses keep the acquire and
release instructions and add the device barriers: an
`acq` load is `ldar<w>` and then `dmb ld`, a `rel` store `dmb sy` and then `stlr<w>` (`stlrb`,
`stlrh`, `stlr w`, `stlr x`); `dmb sy` orders every earlier access before every later one and
`dmb ld` earlier reads before later accesses (Arm ARM DDI 0487 M.d C6.2.150). x64 makes them plain
`mov`s (TSO). Nothing produces cell registers yet except tests, which use ordinary memory.

`check` enforces for cell registers the same per-register rules as for device registers (not a
stack or trace register, a single definition, no `rmw`, loads `plain`/`acq`, stores
`plain`/`rel`), and also

* no register is both a device and a cell register;
* **single width** (`singleWidth`): through one cell register, two accesses at the same
  displacement have the same width, and accesses at different displacements do not overlap.

The single-width check is per register and per function: two registers that address one cell, or
another function's accesses, are the producer's duty (WeakCore's type rule: a model cell is one
location of its width, and a record is not loaded or stored as one wider access).

`has` tells whether a program declares any device or cell register; such a program is not
certified (Kraken's AArch64 lowering conditions refuse `strb`/`strh` and the byte and halfword
`stlr`, and scc's memory relation and events have neither device accesses nor narrow cells), so
`scc` must refuse `--cert`, `--cert-fails`, `--blocks`, `--code` and `--granule` for it.

**The bounds check** (`checkBlocks`; `boundsBlocks` for an indexed access): for a window with
base `b` and length `n` in bytes, an offset `o`, a size `s` (a byte count, possibly 0) and an
alignment `a` (a power of two), the check passes when, in unsigned 64-bit arithmetic,

1. `n ≥ s` (no test for `s = 0`),
2. `o ≤ n - s` (computed only after step 1, so it does not wrap),
3. `a` divides `o`, or `b + o` (a parameter; `x & (a - 1) = 0`; no test for `a = 1`).

Then `b + o ≤ b + n - s`, which does not wrap when the window lies in the address space. An indexed
access of width `w` uses `s = a = w` bytes; a run-time split uses `s = 0`. The check is at most
three conditional branches, one `sub`, one `and` and one wrapping `add`: no checked addition, no
call, so no abort edge. It has two exits: the failure label, taken with nothing written, and the
success label, taken with the address in its register. Restricted code may use it: its failure is a
branch, not an abort.
-/

namespace Scc.Lower.Device

open Scc.IR

/-- Whether `a` is a device address of `f` (its base is one of `f`'s device registers). -/
def isDev (f : Func) (a : Addr) : Bool := f.devRegs.contains a.base

/-- Whether `a` is a cell address of `f` (its base is one of `f`'s cell registers). -/
def isCell (f : Func) (a : Addr) : Bool := f.cellRegs.contains a.base

/-- The instructions of a function, in block order. -/
def insts (f : Func) : List Inst := f.blocks.flatMap (·.insts)

/-- Whether some function of `p` calls a device-memory routine: the creation routine
(`Tcb.devmemCreateSym`, WeakCore's `devNew`, `Scc.Lower.DevMem`), map or unmap (`Tcb.kabiSlotsDev`).
It does not choose the routine table: every x86-64 raw unit has the device-memory slots
(`Tcb.kabiSlotsX64`). -/
def createsDevMem (p : Program) : Bool :=
  p.funcs.any fun f => (insts f).any fun
    | .call _ g _ => Tcb.kabiSlotsDev.any (·.1 == g)
    | _ => false

/-- Whether a program uses device memory: it declares a device or a cell register in some
function, or creates device memory (`createsDevMem`, which covers a `devNew` whose cells are
never accessed). -/
def has (p : Program) : Bool :=
  p.funcs.any (fun f => !f.devRegs.isEmpty || !f.cellRegs.isEmpty) || createsDevMem p

/-- How many instructions of `f` write `r`. -/
def defCount (f : Func) (r : Reg) : Nat :=
  ((insts f).filter fun i => (StackMap.instDefs i).contains r).length

/-- The rules for one instruction of `f` through the registers `regs` of kind `kind` (`"device"`
or `"cell"`; see the module docstring). -/
def checkInstOf (kind : String) (regs : List Reg) (f : Func) : Inst → Except String Unit
  | .load o _ _ a =>
    if regs.contains a.base && o == .rel then
      throw s!"{f.name}: release {kind} load through {a.base}"
    else pure ()
  | .store o _ a _ =>
    if regs.contains a.base && o == .acq then
      throw s!"{f.name}: acquire {kind} store through {a.base}"
    else pure ()
  | .rmw _ _ a _ =>
    if regs.contains a.base then
      throw s!"{f.name}: atomic read-modify-write through {kind} register {a.base}"
    else pure ()
  | .cas _ a _ _ =>
    if regs.contains a.base then
      throw s!"{f.name}: compare-and-swap through {kind} register {a.base}"
    else pure ()
  | _ => pure ()

/-- The device rules for one instruction of `f`. -/
def checkInst (f : Func) : Inst → Except String Unit := checkInstOf "device" f.devRegs f

/-- The rules shared by device and cell registers, for the registers `regs` of kind `kind`: not a
stack or trace register, a single definition, and `checkInstOf` for every instruction. -/
def checkRegs (kind : String) (regs : List Reg) (f : Func) : Except String Unit := do
  for r in regs do
    if f.stackRegs.contains r then throw s!"{f.name}: {kind} register {r} is a stack register"
    if f.heapRegs.contains r then throw s!"{f.name}: {kind} register {r} is a trace register"
    let n := defCount f r
    if f.params.contains r then
      if n != 0 then throw s!"{f.name}: {kind} register {r} is a parameter and is written {n} time(s)"
    else if n != 1 then
      throw s!"{f.name}: {kind} register {r} is written {n} time(s), not once"
  for i in insts f do checkInstOf kind regs f i

/-- The device rules for one function (see the module docstring). -/
def checkFunc (f : Func) : Except String Unit := checkRegs "device" f.devRegs f

/-! ## Single-width cells -/

/-- The accesses of `f` through the register `r`: each `load` and `store` whose address base is `r`,
as its displacement and its width in bytes, in instruction order. -/
def accesses (f : Func) (r : Reg) : List (Int × Nat) :=
  (insts f).filterMap fun
    | .load _ w _ a | .store _ w a _ => if a.base == r then some (a.disp, w.bytes) else none
    | _ => none

/-- **Single width** through the cell register `r` of `f`: two accesses at the same displacement
have the same width, and accesses at different displacements do not overlap. -/
def singleWidth (f : Func) (r : Reg) : Except String Unit := do
  let acc := accesses f r
  for (d₁, n₁) in acc do
    for (d₂, n₂) in acc do
      if d₁ == d₂ then
        if n₁ != n₂ then
          throw s!"{f.name}: cell register {r}: the cell at {d₁} is accessed at {n₁} and at {n₂} bytes"
      else if d₁ < d₂ + n₂ && d₂ < d₁ + n₁ then
        throw s!"{f.name}: cell register {r}: the accesses at {d₁} ({n₁} bytes) and at {d₂} ({n₂} bytes) overlap"

/-- The cell rules for one function (see the module docstring). -/
def checkCells (f : Func) : Except String Unit := do
  for r in f.cellRegs do
    if f.devRegs.contains r then throw s!"{f.name}: register {r} is both a device and a cell register"
  checkRegs "cell" f.cellRegs f
  for r in f.cellRegs do singleWidth f r

/-- **The layout of a record of cells** of widths `ws`, in declared order: each cell's byte offset,
at its natural alignment, and the record's size, rounded up to a multiple of 8 bytes (the padding is
never accessed). Little-endian, nothing else added: the layout rule WeakCore confirmed as a trust
item on our lowering. -/
def cellLayout (ws : List Width) : List Nat × Nat :=
  let (offs, size) := ws.foldl (init := (([] : List Nat), 0)) fun (offs, at_) w =>
    let o := (at_ + w.bytes - 1) / w.bytes * w.bytes
    (offs ++ [o], o + w.bytes)
  (offs, (size + 7) / 8 * 8)

/-- The device and cell rules for a whole program; the identity on programs without device or
cell registers. -/
def check (p : Program) : Except String Unit := do
  for f in p.funcs do
    unless f.devRegs.isEmpty do checkFunc f
    unless f.cellRegs.isEmpty do checkCells f

/-! ## The bounds check -/

/-- What the alignment test of the bounds check tests: the offset or the address. -/
inductive AlignOn
  | off | addr
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The labels the bounds check entered at `l` uses: `l` itself (the length test), the offset
test, the alignment test of the offset and the address computation (with the alignment test of
the address). -/
def boundsLabels (l : Label) : Label × Label × Label × Label :=
  (l, s!"{l}_off", s!"{l}_al", s!"{l}_addr")

/-- **The general bounds check** as IR blocks (see the module docstring), entered at `l`, for the
window `(base, len)`, the offset `off`, a size `size` (a byte count, 0 allowed) and an alignment
`align` (a power of two; 1 means no test) of the offset (`on = .off`) or of the address
(`on = .addr`). In unsigned 64-bit arithmetic it jumps to `fail` unless

1. `len ≥ size` (no test for `size = 0`),
2. `off ≤ len - size` (computed after step 1, so it does not wrap; `off ≤ len` for `size = 0`),
3. `align` divides `off` (`on = .off`) or `base + off` (`on = .addr`, tested after the range
   tests, so that `base + off ≤ base + len` does not wrap when the window lies in the address
   space),

and otherwise sets `addr := base + off` and jumps to `ok`. `t` is a temporary. It has no checked
addition and no call. `addr` may be a device register: this is its one definition; on the failure
paths it is either not written or written but not used for an access. An indexed access is the
check with `size = align` = the access width in bytes; a run-time split at `off` is the check with
`size = 0`. The labels are `boundsLabels l` (unused ones are not placed). -/
def checkBlocks (l : Label) (base len off addr t : Reg) (size align : Nat) (on : AlignOn)
    (ok fail : Label) : List Block :=
  let (lLen, lOff, lAl, lAddr) := boundsLabels l
  let alOff := align > 1 && on == .off
  let alAddr := align > 1 && on == .addr
  let m : UInt64 := (align - 1).toUInt64
  let offB : Label → Block := fun next =>
    if size == 0 then ⟨lOff, [], .br .ugt (.reg off) (.reg len) fail next⟩
    else ⟨lOff, [.bin .sub t (.reg len) (.imm size.toUInt64)], .br .ugt (.reg off) (.reg t) fail next⟩
  let addrB : Block :=
    if alAddr then
      ⟨lAddr, [.bin .add addr (.reg base) (.reg off), .bin .and t (.reg addr) (.imm m)],
        .br .ne (.reg t) (.imm 0) fail ok⟩
    else ⟨lAddr, [.bin .add addr (.reg base) (.reg off)], .jmp ok⟩
  (if size == 0 then [⟨lLen, [], .jmp lOff⟩]
   else [⟨lLen, [], .br .ult (.reg len) (.imm size.toUInt64) fail lOff⟩]) ++
  [offB (if alOff then lAl else lAddr)] ++
  (if alOff then [⟨lAl, [.bin .and t (.reg off) (.imm m)], .br .ne (.reg t) (.imm 0) fail lAddr⟩]
   else []) ++
  [addrB]

/-- **The bounds check of an indexed access** of width `w`: `checkBlocks` with size and alignment
`w.bytes`, the alignment tested on the offset. -/
def boundsBlocks (l : Label) (base len off addr t : Reg) (w : Width) (ok fail : Label) :
    List Block :=
  checkBlocks l base len off addr t w.bytes w.bytes .off ok fail

/-- Whether blocks have no abort edge and leave the function only by their exits: no checked
addition, no call, no system call, and every terminator a jump or a branch. -/
def noAbort (bs : List Block) : Bool :=
  bs.all fun b =>
    b.insts.all (fun
      | .addChk .. | .call .. | .syscall .. | .clone .. => false
      | _ => true) &&
    match b.term with
    | .jmp _ | .br .. => true
    | _ => false

end Scc.Lower.Device
