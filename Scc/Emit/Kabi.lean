import Scc.IR.Core

/-!
# The unit's routine table (`--host raw`)

`--host raw` units reach the kernel routines through trampolines, one per slot of
`Scc.IR.Tcb.kabiSlots`. The unit holds its own routine table, and each trampoline jumps through
its slot's word pc-relatively (`Scc.Lower.KabiX64`, `Scc.Lower.KabiA64`); nothing reads the TCB's
routine table word (`Scc.IR.Tcb.kabi`).

The table is the section `sectionName`, first in the unit's writable segment (the link script
places it, `Scc/Test/elf/raw.ld`), 4 KiB aligned and padded to 4 KiB:

* word 0: `magic`, `"SCCKABI1"` read as a little-endian word;
* word 1: the number of slots, one per trampoline: the ISA's, never the unit's (`slotsX64` on
  x86-64, the slots of `Tcb.kabiSlotsX64`; `slots` on AArch64, those of `Tcb.kabiSlots`);
* words `2 .. n+1`: the routine words in slot order, zero in the file: the runtime fills them
  before entry. Compiled code never writes them.

The global label `sym` names the table, and `slotSym n` names slot `n`'s routine word
(`sym + 16 + 8·n`). Untrusted: raw units are not certified.
-/

namespace Scc.Emit.Kabi

/-- The table's section. -/
def sectionName : String := ".scc_kabi"
/-- The table's global label. -/
def sym : String := "scc_kabi"
/-- The table's magic: `"SCCKABI1"` as a little-endian word. -/
def magic : Nat := 0x314942414b434353
/-- The label of slot `n`'s routine word: `sym + 16 + 8·n`. -/
def slotSym (n : Nat) : String := s!"scc_kabi_{n}"
/-- The number of slots of an AArch64 unit: one per trampoline. -/
def slots : Nat := Scc.IR.Tcb.kabiSlots.length
/-- The number of slots of every x86-64 unit (`Tcb.kabiSlotsX64`). -/
def slotsX64 : Nat := Scc.IR.Tcb.kabiSlotsX64.length
/-- The table's alignment and size in bytes. -/
def size : Nat := 4096

/-- The table's assembler lines (`progbits`: the section type's spelling, `@progbits` on
x86-64, `%progbits` on AArch64): the section switch, the alignment,
the global label, the magic, the slot count, one zero word per slot under its label, and the
padding to `size`. Labels are returned as `.inr l`, every other line as `.inl s`, so that each
ISA builds its own label items. The slots are `sl` (default `Tcb.kabiSlots`, AArch64's;
`Tcb.kabiSlotsX64` on x86-64). -/
def lines (progbits : String) (sl : List (String × Nat) := Scc.IR.Tcb.kabiSlots) :
    List (String ⊕ String) :=
  [.inl s!".section {sectionName},\"aw\",{progbits}", .inl s!".balign {size}",
   .inl s!".globl {sym}", .inr sym, .inl s!".quad {magic}", .inl s!".quad {sl.length}"] ++
  sl.flatMap (fun (_, n) => [.inr (slotSym n), .inl ".quad 0"]) ++
  [.inl s!".balign {size}"]

#guard "SCCKABI1".toList.zipIdx.foldl (fun a (c, i) => a + c.toNat * 256 ^ i) 0 == magic
#guard slots == 14
#guard 16 + 8 * slots ≤ size
#guard (Scc.IR.Tcb.kabiSlots.map (·.2)) == List.range slots
#guard slotsX64 == 17
#guard 16 + 8 * slotsX64 ≤ size
#guard (Scc.IR.Tcb.kabiSlotsX64.map (·.2)) == List.range slotsX64

end Scc.Emit.Kabi
