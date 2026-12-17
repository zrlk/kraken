import Scc.IR.Core

/-!
# The x86-64 displacement check (untrusted)

An x86-64 memory operand `disp(%reg)` has a signed 32-bit displacement. The emitter
(`Scc.Emit.X64.emitInst`) writes an IR address `⟨base, disp⟩` as such an operand, so a
displacement outside `[-2^31, 2^31)` cannot be encoded: GNU `as` refuses the text, or a
truncation would give another address. The lowering keeps every displacement inside it
(`Scc.Lower.cellAddrs`, `Scc.Lower.devCells`: a large constant offset goes into a register).
`checkDisp32` is the guard behind that: `scc-x64` (`Scc.DriverX64.emitWith`) refuses a program
with an address the emitter could not encode, so that a future producer of large displacements
fails at compile time instead of truncating.
-/

namespace Scc.Emit.X64
open Scc.IR

/-- Whether `d` fits an x86-64 `disp32`. -/
def fitsDisp32 (d : Int) : Bool := decide (-2 ^ 31 ≤ d) && decide (d < 2 ^ 31)

/-- The address of a memory instruction, if any. -/
def instAddr : Inst → Option Addr
  | .load _ _ _ a | .store _ _ a _ | .rmw _ _ a _ | .cas _ a _ _ => some a
  | _ => none

/-- Refuse a program with a memory address whose displacement is not a `disp32`. -/
def checkDisp32 (p : Program) : Except String Unit := do
  for f in p.funcs do
    for b in f.blocks do
      for i in b.insts do
        if let some a := instAddr i then
          if !fitsDisp32 a.disp then
            throw s!"{f.name}: address displacement {a.disp} is outside the signed 32-bit range of an x86-64 memory operand"

end Scc.Emit.X64
