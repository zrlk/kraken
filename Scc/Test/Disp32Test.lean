import Scc.Lower.Term
import Scc.Emit.X64Disp

/-!
# Large constant offsets and the x86-64 displacement check

`Scc.Lower.cellAddrsImm`: a constant offset word folds into the displacements while every
displacement is a `disp32`; a slot 2 GiB or more into an object goes through a register
holding `base + lo(off)` (scalar words) or `base − hi(off)` (trace words). `Scc.Emit.X64.checkDisp32`
refuses a program with a displacement outside `[-2^31, 2^31)`.
-/

namespace Scc.Test.Disp32
open Scc.IR Scc.Lower

/-- The addresses and the instructions `cellAddrsImm` emits from an empty state. -/
def run (w : UInt64) (sl : List (Bool × Nat)) : Option (List Addr × List Inst) :=
  match (cellAddrsImm "b" 16 w sl).run {} with
  | .ok (as, s) => some (as, (s.cur.map (·.2.toList)).getD [])
  | .error _ => none

-- a small offset: folded, no instruction
/-- The addresses as (base, displacement) pairs and the number of instructions. -/
def shape (w : UInt64) (sl : List (Bool × Nat)) : Option (List (Reg × Int) × Nat) :=
  (run w sl).map fun (as, is) => (as.map fun a => (a.base, a.disp), is.length)

#guard shape 40 [(false, 0), (false, 1)] = some ([("b", 40), ("b", 48)], 0)
#guard shape (3 * 2 ^ 32 + 8) [(false, 0), (true, 0)] = some ([("b", 8), ("b", -(16 + 3))], 0)
-- the last folded scalar slot: 2^31 − 8 + 0
#guard (run (2 ^ 31 - 8) [(false, 0)]).map (·.2.length) = some 0
-- 2 GiB in: the scalar half in a register, displacement 0 and 8
#guard (run (2 ^ 31) [(false, 0), (false, 1)]).map (·.1.map (·.disp)) = some [0, 8]
#guard (run (2 ^ 31) [(false, 0), (false, 1)]).map (·.2.length) = some 1
-- a large trace half: the trace words through `b − tb`
#guard (run ((2 ^ 31) * 2 ^ 32) [(true, 0), (true, 1)]).map (·.1.map (·.disp)) = some [-16, -24]
-- a slot that crosses 2^31 only at its second word: no folding for any word
#guard (run (2 ^ 31 - 8) [(false, 0), (false, 1)]).map (·.1.map (·.disp)) = some [0, 8]

/-- One function with one load at displacement `d`. -/
def prog (d : Int) : Program :=
  { funcs := [{ name := "f", params := ["b"],
                blocks := [{ label := "entry", insts := [.load .plain .w64 "x" ⟨"b", d⟩], term := .ret [] }] }],
    data := [], start := "f", abortFn := "f" }

#guard (Scc.Emit.X64.checkDisp32 (prog (2 ^ 31 - 1))).toBool
#guard (Scc.Emit.X64.checkDisp32 (prog (-2 ^ 31))).toBool
#guard !(Scc.Emit.X64.checkDisp32 (prog (2 ^ 31))).toBool
#guard !(Scc.Emit.X64.checkDisp32 (prog (-2 ^ 31 - 1))).toBool

end Scc.Test.Disp32
