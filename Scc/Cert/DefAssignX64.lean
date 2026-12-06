import Scc.Cert.DefAssign
import Scc.Cert.MapsCheckX64

/-!
# Definite assignment of the listed slots on x64 (untrusted)

`Scc.Cert.DefAssign.check` on scc's x64 text: the items and tags of the tables
(`Scc.Cert.MapsX64.fnTagsX64`, instruction sizes all 1 as in the tables' check, so the addresses
in a message are instruction indices).

The grow stub's save words (`saves`): the stub is entered by the prologue's `jb` before the frame
is allocated, with `%rsp = %rbp` (the function's lines from its last `movq %rsp, %rbp` before
the `jb` to the `jb` change neither), and its `k`th `pushq` before its call writes the word at `-8k` from the frame record.
-/

namespace Scc.Cert.DefAssignX64

/-- The x64 lines of the text. -/
def lines (its : List Scc.Emit.X64.Item) : List String := its.filterMap (·.line?)

/-- The slots the grow stub at label `l` writes before its call, if its sequence and its
entry are as described in the module docstring. -/
def saves (ls : List String) (l : String) : Option (List Int) := do
  let body ← Scc.Cert.DefAssign.stubLines ls l (·.startsWith "\tcall ")
  -- the prologue: from `movq %rsp, %rbp` to the `jb` to the stub, nothing writes %rsp
  let before := ls.takeWhile (· != s!"\tjb {l}")
  guard (before.length < ls.length)
  let back := before.reverse
  let pre := back.takeWhile (· != "\tmovq %rsp, %rbp")
  guard (pre.length < back.length)
  guard (pre.all fun s => ((s.splitOn "%rsp").length ≤ 1 || s.startsWith "\tleaq ") &&
    !s.startsWith "\tpush" && !s.startsWith "\tpop" && !s.startsWith "\tcall")
  let n := (body.filter (·.startsWith "\tpushq %")).length
  guard (body.all fun s => s.startsWith "\tpushq %" ||
    ((s.splitOn "%rsp").length ≤ 1 && !s.startsWith "\tpop"))
  pure ((List.range n).map fun (k : Nat) => -(8 * (Int.ofNat k + 1)))

/-- The check on the emitted items `its` of the IR program `p`. -/
def check (p : Scc.IR.Program) (its : List Scc.Emit.X64.Item) : Except String Unit := do
  let (items, fns) ← Scc.Cert.MapsX64.fnTagsX64 p its (Scc.Cert.MapsX64.unitSizes its)
  Scc.Cert.DefAssign.check fns items (saves (lines its))

/-- The survey form (heap and stack slots). -/
def checkAll (p : Scc.IR.Program) (its : List Scc.Emit.X64.Item) : Except String Unit := do
  let (items, fns) ← Scc.Cert.MapsX64.fnTagsX64 p its (Scc.Cert.MapsX64.unitSizes its)
  Scc.Cert.DefAssign.checkAll fns items (saves (lines its))

end Scc.Cert.DefAssignX64
