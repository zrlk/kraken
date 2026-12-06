import Scc.Cert.DefAssign
import Scc.Cert.MapsCheckA64

/-!
# Definite assignment of the listed slots on AArch64 (untrusted)

`Scc.Cert.DefAssign.check` on scc's AArch64 text: the items and tags of the tables
(`Scc.Cert.MapsA64.fnTagsA64`).

The grow stub's save words (`saves`): before its call the stub stores registers at
`[sp, #K]` (or `[sp]`) and then sets the frame record with `add x29, sp, #B`; with no other
write of `sp` after its first instruction, the store at `K` writes the word at `K − B` from the
frame record its call map is relative to.
-/

namespace Scc.Cert.DefAssignA64

/-- The AArch64 lines of the text. -/
def lines (its : List Scc.Emit.A64.Item) : List String := its.map (·.render)

/-- The offset `K` of a store `str xN, [sp, #K]` / `str xN, [sp]`. -/
def spStore (s : String) : Option Int :=
  if !s.startsWith "\tstr x" then none else
  match s.splitOn ", [sp" with
  | [_, "]"] => some 0
  | [_, r] => if r.startsWith ", #" && r.endsWith "]" then
      ((r.drop 3).dropEnd 1).toNat?.map Int.ofNat else none
  | _ => none

/-- The slots the grow stub at label `l` writes before its call, if its sequence is as
described in the module docstring. -/
def saves (ls : List String) (l : String) : Option (List Int) := do
  let body ← Scc.Cert.DefAssign.stubLines ls l (·.startsWith "\tbl ")
  let (pre, post) := body.span (!·.startsWith "\tadd x29, sp, #")
  let fr ← post.head?
  let b ← (fr.drop "\tadd x29, sp, #".length).toNat?
  -- `sp` is written only by the first line (`sub sp, sp, #F`), `x29` only by the `add`
  guard ((pre.drop 1).all fun s => !s.startsWith "\tsub sp" && !s.startsWith "\tadd sp" && !s.startsWith "\tmov sp")
  guard ((post.drop 1).all fun s => (s.splitOn "sp").length ≤ 1 || s.startsWith "\tmovz")
  pure (pre.filterMap fun s => (spStore s).map (· - Int.ofNat b))

/-- The check on the emitted items `its` of the IR program `p`. -/
def check (p : Scc.IR.Program) (its : List Scc.Emit.A64.Item) : Except String Unit := do
  let (items, fns) ← Scc.Cert.MapsA64.fnTagsA64 p its
  Scc.Cert.DefAssign.check fns items (saves (lines its))

/-- The survey form (heap and stack slots). -/
def checkAll (p : Scc.IR.Program) (its : List Scc.Emit.A64.Item) : Except String Unit := do
  let (items, fns) ← Scc.Cert.MapsA64.fnTagsA64 p its
  Scc.Cert.DefAssign.checkAll fns items (saves (lines its))

end Scc.Cert.DefAssignA64
