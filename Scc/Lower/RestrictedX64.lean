import Scc.Lower.Restricted
import Scc.Lower.SpecX64

/-!
# Restricted functions, x86-64: the boundary check in the caller's prologue

`Scc.Lower.Restricted.apply` leaves restricted functions without a prologue check and gives, for
each checked function that calls or tail-calls one, the bytes `need'` its prologue must check for.
`foldChecks` rewrites the emitter's items of each such function `f` (frame size `F`, from
`Scc.Emit.X64.frameOf`), where `K = Restricted.checkConst need'`:

* the check `leaq -F(%rsp), %rax` becomes `leaq -(K-8)(%rsp), %rax` (after `push %rbp`, `%rsp` is
  the entry stack pointer less 8, so the check holds when `K` bytes fit below the entry stack
  pointer); the frame itself (`subq $F, %rsp`) is unchanged;
* the grow stub's `movl $F, %edi` becomes `movl $(K-8), %edi`: a grow makes room for what the
  check asked for.

Each replaced item must be exactly the emitter's (regenerated with its helpers), inside `f`'s
items, so a change of the emitter makes the rewrite fail instead of producing a wrong check.
`emitAllR` is `emitAll` followed by the rewrite, with every field computed from the items
recomputed. Untrusted: restricted code is not certified.
-/

namespace Scc.Lower.X64.Restricted

open Scc.IR Scc.Emit.X64

/-- The items an `E` action writes, in order. -/
def itemsOf (m : E Unit) : Except String (List Item) := do
  let ((), s) ← m.run {}
  pure s.out.reverse

/-- The printed line of an item, to compare items (`Item` has no `BEq`). -/
def line (it : Item) : Option String := (render [it]).toOption

/-- Replace the one occurrence of `old` in `its` by `new`; fails unless there is exactly one. -/
def replaceOnce (what : String) (its old new : List Item) : Except String (List Item) := do
  let o := old.map line
  let hits := (List.range its.length).filter fun i => ((its.drop i).take old.length).map line == o
  match hits with
  | [i] => pure (its.take i ++ new ++ its.drop (i + old.length))
  | [] => throw s!"restricted rewrite: no {what}"
  | _ => throw s!"restricted rewrite: {what} occurs more than once"

/-- The rewrite of one function `f` (see the module docstring) in the items `its` of program `p`. -/
def foldOne (p : IR.Program) (its : List Item) (fname : String) (need : Nat) : Except String (List Item) := do
  let some f := p.funcs.find? (·.name == fname) | throw s!"restricted rewrite: no function {fname}"
  unless f.checkStack do throw s!"restricted rewrite: {fname} has no stack check"
  let areas := StackMap.argAreas p argRegs.length
  let size := (frameOf areas f).size
  let k := Restricted.checkConst need - 8
  if k < size then throw s!"restricted rewrite: {fname}: check {k} below the frame {size}"
  -- the function's items: from its label to its `.size` line
  let isStart (it : Item) : Bool := line it == line (.d (.label fname))
  let pre := its.takeWhile (!isStart ·)
  if pre.length == its.length then throw s!"restricted rewrite: no label {fname}"
  let rest := its.drop pre.length
  let endLine := line (.dir s!".size {fname}, .-{fname}")
  let body := rest.takeWhile (line · != endLine)
  let post := rest.drop body.length
  let oldChk ← itemsOf (ins (i64 (.lea rax64 (mem .rsp (-(size : Int))))))
  let newChk ← itemsOf (ins (i64 (.lea rax64 (mem .rsp (-(k : Int))))))
  let body ← replaceOnce s!"stack check in {fname}" body oldChk newChk
  let body ← if p.growth.isSome then do
      let oldG ← itemsOf (do movl .rdi size; callSym StackMap.morestackSym)
      let newG ← itemsOf (do movl .rdi k; callSym StackMap.morestackSym)
      replaceOnce s!"grow stub in {fname}" body oldG newG
    else pure body
  pure (pre ++ body ++ post)

/-- **The boundary checks** (`checks`: `Restricted.apply`'s second result) in the emission `e`,
every field computed from the items recomputed. -/
def foldChecks (e : Emitted) (checks : List (Sym × Nat))
    (gw : Option (List (Array (List Int) × List (List Nat))) := none) : Except String Emitted := do
  if checks.isEmpty then return e
  let mut items := e.items
  for (f, n) in checks do
    items ← foldOne e.low.ir items f n
  let tables := tablesOf e.low.ir items gw
  pure { e with items, prog := textDirectives items,
                secs := Scc.Emit.Data.Secs.ofProgram e.low.ir.data
                  (if e.low.ir.growth.isSome then some e.safepoints else none) (tblOf tables),
                tables }

/-- **The x86-64 emission of a program with restricted functions**: `Restricted.apply` (which
`scc` has already run, so it cannot fail here; it is idempotent), `emitAll`, then `foldChecks`.
On a program without restricted declarations it is `emitAll`. -/
def emitAllR (l : Lowered) (gw : Option (List (Array (List Int) × List (List Nat))) := none) :
    Except String Emitted := do
  let (l, checks) ← Lower.Restricted.apply .x64 l
  foldChecks (← emitAll l gw) checks gw

end Scc.Lower.X64.Restricted
