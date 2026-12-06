import Scc.Lower.Restricted
import Scc.Lower.SpecA64

/-!
# Restricted functions, AArch64: the boundary check in the caller's prologue

`Scc.Lower.Restricted.apply` leaves restricted functions without a prologue check and gives, for
each checked function that calls or tail-calls one, the bytes `need'` its prologue must check for.
`foldChecks` rewrites the emitter's items of each such function `f` (frame `F`,
`Scc.Emit.A64.fnCtx`), where `K = Restricted.checkConst need'`. The emitter fuses the check and the
allocation (`sub x9, sp, #F; mrs x10, tpidr_el0; ldr x10, [x10, #8]; subs xzr, x9, x10;
b.lo <stub>; mov sp, x9`); the rewrite checks `K` and allocates `F` separately:

    sub x9, sp, #K; mrs x10, tpidr_el0; ldr x10, [x10, #8]; subs xzr, x9, x10; b.lo <stub>;
    sub sp, sp, #F

`K` is at most 4095 or a multiple of 4096 up to `Restricted.maxCheck`, so `sub x9, sp, #K` is one
instruction (a shifted immediate above 4095), which the GC tables reader classifies. The grow
stub's `mov x0, #F` becomes `mov x0, #K`: a grow makes room for what the check asked for.

Each replaced sequence must be exactly the emitter's (regenerated with its helpers), so a change of
the emitter makes the rewrite fail instead of producing a wrong check. `emitAllR` is `emitAll`
followed by the rewrite, with every field computed from the items recomputed. Untrusted:
restricted code is not certified.
-/

namespace Scc.Lower.A64.Restricted

open Scc.IR Scc.Emit.A64

/-- The printed line of an item, to compare items (`Item` has no `BEq`). -/
def line (it : Item) : String := it.render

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
  let some fi := p.funcs.findIdx? (·.name == fname) | throw s!"restricted rewrite: no function {fname}"
  let f := p.funcs[fi]!
  unless f.checkStack do throw s!"restricted rewrite: {fname} has no stack check"
  let areas := StackMap.argAreas p argRegs.length
  let c := fnCtx p.abortFn p.growth areas fi f
  let k := Restricted.checkConst need
  if k < c.frame then throw s!"restricted rewrite: {fname}: check {k} below the frame {c.frame}"
  -- the function's items: from its label to the next `.type` line (the next function), or the end
  let isStart (it : Item) : Bool := line it == line (lbl fname)
  let pre := its.takeWhile (!isStart ·)
  if pre.length == its.length then throw s!"restricted rewrite: no label {fname}"
  let rest := its.drop pre.length
  let isNext (it : Item) : Bool := match it with
    | .raw s => s.startsWith ".type " || s.startsWith ".p2align"
    | _ => false
  let body := (rest.take 1) ++ ((rest.drop 1).takeWhile (!isNext ·))
  let post := rest.drop body.length
  let lab := if c.maps then [lbl (c.local "stack_check")] else []
  let tail := [readTp .X10] ++ ldrOff .W64 .X10 (xs .X10) IR.Tcb.stackLimit ++
    [cmpReg .W64 .X9 .X10, jcc .CC (c.local (if c.maps then "stack_grow" else "abort_stack"))]
  let old := [lbl fname] ++ lab ++ addImm (xs .X9) spW64 (-(c.frame : Int)) ++ tail ++ [movSp spW64 (xs .X9)]
  let new := [lbl fname] ++ lab ++ addImm (xs .X9) spW64 (-(k : Int)) ++ tail ++
    addImm spW64 spW64 (-(c.frame : Int))
  unless (body.take old.length).map line == old.map line do
    throw s!"restricted rewrite: {fname}: the prologue is not the emitter's"
  let body := new ++ body.drop old.length
  let body ← if c.maps then
      replaceOnce s!"grow stub in {fname}" body
        (movImm .X0 c.frame ++ [call IR.StackMap.morestackSym])
        (movImm .X0 k ++ [call IR.StackMap.morestackSym])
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

/-- **The AArch64 emission of a program with restricted functions**: `Restricted.apply` (which
`scc` has already run, so it cannot fail here; it is idempotent), `emitAll`, then `foldChecks`.
On a program without restricted declarations it is `emitAll`. -/
def emitAllR (l : Lowered) (gw : Option (List (Array (List Int) × List (List Nat))) := none) :
    Except String Emitted := do
  let (l, checks) ← Lower.Restricted.apply .arm l
  foldChecks (← emitAll l gw) checks gw

end Scc.Lower.A64.Restricted
