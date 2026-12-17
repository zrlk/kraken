import Scc.Lower.Spec
import Scc.Lower.Program

/-!
# Restricted functions (uncertified)

A WeakCore `restricted` declaration may run as an interrupt handler, on a stack where the thread
pointer is not the running thread's: its compiled code reads no TCB field, so it has **no
prologue stack check**. The one exception is the barrier's bad mask under `--gc lvb`
(`Scc.Lower.Lvb`), which is `--host linux` only; the mask's source on `--host raw` is open
(`Scc/LAYOUT.md` §10). There is one compiled copy of each restricted function. Its stack is
accounted for at compile time instead, in three steps.

* **No check in restricted code** (`apply`): the IR function `wc_<f>` of every restricted
  declaration (`syms`) gets `checkStack := false`. The marker is this set, read off the source
  program (`Lowered.checked`), not a field of the IR: the emitters then write neither the check nor
  the grow stub. Its calls keep their safepoint maps. No grow can run while a restricted frame is
  on a stack, because restricted code calls only restricted functions and runtime routines, and
  only a failing check grows.
* **The byte check** (`apply`): `need g`, by `stackNeed`'s equations over the restricted
  functions (which call no other compiled function), must be at most `bytesPerCell · S_g`, with `S_g` the declaration's stack
  budget in WeakCore cells. WeakCore counts live words, and scc's frames hold a slot per IR
  register, so this check can refuse a function WeakCore accepts. The message gives the budget
  that would fit.
* **The boundary check** (`apply`'s second result; the item rewrites `Scc.Lower.X64.Restricted`
  and `Scc.Lower.A64.Restricted`): unrestricted code reaches restricted code only by a direct call
  or tail call (code values are not lowered). Each checked function that calls or tail-calls a
  restricted function checks in its prologue for `need' f`, not only for its own frame:

      need' f = max (frameE f + max over restricted calls g of (callCost + need g))
                    (max over restricted tail calls g of need g)

  The check runs on a thread stack with a valid TCB, and on failure it grows or aborts as today.
  A spawn whose entry is restricted is covered the same way, because its trampoline
  `scc_rt_thr_<f>` is a checked caller, and so is `main` (called by `scc_rt_main`).
  The value checked is `checkConst need'`: up to 4095 bytes as is, else rounded up to a multiple
  of 4096 (AArch64 encodes it as one shifted 12-bit immediate, which the GC tables reader
  classifies). Both ISAs use the same value, which must be at most `maxCheck`.

Runtime routine calls (`print`, `unpark`, the abort edge) are not counted, as in `stackNeed`.
Restricted code is not certified: `scc --cert`, `--cert-fails`, `--blocks`, `--code` and `--granule`
refuse a program with a restricted declaration (`Scc.Cli`).
-/

open CoreLang CoreTerm
open Scc.IR

namespace Scc.Lower.Restricted

/-- Bytes of stack per WeakCore stack cell (provisional). -/
def bytesPerCell : Nat := 64

/-- The largest check value: AArch64's `sub x9, sp, #imm, lsl #12` reaches 4095 · 4096. -/
def maxCheck : Nat := 4095 * 4096

/-- The value a prologue checks for a need of `n` bytes: `n` up to 4095, else `n` rounded up to a
multiple of 4096. -/
def checkConst (n : Nat) : Nat := if n ≤ 4095 then n else (n + 4095) / 4096 * 4096

/-- The restricted declarations of a source program: IR symbol, source name and declared stack
budget. -/
def syms (p : Prog) : List (Sym × String × Nat) :=
  p.filterMap fun d => match d.kind with
    | .restricted _ s _ _ => some (Names.user d.name, d.name, s)
    | _ => none

/-- Whether a source program has a restricted declaration. -/
def has (p : Prog) : Bool := !(syms p).isEmpty

/-- Why `applyE` refuses: the restricted functions over their byte budgets (IR symbol and
`apply`'s message, in declaration order), or any other refusal (its message). -/
inductive Refusal where
  | budget (over : List (Sym × String))
  | other (msg : String)

/-- `apply`'s message for a refusal: the first function over its budget, as `apply` reports it. -/
def Refusal.msg : Refusal → String
  | .budget ((_, m) :: _) => m
  | .budget [] => "restricted functions: an empty budget refusal"
  | .other m => m

/-- `apply` with its refusal as a value: every restricted function over its byte budget, not
only the first, so that a caller can replace those functions and try again
(`Scc.Be.EmitX64.passesR`). -/
def applyE (arch : Arch) (l : Lowered) : Except Refusal (Lowered × List (Sym × Nat)) := do
  let rs := syms l.checked.prog
  if rs.isEmpty then return (l, [])
  let isR (g : Sym) : Bool := rs.any (·.1 == g)
  let funcs := l.ir.funcs.map fun f => if isR f.name then { f with checkStack := false } else f
  let ir := { l.ir with funcs }
  for (g, _, _) in rs do
    unless funcs.any (·.name == g) do throw (.other s!"restricted function {g} was not lowered")
  let areas := StackMap.argAreas ir (argRegCount arch)
  -- restricted code calls only restricted functions and runtime routines, so the restricted
  -- functions' needs are a closed system (a plain function's recursion does not enter it)
  let fs := funcs.filter fun f => isR f.name
  -- A restricted function allocates nothing: WeakCore's checker refuses every allocating
  -- operation there (`opAllocates`, a boxed `inl`/`inr` included); a defence on the lowered code.
  for f in fs do
    if f.blocks.any fun b => b.insts.any fun | .call _ g _ => g == Names.alloc | _ => false then
      throw (.other s!"restricted function {f.name}: a call of the allocator {Names.alloc} in restricted code")
  let names := fs.map (·.name)
  let calls (f : Func) : List Sym := f.blocks.flatMap fun b => b.insts.filterMap fun
    | .call _ g _ => if names.contains g then some g else none
    | _ => none
  let tails (f : Func) : List Sym := f.blocks.filterMap fun b => match b.term with
    | .tail g _ => if names.contains g then some g else none
    | _ => none
  let rows := fs.map fun f => (f.name, frameE arch areas f, calls f, tails f)
  let get (m : List (Sym × Nat)) (g : Sym) : Nat := (m.lookup g).getD 0
  let step (m : List (Sym × Nat)) : List (Sym × Nat) := rows.map fun (n, fr, cs, ts) =>
    (n, max (fr + cs.foldl (fun a g => max a (callCost arch + get m g)) 0)
            (ts.foldl (fun a g => max a (get m g)) 0))
  let m := (List.range (fs.length + 1)).foldl (fun m _ => step m) (names.map (·, 0))
  if step m != m then
    let bad := (step m).filterMap fun (n, v) => if v != get m n then some n else none
    throw (.other s!"unbounded stack need: non-tail recursion through the restricted functions {bad}")
  -- the byte check of every restricted function
  let over := rs.filterMap fun (g, src, s) =>
    let n := get m g
    if n > bytesPerCell * s then
      some (g, s!"'{src}': a restricted function needs {n} bytes of stack on {arch.name}, more than its stack budget of {s} cells allows ({bytesPerCell} bytes per cell, {bytesPerCell * s} bytes); a budget of {(n + bytesPerCell - 1) / bytesPerCell} cells fits")
    else none
  unless over.isEmpty do throw (.budget over)
  -- the boundary checks of the checked callers
  let rcalls (f : Func) : List Sym := f.blocks.flatMap fun b => b.insts.filterMap fun
    | .call _ g _ => if isR g then some g else none
    | _ => none
  let rtails (f : Func) : List Sym := f.blocks.filterMap fun b => match b.term with
    | .tail g _ => if isR g then some g else none
    | _ => none
  let mut checks : List (Sym × Nat) := []
  for f in funcs do
    if !f.checkStack then continue
    let (n, fr, c, t) := (f.name, frameE arch areas f, rcalls f, rtails f)
    if c.isEmpty && t.isEmpty then continue
    let need' := max fr (max (fr + c.foldl (fun a g => max a (callCost arch + get m g)) 0)
      (t.foldl (fun a g => max a (get m g)) 0))
    if checkConst need' > maxCheck then
      throw (.other s!"{n}: the stack check before a restricted call needs {need'} bytes, more than {maxCheck}")
    if need' > fr then checks := checks ++ [(n, need')]
  pure ({ l with ir }, checks)

/-- **Restricted functions on `arch`** (see the module docstring): the lowering with the
restricted functions unchecked, and for every checked function whose boundary check exceeds its
own frame, its symbol and `need'` (in `p.funcs` order). Refuses a restricted function over its
byte budget, a non-tail cycle, and a boundary check over `maxCheck`. Idempotent; the identity
(with no checks) on a program without restricted declarations. -/
def apply (arch : Arch) (l : Lowered) : Except String (Lowered × List (Sym × Nat)) :=
  (applyE arch l).mapError Refusal.msg

end Scc.Lower.Restricted
