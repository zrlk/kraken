import Scc.Be.Alloc

/-!
# Self tail calls as loops (IR to IR, untrusted)

`loopify f`: every `tail f args` of `f` to itself becomes assignments of the arguments to the
parameters (a parallel assignment, sequentialised; a cycle goes through a fresh register of the
parameter's kind) and a jump to the entry block. The prologue (stack check, frame, saves,
parameter moves) runs once; the iterations run in the same frame, with no stack check (the
frame does not grow) and no restore of callee-saved registers (they stay saved).

Only functions the allocator handles (`Scc.Be.Alloc.eligible`) with a stack check, no
stack-address parameter, and with self tail calls of exactly their parameter count.
-/

namespace Scc.Be.Loop

open Scc.IR

/-- The sequential form of the parallel assignment `ms` (destination, source); `fresh n` names
the `n`-th temporary. The temporaries made and the instructions. -/
def seqMoves (ms : List (IR.Reg × IR.Operand)) (fresh : Nat → IR.Reg) (n0 : Nat) :
    List (IR.Reg × IR.Reg) × List IR.Inst × Nat := Id.run do
  let mut pend := ms.filter fun (d, s) => s != .reg d
  -- `p := p` stays as a use of `p` (no code when `p` is in a register): the parameter stays live
  -- around the loop, as the lowering's function has it live up to the tail call
  let mut out : Array IR.Inst := (ms.filter fun (d, s) => s == .reg d).toArray.map fun (d, s) => .mov d s
  let mut temps : List (IR.Reg × IR.Reg) := []
  let mut n := n0
  for _ in [0:2 * ms.length + 2] do
    if pend.isEmpty then break
    match pend.find? (fun (d, _) => !pend.any fun (_, s) => s == .reg d) with
    | some (d, s) =>
      out := out.push (.mov d s)
      pend := pend.filter (·.1 != d)
    | none =>
      match pend.head? with
      | some (d, _) =>
        let t := fresh n
        n := n + 1
        temps := (t, d) :: temps
        out := out.push (.mov t (.reg d))
        pend := pend.map fun (d', s') => (d', if s' == .reg d then .reg t else s')
      | none => pure ()
  return (temps, out.toList, n)

/-- The comment `loopify` leaves at each loop jump (the stack-map comparison of
`tools/be_maps.py` skips functions with it: their maps may list renumbered slots). -/
def marker : String := "scc-be-x64: self tail call as a loop"

/-- Whether `loopify` rewrites `f`. -/
def applies (f : IR.Func) : Bool :=
  Alloc.eligible f && f.checkStack && !f.params.any f.stackRegs.contains &&
  f.blocks.any fun b => match b.term with
    | .tail g args => g == f.name && args.length == f.params.length
    | _ => false

/-- **`f` with its self tail calls as loops** (see the module docstring). -/
def loopify (f : IR.Func) : IR.Func := Id.run do
  if !applies f then return f
  let some entry := f.blocks.head? | return f
  let mut n := 0
  let mut blocks : Array IR.Block := #[]
  let mut heap := f.heapRegs
  let mut scalar := f.scalarRegs
  for b in f.blocks do
    match b.term with
    | .tail g args =>
      if g == f.name && args.length == f.params.length then
        let (temps, ins, n') := seqMoves (f.params.zip args) (fun k => s!"%loop{k}") n
        n := n'
        for (t, p) in temps do
          if f.heapRegs.contains p then heap := heap ++ [t]
          if f.scalarRegs.contains p then scalar := scalar ++ [t]
        blocks := blocks.push { b with insts := b.insts ++ ins ++ [.comment marker], term := .jmp entry.label }
      else blocks := blocks.push b
    | _ => blocks := blocks.push b
  return { f with blocks := blocks.toList, heapRegs := heap, scalarRegs := scalar }

end Scc.Be.Loop
