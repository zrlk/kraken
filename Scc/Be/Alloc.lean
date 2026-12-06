import Scc.IR.StackMap
import Scc.Emit.X64Func
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Register allocation for the quality back end (x86-64)

Whole-function allocation of an IR function's scalar registers to machine registers:
liveness on the IR (`liveOut`, per block, then per instruction), an interference graph
(`build`), and greedy colouring in order of use counts with move hints (`colour`).

**What is allocated** (`candidates`): the IR registers that are not references or stack
addresses (`Func.heapRegs`, `Func.stackRegs`), not device or cell registers, not address-taken
(`Inst.slotAddr`) and not `spawnReg`s. The others keep their frame slot (`Scc.Emit.X64.frameOf`)
for the whole function, so the GC tables (which see only frame slots) keep their meaning.

**Machine registers.** `%rax`, `%rcx`, `%rdx` are the emitter's scratch registers and are never
allocated. The caller-saved pool is `%rsi`, `%rdi`, `%r8`–`%r11` (`callerPool`); a value live
across a call (other than the call's results) gets a callee-saved register (`calleePool`: `%rbx`,
`%r12`–`%r15`) or its slot, and its slot only when the callee may clobber the callee-saved
registers (`clobberers`: functions that `clone`, transitively through calls and tail calls, and
symbols that are no function of the program nor a raw unit's kernel routine). Untrusted: the
emitted code is tested, and later checked by the refusal checker.

**References in registers** (`refs`, `--be-level 5`): the heap references (`Func.heapRegs`) are
candidates too, but only for the callee-saved pool, whether or not they are live across a call,
and never across a call of a clobberer. A callee-saved register is a root location the GC tables
can name at every safe point (format version 2: at a call, through the callee's save words), while
a caller-saved one would be a root only at the thread's own pc (a later stage). Stack addresses
stay in their slots (the stack move rewrites only listed slots and frame records).
-/

namespace Scc.Be.Alloc

open Scc.IR

abbrev RSet := Std.HashSet String

/-- The caller-saved registers the allocator hands out. -/
def callerPool : List Reg64 := [.rsi, .rdi, .r8, .r9, .r10, .r11]

/-- The callee-saved registers the allocator hands out (each saved in the prologue of a function
that uses it and restored before its `ret`s and tail calls). -/
def calleePool : List Reg64 := [.rbx, .r12, .r13, .r14, .r15]

/-- The functions of `p` that may change a callee-saved register of their caller: those with a
`clone` (whose parent loads the `spawnReg` registers), and every function that calls or
tail-calls one of them or a symbol that is no function of `p`. The kernel routines of a raw
unit (`IR.Tcb.kabiSlots`) count as functions that keep the callee-saved registers, except the
thread start `IR.Tcb.spawnSym`, the raw twin of `clone`: so a raw unit's allocation is the Linux
one. The platform specification does not state this yet; the source is the runtime's convention
(runtime/efi/stub/runtime.asm, lines 10-13 of its header: a routine a raw unit calls through an
`SccKabi` slot uses System V, `%rbx`, `%rbp`, `%rsp`, `%r12`-`%r15` callee-saved). Every slot
entry implements it by saving those registers to the thread's register block and reloading them
before its `ret`: runtime_x64.cc's `KRAKEN_KABI_ENTRY` (lines 374-383 at the GC-verify runtime,
347-356 without it) for every slot but grow, park and unpark included (slots 3 and 4; their
routines are not provided yet and do not return, lines 189 and 191), and runtime.asm's
`SccRtGrow` (lines 105-129: saved at 106-112, reloaded at 122-128) for the grow routine. The
routines that do not return (abort, the exits) need nothing. -/
def clobberers (p : IR.Program) : RSet := Id.run do
  let names : RSet := p.funcs.foldl (fun s f => s.insert f.name)
    (IR.Tcb.kabiSlots.foldl (fun s (g, _) => if g == IR.Tcb.spawnSym then s else s.insert g) {})
  let callees (f : IR.Func) : List Sym := f.blocks.flatMap fun b =>
    (b.insts.filterMap fun | .call _ g _ => some g | _ => none) ++
    (match b.term with | .tail g _ => [g] | _ => [])
  let mut bad : RSet := p.funcs.foldl (fun s f =>
    if f.blocks.any (·.insts.any fun | .clone .. => true | _ => false) then s.insert f.name else s) {}
  for _ in [0:p.funcs.length + 1] do
    let mut changed := false
    for f in p.funcs do
      if !bad.contains f.name && (callees f).any (fun g => bad.contains g || !names.contains g) then
        bad := bad.insert f.name
        changed := true
    if !changed then break
  return bad

/-- Whether the allocator handles function `f` at all: not a runtime routine (`scc_rt_*`, which
stay on the spill-all templates), and no `clone`, `syscall`, `site`, `slotAddr` or `switchTo`,
and no device or cell registers. -/
def eligible (f : IR.Func) : Bool :=
  !f.name.startsWith "scc_rt_" && f.devRegs.isEmpty && f.cellRegs.isEmpty &&
  f.blocks.all fun b =>
    (b.insts.all fun | .clone .. | .syscall .. | .site .. | .slotAddr .. => false | _ => true) &&
    (match b.term with | .switchTo .. => false | _ => true)

/-- The registers of `f` (parameters first, then in order of appearance). -/
def regsOf (f : IR.Func) : List Reg :=
  (f.params ++ f.blocks.flatMap fun b => b.insts.flatMap Scc.Emit.X64.instRegs ++
    Scc.Emit.X64.termRegs b.term).eraseDups

/-- The registers the allocator may put in machine registers (see the module docstring); with
`refs`, the heap references too. -/
def candidates (f : IR.Func) (refs : Bool := false) : RSet := Id.run do
  let taken := StackMap.addressTaken f
  let mut s : RSet := {}
  for r in regsOf f do
    if !((!refs && f.heapRegs.contains r) || f.stackRegs.contains r || f.devRegs.contains r ||
        f.cellRegs.contains r || taken.contains r || spawnRegs.contains r) then
      s := s.insert r
  return s

def uses (i : IR.Inst) : List Reg := StackMap.instUses i
def defs (i : IR.Inst) : List Reg := StackMap.instDefs i

/-- The live set before `i` given the one after it. -/
def before (i : IR.Inst) (after : RSet) : RSet :=
  (uses i).foldl (fun s r => s.insert r) ((defs i).foldl (fun s r => s.erase r) after)

/-- The live set at the start of block `b` given the one at its end. -/
def blockIn (b : IR.Block) (out : RSet) : RSet :=
  b.insts.foldr before ((StackMap.termUses b.term).foldl (fun s r => s.insert r) out)

/-- The live-out sets of the blocks of `f` (by label), iterated to the fixpoint. -/
def liveOut (f : IR.Func) : Std.HashMap IR.Label RSet := Id.run do
  let mut ins : Std.HashMap IR.Label RSet := {}
  let mut outs : Std.HashMap IR.Label RSet := {}
  let bs := f.blocks.reverse
  -- live sets only grow, bounded by the registers of the function
  for _ in [0:(regsOf f).length * f.blocks.length + 2] do
    let mut changed := false
    for b in bs do
      let out := (StackMap.termSuccs b.term).foldl (fun s l =>
        ((ins.get? l).getD {}).fold (fun s r => s.insert r) s) ({} : RSet)
      let i := blockIn b out
      if i.size != ((ins.get? b.label).getD {}).size || out.size != ((outs.get? b.label).getD {}).size then
        changed := true
      ins := ins.insert b.label i
      outs := outs.insert b.label out
    if !changed then break
  return outs

/-- The interference graph and the facts the colouring needs. -/
structure Graph where
  adj : Std.HashMap Reg RSet := {}
  /-- Live across a call (not its result). -/
  acrossCall : RSet := {}
  /-- Live across a call of a function that may change callee-saved registers. -/
  acrossClobber : RSet := {}
  /-- Weighted occurrence counts. -/
  weight : Std.HashMap Reg Nat := {}
  /-- Move-related pairs, and preferred machine registers. -/
  moves : List (Reg × Reg) := []
  prefs : List (Reg × Reg64) := []

def Graph.edge (g : Graph) (a b : Reg) : Graph :=
  if a == b then g else
  { g with adj := (g.adj.insert a (((g.adj.get? a).getD {}).insert b)).insert b
                    (((g.adj.get? b).getD {}).insert a) }

def Graph.bump (g : Graph) (r : Reg) (n : Nat) : Graph :=
  { g with weight := g.weight.insert r (((g.weight.get? r).getD 0) + n) }

/-- The interference graph of `f`, restricted to the candidates `cs`; `bad` the clobbering
callees. -/
def build (f : IR.Func) (cs : RSet) (bad : RSet) : Graph := Id.run do
  let outs := liveOut f
  let mut g : Graph := {}
  -- the parameters are defined together on entry, with everything live there
  let entryIn := match f.blocks with
    | b :: _ => blockIn b ((outs.get? b.label).getD {})
    | [] => {}
  let ent := (f.params ++ entryIn.toList).eraseDups.filter cs.contains
  for a in ent do
    for b in ent do
      g := g.edge a b
  for (p, m) in f.params.zip Scc.Emit.X64.argRegs do
    if cs.contains p then g := { g with prefs := (p, m) :: g.prefs }
  for b in f.blocks do
    let mut live : RSet := (StackMap.termUses b.term).foldl (fun s r => s.insert r)
      ((outs.get? b.label).getD {})
    for r in StackMap.termUses b.term do g := g.bump r 4
    match b.term with
    | .ret vs | .tail _ vs =>
      for (v, m) in vs.zip (match b.term with | .ret _ => Scc.Emit.X64.retRegs | _ => Scc.Emit.X64.argRegs) do
        if let .reg r := v then if cs.contains r then g := { g with prefs := (r, m) :: g.prefs }
    | _ => pure ()
    for i in b.insts.reverse do
      let ds := defs i
      match i with
      | .call ds' callee args =>
        let across := live.toList.filter (!ds'.contains ·)
        for r in across do
          g := { g with acrossCall := g.acrossCall.insert r }
          if bad.contains callee then g := { g with acrossClobber := g.acrossClobber.insert r }
        for (a, m) in args.zip Scc.Emit.X64.argRegs do
          if let .reg r := a then if cs.contains r then g := { g with prefs := (r, m) :: g.prefs }
        for (d, m) in ds'.zip Scc.Emit.X64.retRegs do
          if cs.contains d then g := { g with prefs := (d, m) :: g.prefs }
      | .mov d (.reg s) =>
        if cs.contains d && cs.contains s then g := { g with moves := (d, s) :: g.moves }
      | _ => pure ()
      let src : Option Reg := match i with | .mov _ (.reg s) => some s | _ => none
      for d in ds do
        g := g.bump d 1
        for l in live.toList do
          if some l != src then g := g.edge d l
        for d' in ds do g := g.edge d d'
      for r in uses i do g := g.bump r 1
      live := before i live
  return g

/-- An allocation: the machine register of each allocated IR register (the others stay in
their slots), and the callee-saved registers it uses. -/
structure Result where
  loc : Std.HashMap Reg Reg64 := {}
  callee : List Reg64 := []

/-- Greedy colouring of the candidates `cs` of `f` (see the module docstring) with the callee-saved
registers `callee` (by default `calleePool`); a heap reference gets a callee-saved register or
none. -/
def colour (f : IR.Func) (cs : RSet) (bad : RSet) (callee : List Reg64 := calleePool) :
    Result := Id.run do
  let g := build f cs bad
  let regs := (regsOf f).filter cs.contains
  -- heaviest first; ties in order of appearance
  let order := (regs.zipIdx.toArray.qsort fun (a, i) (b, j) =>
    let wa := (g.weight.get? a).getD 0
    let wb := (g.weight.get? b).getD 0
    wa > wb || (wa == wb && i < j)).toList.map (·.1)
  let mut loc : Std.HashMap Reg Reg64 := {}
  for r in order do
    if g.acrossClobber.contains r then continue
    let nb := (g.adj.get? r).getD {}
    let taken : List Reg64 := nb.toList.filterMap (loc.get? ·)
    let pool := if g.acrossCall.contains r || f.heapRegs.contains r then callee
      else callerPool ++ callee
    let free := pool.filter (!taken.contains ·)
    -- hints: the register of a move partner, then a calling-convention register
    let partners := g.moves.filterMap fun (a, b) =>
      if a == r then loc.get? b else if b == r then loc.get? a else none
    let conv := g.prefs.filterMap fun (a, m) => if a == r then some m else none
    let pick := (partners ++ conv).find? free.contains <|> free.head?
    if let some m := pick then loc := loc.insert r m
  let used := calleePool.filter fun m => loc.toList.any (·.2 == m)
  return { loc, callee := used }

end Scc.Be.Alloc
