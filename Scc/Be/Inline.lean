import Scc.Be.Alloc

/-!
# Inlining of small leaf functions (IR to IR, untrusted)

`inline p`: every `call ds g args` in a function the allocator handles, where `g` is a small
leaf (`inlinable`), is replaced by `g`'s body: the caller's block is split at the call, the
arguments are assigned to `g`'s parameters (renamed), control jumps to `g`'s entry block, and
each `ret vs` of `g` assigns `vs` to `ds` and jumps to the continuation (the rest of the
caller's block). `g`'s registers and labels are renamed apart per call site (`il<n>.<name>`),
and its register lists (references, stack addresses, scalars) join the caller's, so its
references stay in frame slots and the GC tables see them as the caller's. Bounds checks and
checked arithmetic are `g`'s instructions, copied exactly; an overflow branches to the caller's
abort stub.

A callee is inlinable (`inlinable`) when the allocator handles it (no runtime routine, `clone`,
`syscall`, `site`, `slotAddr`, device or cell registers), it has a stack check (not
restricted), it makes no call and no tail call (a leaf, so no recursion), it has no
stack-address register, and it has at most `maxInsts` instructions. Callers: functions the
allocator handles, with a stack check.
-/

namespace Scc.Be.Inline

open Scc.IR

/-- The size limit of an inlined callee, in instructions (terminators included). -/
def maxInsts : Nat := 40

/-- The comment at each inlined call site (`tools/be_maps.py` skips functions with it: their
maps differ from `scc`'s by the inlined calls and renumbered slots). -/
def marker : String := "scc-be-x64: inlined"

def size (f : IR.Func) : Nat := f.blocks.foldl (fun n b => n + b.insts.length + 1) 0

/-- Whether calls of `g` are inlined (see the module docstring). -/
def inlinable (g : IR.Func) : Bool :=
  Alloc.eligible g && g.checkStack && g.stackRegs.isEmpty && size g ≤ maxInsts &&
  !g.blocks.isEmpty &&
  g.blocks.all fun b =>
    b.insts.all (fun | .call .. => false | _ => true) &&
    (match b.term with | .ret _ | .jmp _ | .br .. | .unreachable => true | _ => false)

def renOp (rn : IR.Reg → IR.Reg) : IR.Operand → IR.Operand
  | .reg r => .reg (rn r)
  | .imm v => .imm v

def renAddr (rn : IR.Reg → IR.Reg) (a : IR.Addr) : IR.Addr := { a with base := rn a.base }

/-- An instruction with its registers renamed (only the forms `inlinable` admits). -/
def renInst (rn : IR.Reg → IR.Reg) : IR.Inst → IR.Inst
  | .mov d s => .mov (rn d) (renOp rn s)
  | .bin op d a b => .bin op (rn d) (renOp rn a) (renOp rn b)
  | .un op d a => .un op (rn d) (renOp rn a)
  | .ext s w d a => .ext s w (rn d) (renOp rn a)
  | .setc c d a b => .setc c (rn d) (renOp rn a) (renOp rn b)
  | .select c d a b t f => .select c (rn d) (renOp rn a) (renOp rn b) (renOp rn t) (renOp rn f)
  | .addChk d a b => .addChk (rn d) (renOp rn a) (renOp rn b)
  | .subSat d a b => .subSat (rn d) (renOp rn a) (renOp rn b)
  | .la d s => .la (rn d) s
  | .getTp d => .getTp (rn d)
  | .load o w d a => .load o w (rn d) (renAddr rn a)
  | .store o w a v => .store o w (renAddr rn a) (renOp rn v)
  | .rmw op d a v => .rmw op (rn d) (renAddr rn a) (renOp rn v)
  | .cas d a e n => .cas (rn d) (renAddr rn a) (renOp rn e) (renOp rn n)
  | .fence f => .fence f
  | .call ds f args => .call (ds.map rn) f (args.map (renOp rn))
  | .syscall d nr args l => .syscall (rn d) nr (args.map (renOp rn)) l
  | .clone d s t e a => .clone (rn d) (renOp rn s) (renOp rn t) e (renOp rn a)
  | .slotAddr d s => .slotAddr (rn d) (rn s)
  | .site s args => .site s (args.map (renOp rn))
  | .comment s => .comment s

/-- The body of `g` inlined at call site `n`: the renamed blocks, each `ret vs` assigning `vs`
to `ds` and jumping to `k`. -/
def body (g : IR.Func) (n : Nat) (ds : List IR.Reg) (k : IR.Label) : List IR.Block :=
  let rn (r : IR.Reg) : IR.Reg := s!"il{n}.{r}"
  let rl (l : IR.Label) : IR.Label := s!"il{n}.{l}"
  g.blocks.map fun b =>
    let ins := b.insts.map (renInst rn)
    match b.term with
    | .ret vs =>
      -- `ds` are the caller's, `vs` the callee's (renamed): no overlap, so in order
      { label := rl b.label, insts := ins ++ (ds.zip vs).map (fun (d, v) => .mov d (renOp rn v)),
        term := .jmp k }
    | .jmp l => { label := rl b.label, insts := ins, term := .jmp (rl l) }
    | .br c x y t f => { label := rl b.label, insts := ins,
                         term := .br c (renOp rn x) (renOp rn y) (rl t) (rl f) }
    | t => { label := rl b.label, insts := ins, term := t }

/-- Whether a call `call ds g args` of the inlinable `gf` is inlined. -/
def takes (gf : IR.Func) (ds : List IR.Reg) (args : List IR.Operand) : Bool :=
  gf.params.length == args.length && ds.length ≤ 6 &&
    gf.blocks.all (fun b => match b.term with | .ret vs => ds.length ≤ vs.length | _ => true)

/-- The call sites `inlineFunc gs f` inlines, in its numbering order (site `n` renames to
`il<n>.…`): the label of the block of `f` the call is in, the call's index among that block's
instructions, and the callee. -/
def sitesFunc (gs : List IR.Func) (f : IR.Func) : List (IR.Label × Nat × IR.Sym) :=
  if !(Alloc.eligible f && f.checkStack) then [] else
  f.blocks.flatMap fun b => b.insts.zipIdx.filterMap fun (i, k) =>
    match i with
    | .call ds g args => match gs.find? (·.name == g) with
      | some gf => if takes gf ds args && !gf.blocks.isEmpty then some (b.label, k, g) else none
      | none => none
    | _ => none

/-- The call sites of `f` that `inline p` inlines (`sitesFunc`). -/
def sites (p : IR.Program) (f : IR.Func) : List (IR.Label × Nat × IR.Sym) :=
  sitesFunc (p.funcs.filter inlinable) f

/-- `f` with its calls of the functions `gs` inlined (see the module docstring); `n` numbers
the call sites. -/
def inlineFunc (gs : List IR.Func) (f : IR.Func) : IR.Func := Id.run do
  if !(Alloc.eligible f && f.checkStack) then return f
  let mut n := 0
  let mut out : Array IR.Block := #[]
  let mut heap := f.heapRegs
  let mut scalar := f.scalarRegs
  for b in f.blocks do
    -- split `b` at each inlinable call
    let mut label := b.label
    let mut cur : Array IR.Inst := #[]
    for i in b.insts do
      match i with
      | .call ds g args =>
        match gs.find? (·.name == g) with
        | some gf =>
          if takes gf ds args then
            let rn (r : IR.Reg) : IR.Reg := s!"il{n}.{r}"
            let some ge := gf.blocks.head? | cur := cur.push i
            let k := s!"il{n}.k"
            let assigns := (gf.params.zip args).map fun (p, a) => IR.Inst.mov (rn p) a
            out := out.push { label, insts := (cur.push (.comment s!"{marker} {g}") ++ assigns.toArray).toList,
                              term := .jmp (s!"il{n}.{ge.label}") }
            out := out ++ (body gf n ds k).toArray
            heap := heap ++ gf.heapRegs.map rn
            scalar := scalar ++ gf.scalarRegs.map rn
            label := k
            cur := #[]
            n := n + 1
          else cur := cur.push i
        | none => cur := cur.push i
      | _ => cur := cur.push i
    out := out.push { label, insts := cur.toList, term := b.term }
  return { f with blocks := out.toList, heapRegs := heap, scalarRegs := scalar }

/-- **The program with its small leaf functions inlined** (see the module docstring). The
callees stay in the program (they may still be called from elsewhere). -/
def inline (p : IR.Program) : IR.Program :=
  let gs := p.funcs.filter inlinable
  if gs.isEmpty then p else { p with funcs := p.funcs.map (inlineFunc gs) }

end Scc.Be.Inline
