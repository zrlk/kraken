import Scc.Be.Alloc

/-!
# Scalar clean-up on the IR (untrusted)

`opt f`, on a function the allocator handles, after inlining and loops (`Scc.Be.EmitX64.passes`):

* **Copy and constant propagation** (`propagate`): available copies `t := s` (a register or an
  immediate), forward over the control flow (intersection at joins), killed by a write of `t`
  or of `s`; a read of `t` where the copy is available reads `s` instead. A register is replaced
  only by one of the same kind (both references, or both untagged scalars; never a stack
  address), and an immediate only replaces an untagged scalar, so every reference the GC
  tables must see stays in a reference register (a frame slot). Address bases stay registers.
* **Folding** (`fold`): operations on immediates (`add`, `sub`, `and`, `or`, `xor`, `mul`,
  shifts, `ext`, `setc`; wrapping, shift amounts mod 64, as the IR says), `mul` by a power of
  two as `shl`, and a `br` on immediates as a `jmp`.
* **Dead code** (`dce`): pure instructions (no memory access, no abort edge, no call) whose
  results are dead.
* **Blocks** (`simplifyCfg`): unreachable blocks dropped; a block that ends in `jmp l` merged with
  `l` when it is `l`'s only predecessor and `l` is not the entry block.
-/

namespace Scc.Be.Opt

open Scc.IR

/-- The kind of a register for propagation: 0 untagged scalar, 1 reference, 2 stack address. -/
def kind (f : IR.Func) (r : IR.Reg) : Nat :=
  if f.stackRegs.contains r then 2 else if f.heapRegs.contains r then 1 else 0

abbrev Copies := List (IR.Reg × IR.Operand)

/-- Whether the copy `t := s` may replace reads of `t` by `s` (see the module docstring). -/
def okCopy (f : IR.Func) (t : IR.Reg) (s : IR.Operand) : Bool :=
  match s with
  | .imm _ => kind f t == 0
  | .reg r => r != t && kind f t == kind f r && kind f t != 2

def subOp (cs : Copies) : IR.Operand → IR.Operand
  | .reg r => match cs.find? (·.1 == r) with
    | some (_, s) => s
    | none => .reg r
  | o => o

/-- An address base, replaced only by a register. -/
def subBase (cs : Copies) (r : IR.Reg) : IR.Reg :=
  match subOp cs (.reg r) with
  | .reg r' => r'
  | .imm _ => r

def subAddr (cs : Copies) (a : IR.Addr) : IR.Addr := { a with base := subBase cs a.base }

/-- An instruction with its reads replaced through the available copies. -/
def subInst (cs : Copies) : IR.Inst → IR.Inst
  | .mov d s => .mov d (subOp cs s)
  | .bin op d a b => .bin op d (subOp cs a) (subOp cs b)
  | .un op d a => .un op d (subOp cs a)
  | .ext s w d a => .ext s w d (subOp cs a)
  | .setc c d a b => .setc c d (subOp cs a) (subOp cs b)
  | .select c d a b t e => .select c d (subOp cs a) (subOp cs b) (subOp cs t) (subOp cs e)
  | .addChk d a b => .addChk d (subOp cs a) (subOp cs b)
  | .subSat d a b => .subSat d (subOp cs a) (subOp cs b)
  | .load o w d a => .load o w d (subAddr cs a)
  | .store o w a v => .store o w (subAddr cs a) (subOp cs v)
  | .rmw op d a v => .rmw op d (subAddr cs a) (subOp cs v)
  | .call ds g args => .call ds g (args.map (subOp cs))
  | i => i

def subTerm (cs : Copies) : IR.Term → IR.Term
  | .ret vs => .ret (vs.map (subOp cs))
  | .br c a b t e => .br c (subOp cs a) (subOp cs b) t e
  | .tail g args => .tail g (args.map (subOp cs))
  | t => t

/-- The copies after instruction `i` (already rewritten), given those before it. -/
def stepCopies (f : IR.Func) (cs : Copies) (i : IR.Inst) : Copies :=
  let ds := StackMap.instDefs i
  let cs := cs.filter fun (t, s) => !ds.contains t && !(match s with | .reg r => ds.contains r | _ => false)
  match i with
  | .mov d s => if okCopy f d s then (d, s) :: cs else cs
  | _ => cs

def inter (a b : Copies) : Copies := a.filter fun (t, s) => b.any fun (t', s') => t == t' && s == s'

def blockCopies (f : IR.Func) (b : IR.Block) (cs : Copies) : Copies :=
  b.insts.foldl (fun cs i => stepCopies f cs (subInst cs i)) cs

/-- **Copy and constant propagation** (see the module docstring). -/
def propagate (f : IR.Func) : IR.Func := Id.run do
  let some entry := f.blocks.head? | return f
  -- `none` = not reached yet (the top element)
  let mut ins : Std.HashMap IR.Label Copies := ({} : Std.HashMap IR.Label Copies).insert entry.label []
  for _ in [0:4 * f.blocks.length + 4] do
    let mut changed := false
    for b in f.blocks do
      match ins.get? b.label with
      | none => pure ()
      | some cin =>
        let out := blockCopies f b cin
        for l in StackMap.termSuccs b.term do
          let new := match ins.get? l with
            | none => out
            | some old => inter old out
          if l == entry.label then continue
          if (ins.get? l).map (·.length) != some new.length then
            ins := ins.insert l new
            changed := true
    if !changed then break
  let blocks := f.blocks.map fun b =>
    let cin := (ins.get? b.label).getD []
    let (cs, is) := b.insts.foldl (fun (cs, acc) i =>
      let i' := subInst cs i
      (stepCopies f cs i', acc.push i')) (cin, (#[] : Array IR.Inst))
    { b with insts := is.toList, term := subTerm cs b.term }
  return { f with blocks }

/-- `2^k = v`, if any. -/
def log2? (v : UInt64) : Option Nat :=
  (List.range 64).find? fun k => v == (1 : UInt64) <<< k.toUInt64

def evalCond (c : Cond) (a b : UInt64) : Bool :=
  match c with
  | .eq => a == b | .ne => a != b
  | .ult => a < b | .ule => a ≤ b | .ugt => a > b | .uge => a ≥ b
  | .slt => a.toInt64 < b.toInt64 | .sle => a.toInt64 ≤ b.toInt64
  | .sgt => a.toInt64 > b.toInt64 | .sge => a.toInt64 ≥ b.toInt64

def extImm (sg : Bool) (w : IR.Width) (v : UInt64) : UInt64 :=
  match sg, w with
  | _, .w64 => v
  | false, .w32 => v.toUInt32.toUInt64
  | false, .w16 => v.toUInt16.toUInt64
  | false, .w8 => v.toUInt8.toUInt64
  | true, .w32 => v.toUInt32.toInt32.toInt64.toUInt64
  | true, .w16 => v.toUInt16.toInt16.toInt64.toUInt64
  | true, .w8 => v.toUInt8.toInt8.toInt64.toUInt64

/-- An instruction folded (see the module docstring). -/
def foldInst : IR.Inst → IR.Inst
  | .bin op d (.imm a) (.imm b) =>
    let s := b % 64
    match op with
    | .add => .mov d (.imm (a + b)) | .sub => .mov d (.imm (a - b))
    | .and => .mov d (.imm (a &&& b)) | .or => .mov d (.imm (a ||| b))
    | .xor => .mov d (.imm (a ^^^ b)) | .mul => .mov d (.imm (a * b))
    | .shl => .mov d (.imm (a <<< s)) | .lshr => .mov d (.imm (a >>> s))
    | .ashr => .mov d (.imm (a.toInt64 >>> s.toInt64).toUInt64)
    | _ => .bin op d (.imm a) (.imm b)
  | .bin .mul d a (.imm b) => match log2? b with
    | some k => .bin .shl d a (.imm k.toUInt64)
    | none => .bin .mul d a (.imm b)
  | .bin .mul d (.imm a) b => match log2? a with
    | some k => .bin .shl d b (.imm k.toUInt64)
    | none => .bin .mul d (.imm a) b
  | .ext sg w d (.imm v) => .mov d (.imm (extImm sg w v))
  | .setc c d (.imm a) (.imm b) => .mov d (.imm (if evalCond c a b then 1 else 0))
  | i => i

def foldTerm : IR.Term → IR.Term
  | .br c (.imm a) (.imm b) t e => .jmp (if evalCond c a b then t else e)
  | t => t

def fold (f : IR.Func) : IR.Func :=
  { f with blocks := f.blocks.map fun b => { b with insts := b.insts.map foldInst, term := foldTerm b.term } }

/-- Whether an instruction may be dropped when its results are dead. -/
def pure? : IR.Inst → Bool
  | .mov .. | .bin .. | .un .. | .ext .. | .setc .. | .select .. | .subSat .. | .la .. | .getTp .. => true
  | _ => false

/-- **Dead code** (see the module docstring), one round. -/
def dce (f : IR.Func) : IR.Func := Id.run do
  let outs := Alloc.liveOut f
  let blocks := f.blocks.map fun b =>
    let live0 : Alloc.RSet := (StackMap.termUses b.term).foldl (fun s r => s.insert r)
      ((outs.get? b.label).getD {})
    let (_, kept) := b.insts.foldr (fun i (live, acc) =>
      if pure? i && (StackMap.instDefs i).all (!live.contains ·) then (live, acc)
      else (Alloc.before i live, i :: acc)) (live0, [])
    { b with insts := kept }
  return { f with blocks }

/-- **Blocks** (see the module docstring). -/
def simplifyCfg (f : IR.Func) : IR.Func := Id.run do
  let some entry := f.blocks.head? | return f
  -- reachable blocks
  let mut seen : Std.HashSet IR.Label := ({} : Std.HashSet IR.Label).insert entry.label
  let mut work := [entry.label]
  for _ in [0:f.blocks.length + 1] do
    match work with
    | [] => break
    | _ =>
      let mut next := []
      for l in work do
        if let some b := f.blocks.find? (·.label == l) then
          for s in StackMap.termSuccs b.term do
            if !seen.contains s then
              seen := seen.insert s
              next := s :: next
      work := next
  let mut bs := f.blocks.filter (seen.contains ·.label)
  -- merges
  for _ in [0:bs.length] do
    let preds (l : IR.Label) : Nat := bs.foldl (fun n b => n + ((StackMap.termSuccs b.term).filter (· == l)).length) 0
    match bs.find? (fun b => match b.term with
        | .jmp l => l != entry.label && l != b.label && preds l == 1
        | _ => false) with
    | some b =>
      match b.term with
      | .jmp l =>
        match bs.find? (·.label == l) with
        | some c =>
          bs := (bs.filter (·.label != l)).map fun x =>
            if x.label == b.label then { x with insts := x.insts ++ c.insts, term := c.term } else x
        | none => break
      | _ => break
    | none => break
  return { f with blocks := bs }

/-- The comment `opt` leaves at the start of a function it changed. -/
def marker : String := "scc-be-x64: cleaned up"

/-- **The clean-up** of `f` (see the module docstring); the identity on functions the allocator
does not handle. -/
def opt (f : IR.Func) : IR.Func :=
  if !Alloc.eligible f then f else
  let g := simplifyCfg (fold (propagate f))
  let g := simplifyCfg (fold (propagate g))
  let g := dce (dce g)
  if g == f then f else
  -- the stack-map comparison of `tools/be_maps.py` skips functions with this comment
  match g.blocks with
  | b :: bs => { g with blocks := { b with insts := .comment marker :: b.insts } :: bs }
  | [] => g

end Scc.Be.Opt
