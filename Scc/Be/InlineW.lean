import Scc.Be.Check

/-!
# Inline-tree witnesses (untrusted, spike)

A back end may inline small leaf functions: its machine function
is then checked against the **unchanged** IR function `f₀` together with the IR bodies of the
callees, entered at the call sites the witness lists (the inline tree; here one level: the
callees are leaves). The checker materialises the substitution itself (`inlineIR`): the
check of the machine code is the ordinary one (`checkFuncE`) against `inlineIR f₀ callees
sites`, so the soundness proof needs one more lemma, proved once: the inlined function
simulates `f₀` with each listed call `ds := g(args)` replaced by `g`'s body with its registers
and labels renamed apart (`il<n>.<name>`), `params := args` on entry, and `ds := vs` then a jump
to the continuation `il<n>.k` at each `ret vs`.

The renaming is the quality back end's (`il<n>.` prefixes; `n` numbers the inlined sites in
code order), so its witness's register and label names are used as they are. `inlineIR`
refuses a site whose callee is not a leaf it can substitute: a call, tail call, system call,
`clone`, `slotAddr`, `site`, or a terminator other than `ret`/`jmp`/`br`/`unreachable`; a
parameter count different from the argument count; a `ret` with fewer values than results.

Semantic notes for the proof: the callee's prologue stack check disappears (an inlined call
cannot exhaust the stack; the source semantics' calls are silent frame operations, and fewer
stack aborts is a refinement); the callee's references join the caller's reference registers,
so a safepoint after the site lists them where live.
-/

namespace Scc.Be

open Scc.IR

/-- An inlined call site: the block of `f₀`, the index of the call among that block's
instructions, and the callee. -/
structure Site where
  label : IR.Label
  idx : Nat
  callee : IR.Sym
  deriving Repr, BEq

namespace InlineW

def renOp (rn : IR.Reg → IR.Reg) : Operand → Operand
  | .reg r => .reg (rn r)
  | .imm v => .imm v

def renAddr (rn : IR.Reg → IR.Reg) (a : Addr) : Addr := { a with base := rn a.base }

/-- An instruction of a substitutable callee, renamed (`none`: not substitutable). -/
def renInst (rn : IR.Reg → IR.Reg) : Inst → Option Inst
  | .mov d s => some (.mov (rn d) (renOp rn s))
  | .bin op d a b => some (.bin op (rn d) (renOp rn a) (renOp rn b))
  | .un op d a => some (.un op (rn d) (renOp rn a))
  | .ext s w d a => some (.ext s w (rn d) (renOp rn a))
  | .setc c d a b => some (.setc c (rn d) (renOp rn a) (renOp rn b))
  | .select c d a b t f => some (.select c (rn d) (renOp rn a) (renOp rn b) (renOp rn t) (renOp rn f))
  | .addChk d a b => some (.addChk (rn d) (renOp rn a) (renOp rn b))
  | .subSat d a b => some (.subSat (rn d) (renOp rn a) (renOp rn b))
  | .la d s => some (.la (rn d) s)
  | .getTp d => some (.getTp (rn d))
  | .load o w d a => some (.load o w (rn d) (renAddr rn a))
  | .store o w a v => some (.store o w (renAddr rn a) (renOp rn v))
  | .rmw op d a v => some (.rmw op (rn d) (renAddr rn a) (renOp rn v))
  | .fence f => some (.fence f)
  | .comment s => some (.comment s)
  | _ => none

def optAll {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (optAll xs).map (x :: ·)

/-- The body of `g` at site `n` (results `ds`, continuation `k`). -/
def body (g : Func) (n : Nat) (ds : List IR.Reg) (k : IR.Label) : Except String (List Block) := do
  let rn (r : IR.Reg) : IR.Reg := s!"il{n}.{r}"
  let rl (l : IR.Label) : IR.Label := s!"il{n}.{l}"
  g.blocks.mapM fun b => do
    let some ins := optAll (b.insts.map (renInst rn))
      | throw s!"{g.name}: not a substitutable leaf"
    match b.term with
    | .ret vs =>
      if vs.length < ds.length then throw s!"{g.name}: fewer results than the call takes"
      pure { label := rl b.label, insts := ins ++ (ds.zip vs).map (fun (d, v) => .mov d (renOp rn v)),
             term := .jmp k }
    | .jmp l => pure { label := rl b.label, insts := ins, term := .jmp (rl l) }
    | .br c x y t f => pure { label := rl b.label, insts := ins,
                              term := .br c (renOp rn x) (renOp rn y) (rl t) (rl f) }
    | .unreachable => pure { label := rl b.label, insts := ins, term := .unreachable }
    | _ => throw s!"{g.name}: a terminator that is not substitutable"

/-- Split block `b` at its listed sites (`sites`: instruction index, callee, site number);
the blocks in order. -/
def splitBlock (callees : List Func) (b : Block) (sites : List (Nat × IR.Sym × Nat)) :
    Except String (List Block) := do
  let mut out : Array Block := #[]
  let mut label := b.label
  let mut cur : Array Inst := #[]
  for (i, j) in b.insts.zipIdx do
    match sites.find? (·.1 == j) with
    | none => cur := cur.push i
    | some (_, g, n) =>
      let .call ds g' args := i | throw s!"site {b.label}:{j} is not a call"
      if g' != g then throw s!"site {b.label}:{j} calls {g'}, not {g}"
      let some gf := callees.find? (·.name == g) | throw s!"no callee {g}"
      if gf.params.length != args.length then throw s!"{g}: argument count"
      let some ge := gf.blocks.head? | throw s!"{g}: no blocks"
      let rn (r : IR.Reg) : IR.Reg := s!"il{n}.{r}"
      let k := s!"il{n}.k"
      let assigns := (gf.params.zip args).map fun (p, a) => Inst.mov (rn p) a
      out := out.push { label, insts := (cur ++ assigns.toArray).toList, term := .jmp s!"il{n}.{ge.label}" }
      out := out ++ (← body gf n ds k).toArray
      label := k
      cur := #[]
  out := out.push { label, insts := cur.toList, term := b.term }
  return out.toList

end InlineW

open InlineW in
/-- `f₀` with the listed call sites replaced by the callees' bodies (see the module docstring).
The sites are numbered in the order given, which must be code order. -/
def inlineIR (f0 : Func) (callees : List Func) (sites : List Site) : Except String Func := do
  let numbered := sites.zipIdx
  -- code order: block order, then instruction index
  let order (s : Site) : Nat × Nat :=
    ((f0.blocks.findIdx? (·.label == s.label)).getD 0, s.idx)
  let ok := (numbered.zip numbered.tail).all fun ((a, _), (b, _)) =>
    let (x, y) := order a; let (u, v) := order b; x < u || (x == u && y < v)
  if !ok then throw "inline sites not in code order"
  let mut blocks : Array Block := #[]
  for b in f0.blocks do
    let here := (numbered.filter (·.1.label == b.label)).map fun (s, n) => (s.idx, s.callee, n)
    blocks := blocks ++ (← splitBlock callees b here).toArray
  let heap := numbered.flatMap fun (s, n) =>
    ((callees.find? (·.name == s.callee)).map (·.heapRegs)).getD [] |>.map fun r => s!"il{n}.{r}"
  return { f0 with blocks := blocks.toList, heapRegs := f0.heapRegs ++ heap }

/-- Check `code` (the machine function) against `f₀` with the callees entered at `sites`. -/
def checkInlE (abortFn : String) (f0 : Func) (callees : List Func) (sites : List Site)
    (code : List Directive) (w : FuncW) : Except String Unit := do
  checkFuncE abortFn (← inlineIR f0 callees sites) code w

end Scc.Be
