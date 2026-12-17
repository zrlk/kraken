import Scc.Lower.SpecX64
import Scc.Be.Alloc
import Scc.Be.Loop
import Scc.Be.Inline
import Scc.Be.Opt
import Scc.Lower.Restricted
import Scc.Be.Check
import Scc.Be.GcTabV2

/-!
# The quality emitter for x86-64

`emitAll granule l`: the emission of a lowered program, with the fields of
`Scc.Lower.X64.Emitted` computed from the items as `Scc.Lower.X64.emitAll` computes them.

Each function the allocator handles (`Scc.Be.Alloc.eligible`) is emitted by `emitFuncA` with the
allocation of `Scc.Be.Alloc.colour`; the others (the runtime, and any function whose allocated
items do not read back as themselves) by the spill-all emitter, `Scc.Emit.X64.emitFuncAt`.

**Frame.** The frame is the spill-all one (`Scc.Emit.X64.frameOf`: same size, same slot offsets,
same outgoing area at its bottom, same prologue, stack check and stubs), so the stack maps, the
GC tables' slot tags and the restricted-function rewrite (`Scc.Lower.X64.Restricted.foldOne`) are
unchanged in meaning. A register in a machine register leaves its slot unused; the callee-saved
registers the function uses are saved in the prologue in such freed slot words of scalar
registers (never at the frame bottom, which callees write when they tail-call with stack
arguments; never in the slot of a reference or stack address), and restored before each `ret`
and tail call.

**Levels** (`--be-level`, `Opts.level`): 0, the spill-all emitter for every function (the output
is `scc`'s); 1, register allocation; 2, also self tail calls as loops (`Scc.Be.Loop`); 3,
also inlining of small leaf functions (`Scc.Be.Inline`) first; 4 (the default), also the
clean-up `Scc.Be.Opt` after them and the selection improvements of the emitter (`AF.sel`:
fall-through instead of a jump to the next block, `sub` into its second operand's register as
`neg; add`); 5, also heap references in callee-saved registers (`Alloc.candidates` with `refs`;
see "References in registers"). The IR passes run on every program, restricted functions
included (`passesR`): restricted functions are unchecked before the passes (so inlining and
loops leave them alone, and only `Scc.Be.Opt` rewrites them), their byte budgets are checked
again on the rewritten IR, and a restricted function over its budget there keeps its body from
before the passes. The driver computes the boundary checks on the IR it emits
(`Scc.Be.DriverX64.emitAllR`); the GC tables, the stack need and every check work on that IR. With
`--granule` (and so `--host raw`) the passes and the allocation run as without it, but the
selection improvements do not (`sel`: no block is entered by fall-through), and the granule pass
and the raw unit's routine table (`Scc.Lower.X64.KabiUnit.unitE`) take the allocated items.

**The refusal checker** (`--be-check`, `Opts.check`; `Scc.Be.checkFuncE`, the back-end checker):
each allocated function's code is checked against the function **before** the IR passes (the
lowering's), with the witness `witness` (the allocation's locations at each block entry, the
save words, the frame, the safepoints). A function that fails is emitted from the lowering's
IR function by the spill-all emitter instead, with a comment `scc-be-x64: unchecked` giving
the reason, and the program is emitted again with those functions replaced (`itemsMaps`);
every allocated function of that second emission must pass again. So with `--be-check` every
function is either checked or spill-all. Inlined and cleaned-up functions (levels 3 and 4)
do not match the lowering's blocks, so they fall back; loops are checked by the checker's
self-tail rule.

**References in registers** (level 5). A reference in a machine register (always a callee-saved
one) leaves its slot unwritten, so a call's safepoint lists the slots of the references that stay
in slots only (`AF.safepoint`), and the witness lists the registers (`regRoots`), which the
checker's register-root rules check (W-R1, W-R2, W-R4). The GC tables `Scc.Cert.MapsX64`
computes from the text are slot-only, so they miss these roots; at level 5 the driver writes the
version 2 tables instead (`GcTabV2`), from the record `emitFuncA` keeps of every label it emits.

**Calls.** Arguments, results, parameters and return values move as parallel moves
(`pmove`): the result registers stay live after a call's return label until moved, and the
argument registers on entry until the parameters are in place. Untrusted.
-/

namespace Scc.Be.EmitX64

open Scc.IR
open Scc.Emit.X64
open Scc.Lower.X64 (Emitted tablesOf tblOf textDirectives)

/-- An allocated function's emission context: the spill-all frame, the machine register of each
allocated IR register, and the save words of the callee-saved registers it uses. -/
structure AF where
  fr : Frame
  loc : Std.HashMap IR.Reg Reg64
  saves : List (Reg64 × Int)
  /-- The selection improvements of level 4 (see "Levels"). -/
  sel : Bool := false

/-- Whether an immediate is a sign-extended 32-bit value. -/
def fits32 (v : UInt64) : Bool :=
  let i := v.toInt64.toInt
  decide (i ≥ -2 ^ 31) && decide (i < 2 ^ 31)

/-- The machine register of an operand, if it is an allocated register. -/
def AF.regOf (a : AF) : IR.Operand → Option Reg64
  | .reg x => a.loc.get? x
  | .imm _ => none

/-- Whether operand `o` is in machine register `m`. -/
def AF.isIn (a : AF) (o : IR.Operand) (m : Reg64) : Bool := a.regOf o == some m

/-- Operand `o` into machine register `m`. -/
def AF.ldTo (a : AF) (o : IR.Operand) (m : Reg64) : E Unit :=
  match a.regOf o with
  | some r => if r == m then pure () else movRR m r
  | none => ld a.fr o m

/-- Operand `o` as a register, loaded into `scratch` unless it is in one. -/
def AF.reg (a : AF) (o : IR.Operand) (scratch : Reg64) : E Reg64 :=
  match a.regOf o with
  | some r => pure r
  | none => do ld a.fr o scratch; pure scratch

/-- Operand `o` as an instruction source: an allocated register, a sign-extended 32-bit
immediate, or loaded into `scratch`. -/
def AF.src (a : AF) (o : IR.Operand) (scratch : Reg64) : E (_root_.Operand .W64) :=
  match o with
  | .imm v => if fits32 v then pure (oi v.toInt64.toInt) else do ld a.fr o scratch; pure (or_ scratch)
  | .reg _ => do pure (or_ (← a.reg o scratch))

/-- The machine register an instruction computes `d` in: its own, or `%rax`. -/
def AF.tgt (a : AF) (d : IR.Reg) : Reg64 := (a.loc.get? d).getD .rax

/-- After computing `d` in `t` (`AF.tgt`): store it to its slot unless it is allocated. -/
def AF.fin (a : AF) (d : IR.Reg) (t : Reg64) : E Unit :=
  if a.loc.contains d then pure () else st a.fr t d

/-- A source of a parallel move. -/
inductive Src
  | reg (m : Reg64)
  | slot (r : IR.Reg)
  | imm (v : UInt64)
  | mem (x : AddrExpr)

/-- The temporaries a parallel move may use, first unmentioned one first: caller-saved
registers, free wherever `pmove` runs (see `pmove`). -/
def tmpCands : List Reg64 := [.rax, .rcx, .rdx, .r11, .r10, .r9, .r8, .rdi, .rsi]

/-- **The parallel move** of `ms` (destination register, source): register-to-register moves
in an order that reads every source before it is overwritten, a cycle broken through a
temporary register mentioned by no move, then the loads from slots, memory and immediates.
Where it runs (parameters, call arguments, call results, return values, tail-call arguments)
every caller-saved register no move mentions is dead. -/
def pmove (fr : Frame) (ms : List (Reg64 × Src)) : E Unit := do
  let mut rr : List (Reg64 × Reg64) := ms.filterMap fun
    | (d, .reg s) => if d == s then none else some (d, s)
    | _ => none
  let mentioned : List Reg64 := ms.flatMap fun
    | (d, .reg s) => [d, s]
    | (d, _) => [d]
  let tmp := (tmpCands.find? (!mentioned.contains ·)).getD .rax
  for _ in [0:2 * rr.length + 2] do
    if rr.isEmpty then break
    match rr.find? (fun (d, _) => !rr.any (·.2 == d)) with
    | some (d, s) =>
      movRR d s
      rr := rr.filter (· != (d, s))
    | none =>
      -- every pending destination is a pending source: a cycle
      match rr.head? with
      | some (d, s) =>
        movRR tmp d
        rr := (rr.filter (· != (d, s))).map fun (d', s') => (d', if s' == d then tmp else s')
        movRR d s
      | none => pure ()
  if !rr.isEmpty then throw s!"{fr.fn}: parallel move did not terminate"
  for (d, s) in ms do
    match s with
    | .reg _ => pure ()
    | .slot r => ld fr (.reg r) d
    | .imm v => ld fr (.imm v) d
    | .mem x => ins (i64 (.mov (xr d) (om x)))

/-- The source of operand `o` in a parallel move. -/
def AF.srcOf (a : AF) (o : IR.Operand) : Src :=
  match o with
  | .imm v => .imm v
  | .reg x => match a.loc.get? x with
    | some m => .reg m
    | none => .slot x

/-- Move the operands `vs` into the machine registers `regs` (a parallel move). -/
def AF.moveIn (a : AF) (regs : List Reg64) (vs : List IR.Operand) : E Unit :=
  pmove a.fr ((regs.zip vs).map fun (m, v) => (m, a.srcOf v))

/-- `cmp b, a` for an IR comparison of `a` with `b` (flags of `a - b`). -/
def AF.cmp (a : AF) (x y : IR.Operand) : E Unit := do
  let rx ← a.reg x .rax
  let sy ← a.src y .rcx
  ins (i64 (.cmp (xr rx) sy))

/-- Store machine register `m` at `addr` with width `w`. -/
def storeW (w : IR.Width) (m : AddrExpr) (r : Reg64) : E Unit :=
  match w with
  | .w64 => ins (i64 (.mov (xm m) (or_ r)))
  | .w32 => ins (i32 (.mov (xm m) (or_ r)))
  | .w16 => ins (i16 (.mov (xm m) (or_ r)))
  | .w8 => ins (i8 (.mov (xm m) (or_ r)))

/-- The address `a` with its base in a machine register (loaded into `%rcx` from its slot). -/
def AF.addr (a : AF) (x : IR.Addr) : E AddrExpr := do
  let b ← a.reg (.reg x.base) .rcx
  pure (mem b x.disp)

/-- The restores of the callee-saved registers. -/
def AF.restore (a : AF) : E Unit := do
  for (m, off) in a.saves do ins (i64 (.mov (xr m) (om (mem .rbp off))))

/-- The safepoint after a call (`Scc.Emit.X64.safepoint`), listing only the slots of registers
that are not in machine registers (a reference in a register leaves its slot unwritten; the
witness lists the register, `regRoots`). -/
def AF.safepoint (a : AF) (sm : Option StackMap.Entry) : E Unit :=
  Scc.Emit.X64.safepoint a.fr (sm.map fun e =>
    { stack := e.stack.filter (!a.loc.contains ·), heap := e.heap.filter (!a.loc.contains ·) })

/-- A binary operation `t := t op s` of the commutative or two-address kind. -/
def binIns (op : BinOp) (t : Reg64) (s : _root_.Operand .W64) : E Unit :=
  match op with
  | .add => ins (i64 (.add (xr t) s))
  | .sub => ins (i64 (.sub (xr t) s))
  | .and => ins (i64 (.and (xr t) s))
  | .or => ins (i64 (.or (xr t) s))
  | .xor => ins (i64 (.xor (xr t) s))
  | .mul => ins (i64 (.imul none (xr t) s))
  | _ => throw "binIns: not a two-address operation"

def emitInstA (a : AF) (sm : Option StackMap.Entry) : IR.Inst → E Unit
  | .mov d s => do
    let t := a.tgt d
    a.ldTo s t
    a.fin d t
  | .bin op d x y => do
    let t := a.tgt d
    match op with
    | .add | .sub | .and | .or | .xor | .mul =>
      -- `imul` takes no immediate here: a register source
      let srcOf (o : IR.Operand) : E (_root_.Operand .W64) :=
        if op == .mul then do pure (or_ (← a.reg o .rcx)) else a.src o .rcx
      if a.isIn y t && !a.isIn x t then
        if op == .sub then
          if a.sel then
            -- `t := x - t` as `t := -t + x`
            ins (i64 (.neg (xr t)))
            ins (i64 (.add (xr t) (← a.src x .rcx)))
          else
            a.ldTo x .rax
            ins (i64 (.sub (xr .rax) (or_ t)))
            movRR t .rax
        else
          binIns op t (← srcOf x)
      else
        a.ldTo x t
        binIns op t (← srcOf y)
    | .shl | .lshr | .ashr =>
      let sh (c : ShiftCountExpr) : E Unit := match op with
        | .shl => ins (i64 (.shl (xr t) c))
        | .lshr => ins (i64 (.shr (xr t) c))
        | _ => ins (i64 (.sar (xr t) c))
      match y with
      | .imm v => do
        a.ldTo x t
        sh (.imm8 (.int64 (Int64.ofNat (v.toNat % 64))))
      | .reg _ => do
        a.ldTo y .rcx
        a.ldTo x t
        sh .cl
    | .umulh => do
      a.ldTo x .rax
      a.ldTo y .rcx
      ins (i64 (.mul (xr .rcx)))
      movRR t .rdx
    | .udiv | .urem => do
      a.ldTo x .rax
      a.ldTo y .rcx
      let zero ← freshL a.fr.fn
      let done ← freshL a.fr.fn
      ins (i64 (.test (xr .rcx) (or_ .rcx)))
      ins (i64 (.jcc .z zero))
      lbl (← freshL a.fr.fn)
      zero32 .rdx
      ins (i64 (.div (xr .rcx)))
      if op == .urem then movRR .rax .rdx
      jmpTo done
      lbl zero
      if op == .udiv then zero32 .rax
      lbl done
      if t != .rax then movRR t .rax
    | .sdiv | .srem => do
      a.ldTo x .rax
      a.ldTo y .rcx
      let zero ← freshL a.fr.fn
      let m1 ← freshL a.fr.fn
      let done ← freshL a.fr.fn
      ins (i64 (.test (xr .rcx) (or_ .rcx)))
      ins (i64 (.jcc .z zero))
      lbl (← freshL a.fr.fn)
      ins (i64 (.cmp (xr .rcx) (oi (-1))))
      ins (i64 (.jcc .z m1))
      lbl (← freshL a.fr.fn)
      ins (i64 .cqo)
      ins (i64 (.idiv (xr .rcx)))
      if op == .srem then movRR .rax .rdx
      jmpTo done
      lbl m1
      if op == .sdiv then ins (i64 (.neg (xr .rax))) else zero32 .rax
      jmpTo done
      lbl zero
      if op == .sdiv then zero32 .rax
      lbl done
      if t != .rax then movRR t .rax
    a.fin d t
  | .un op d x => do
    let t := a.tgt d
    match op with
    | .not => do a.ldTo x t; ins (i64 (.not (xr t)))
    | .neg => do a.ldTo x t; ins (i64 (.neg (xr t)))
    | .ctz => do let s ← a.reg x .rax; ins (i64 (.tzcnt (lw t .W64) (xr s)))
    | .popcnt => do let s ← a.reg x .rax; ins (i64 (.popcnt (lw t .W64) (xr s)))
    a.fin d t
  | .ext sg w d x => do
    let t := a.tgt d
    match sg, w with
    | _, .w64 => a.ldTo x t
    | _, _ => do
      let s ← a.reg x .rax
      match sg, w with
      | true, .w8 => ins (i64 (.movsx (xr t) (xr (w := .W8) s)))
      | true, .w16 => ins (i64 (.movsx (xr t) (xr (w := .W16) s)))
      | true, .w32 => ins (i64 (.movsx (xr t) (xr (w := .W32) s)))
      | false, .w8 => ins (i32 (.movzx (xr t) (xr (w := .W8) s)))
      | false, .w16 => ins (i32 (.movzx (xr t) (xr (w := .W16) s)))
      | _, _ => ins (i32 (.mov (xr t) (or_ s)))
    a.fin d t
  | .setc c d x y => do
    let t := a.tgt d
    a.cmp x y
    ins (i8 (.setcc (cc c) (xr t)))
    ins (i32 (.movzx (xr t) (xr (w := .W8) t)))
    a.fin d t
  | .select c d x y tv fv => do
    let t := a.tgt d
    a.cmp x y
    -- `mov` keeps the flags
    let rt ← a.reg tv .rdx
    a.ldTo fv .rax
    ins (i64 (.cmovcc (cc c) rax64 (xr rt)))
    if t != .rax then movRR t .rax
    a.fin d t
  | .addChk d x y => do
    let t := a.tgt d
    if a.isIn y t && !a.isIn x t then
      ins (i64 (.add (xr t) (← a.src x .rcx)))
    else
      a.ldTo x t
      ins (i64 (.add (xr t) (← a.src y .rcx)))
    ins (i64 (.jcc .c (labelOf a.fr.fn "ovf")))
    -- The fall-through starts a block of the GC tables: its own label.
    lbl (← freshL a.fr.fn)
    a.fin d t
  | .subSat d x y => do
    let t := a.tgt d
    a.ldTo x .rax
    ins (i64 (.sub (xr .rax) (← a.src y .rcx)))
    movl .rdx 0
    ins (i64 (.cmovcc .c rax64 (xr .rdx)))
    if t != .rax then movRR t .rax
    a.fin d t
  | .la d s => do
    let t := a.tgt d
    ins (i64 (.lea (lw t .W64) (ripSym s)))
    a.fin d t
  | .getTp d => do
    let t := a.tgt d
    movFs t Tcb.self
    a.fin d t
  | .load _ w d x => do
    let t := a.tgt d
    let m ← a.addr x
    let dev := a.fr.devRegs.contains x.base
    match w with
    | .w64 => loadIns dev (i64 (.mov (xr t) (om m)))
    | .w32 => loadIns dev (i32 (.mov (xr t) (om m)))
    | .w16 => do
      loadIns dev (i16 (.mov (xr t) (om m)))
      ins (i32 (.movzx (xr t) (xr (w := .W16) t)))
    | .w8 => do
      loadIns dev (i8 (.mov (xr t) (om m)))
      ins (i32 (.movzx (xr t) (xr (w := .W8) t)))
    a.fin d t
  | .store _ w x v => do
    let m ← a.addr x
    let r ← a.reg v .rax
    storeW w m r
  | .rmw op d x v => do
    let t := a.tgt d
    let m ← a.addr x
    a.ldTo v .rax
    match op with
    | .xchg => ins (i64 (.xchg rax64 (xm m)))
    | .add => ins (i64 (.xadd true (xm m) rax64))
    if t != .rax then movRR t .rax
    a.fin d t
  | .fence f =>
    match f with
    | .full => ins (i64 .mfence)
    | .ld => item (.comment "fence ld: no code under TSO")
    | .st => item (.comment "fence st: no code under TSO")
  | .call ds f args => do
    if ds.length > retRegs.length then throw s!"{a.fr.fn}: call of {f} with {ds.length} results"
    if args.length > maxArgs then throw s!"{a.fr.fn}: call of {f} with {args.length} arguments"
    for (x, j) in (args.drop argRegs.length).zipIdx do
      let r ← a.reg x .rax
      ins (i64 (.mov (xm (mem .rsp (8 * (j : Int)))) (or_ r)))
    a.moveIn argRegs (args.take argRegs.length)
    callSym f
    a.safepoint sm
    -- the result registers are live here until moved: the slots first, then the registers
    let rs := ds.zip retRegs
    for (d, r) in rs do
      if !a.loc.contains d then st a.fr r d
    pmove a.fr (rs.filterMap fun (d, r) => (a.loc.get? d).map (·, .reg r))
  | .comment s => item (.comment s)
  | i => throw s!"{a.fr.fn}: the quality emitter does not handle {repr i}"

/-- The condition with the opposite outcome. -/
def negCond : Cond → Cond
  | .eq => .ne | .ne => .eq | .ult => .uge | .uge => .ult | .ule => .ugt | .ugt => .ule
  | .slt => .sge | .sge => .slt | .sle => .sgt | .sgt => .sle

/-- A terminator; `next` is the label of the block emitted after it, which a jump need not
reach with an instruction when `AF.sel` (a lone `jcc` is a terminator of the GC tables, its
fall-through a leader). -/
def emitTermA (a : AF) (next : Option IR.Label) : IR.Term → E Unit
  | .ret vs => do
    if vs.length > retRegs.length then throw s!"{a.fr.fn}: ret with {vs.length} values"
    a.moveIn retRegs vs
    a.restore
    epilogue
    -- The return site keys the GC tables' `ret` map: its own label.
    lbl (← freshL a.fr.fn)
    ins (i64 .ret)
  | .jmp l => if a.sel && next == some l then pure () else jmpTo (labelOf a.fr.fn l)
  | .br c x y t f => do
    a.cmp x y
    if a.sel && next == some f then
      ins (i64 (.jcc (cc c) (labelOf a.fr.fn t)))
    else if a.sel && next == some t then
      ins (i64 (.jcc (cc (negCond c)) (labelOf a.fr.fn f)))
    else
      ins (i64 (.jcc (cc c) (labelOf a.fr.fn t)))
      jmpTo (labelOf a.fr.fn f)
  | .tail f args => do
    let k := argRegs.length
    if StackMap.stackWords k args.length > a.fr.inArea then
      throw s!"{a.fr.fn}: tail call of {f} with {args.length} arguments (argument area of {a.fr.inArea} words)"
    if args.length > maxArgs then throw s!"{a.fr.fn}: tail call of {f} with {args.length} arguments"
    for (x, j) in (args.drop k).zipIdx do
      let r ← a.reg x .rax
      ins (i64 (.mov (xm (mem .rbp (inArgOff j))) (or_ r)))
    a.moveIn argRegs (args.take k)
    a.restore
    epilogue
    jmpTo f
  | .unreachable => ud2
  | t => throw s!"{a.fr.fn}: the quality emitter does not handle {repr t}"

/-- The save words of the callee-saved registers an allocation uses: slots of allocated scalar
registers (never of a tagged one), in slot order. -/
def savesOf (f : IR.Func) (fr : Frame) (res : Alloc.Result) : Except String (List (Reg64 × Int)) := do
  let freed := fr.slots.filter fun (r, _) =>
    res.loc.contains r && !f.heapRegs.contains r && !f.stackRegs.contains r
  if freed.length < res.callee.length then throw s!"{f.name}: no save words"
  let saves := (res.callee.zip freed).map fun (m, (r, k)) =>
    (m, (-(8 * ((k : Int) + 1)) : Int), r)
  for (_, _, r) in saves do
    if f.heapRegs.contains r || f.stackRegs.contains r then throw s!"{f.name}: save word of {r} is tagged"
  pure (saves.map fun (m, o, _) => (m, o))

/-- The callee-saved registers (root numbering, `Scc.Cert.MapsX64.regNum`) that hold the heap
references among `rs` under the allocation of `a`, in increasing order. -/
def AF.refRegs (a : AF) (f : IR.Func) (rs : List IR.Reg) : List Nat :=
  ((rs.filter f.heapRegs.contains).filterMap fun r =>
    (a.loc.get? r).map Scc.Cert.MapsX64.regNum).eraseDups.toArray.qsort (· < ·) |>.toList

/-- The output's length (`S.out`), to find the labels emitted after it (`labelsSince`). -/
def outLen : E Nat := do pure (← get).out.length

/-- The labels emitted since the output had `n` items. -/
def labelsSince (n : Nat) : E (List String) := do
  let out := (← get).out
  pure ((out.take (out.length - n)).filterMap fun | .d (.label l) => some l | _ => none)

/-- The emitter's records (`GcTabV2.LabelInfo`) of the labels emitted since the output had `n`
items: in function `fn`, with the saves in effect or not, references in registers `regs`. -/
def recordSince (n : Nat) (fn : String) (saved : Bool) (regs : List Nat := []) :
    E (List (String × GcTabV2.LabelInfo)) := do
  pure ((← labelsSince n).map fun l => (l, { fn, regs, saved }))

/-- The allocation of `f` with references in registers (level 5): with the callee-saved pool
`Alloc.calleePool` cut to its first 5, 4, ... registers, the first whose save words fit in the
freed scalar slots (`savesOf`); the level 4 allocation if none does. -/
def allocRefs (areas : List (Sym × Nat)) (bad : Alloc.RSet) (f : IR.Func) : Alloc.Result :=
  let fr := frameOf areas f
  let cs := Alloc.candidates f true
  let tries := (List.range (Alloc.calleePool.length + 1)).reverse.map fun k =>
    Alloc.colour f cs bad (Alloc.calleePool.take k)
  (tries.find? fun res => (savesOf f fr res).toBool).getD (Alloc.colour f (Alloc.candidates f) bad)

/-- **An allocated function** (see the module docstring): the spill-all prologue and stubs, the
callee-saved registers saved after the frame is set up, the parameters moved into their
locations, the blocks with operands in their machine registers. Returns the record of every
label it emits for the version 2 GC tables (`GcTabV2.LabelInfo`): at each, the callee-saved
registers that hold live heap references (at a call's safepoint those live after the call; at
a label inside another instruction those it uses or that are live after it, minus those it
defines), and whether the prologue's saves are in effect (not before them, nor in the stack
stub). -/
def emitFuncA (abortFn : Sym) (growth : Option IR.Growth) (areas : List (Sym × Nat)) (f : IR.Func)
    (res : Alloc.Result) (sel : Bool) : E (List (String × GcTabV2.LabelInfo)) := do
  let fr := { frameOf areas f with maps := growth.isSome }
  if f.params.length > maxArgs then throw s!"{f.name}: {f.params.length} parameters"
  let saves ← savesOf f fr res
  let a : AF := { fr, loc := res.loc, saves, sel }
  let n0 ← outLen
  item .blank
  dir s!".globl {f.name}"
  dir s!".type {f.name}, @function"
  lbl f.name
  ins (i64 (.push (or_ .rbp)))
  movRR .rbp .rsp
  if f.checkStack then
    if growth.isSome then lbl (labelOf f.name "chk")
    ins (i64 (.lea rax64 (mem .rsp (-(fr.size : Int)))))
    movFs .r11 Tcb.stackLimit
    ins (i64 (.cmp (xr .rax) (or_ .r11)))
    ins (i64 (.jcc .c (labelOf f.name "stk")))
  ins (i64 (.sub (xr .rsp) (oi fr.size)))
  for (m, off) in a.saves do ins (i64 (.mov (xm (mem .rbp off)) (or_ m)))
  -- parameters: those in slots stored, then the allocated ones that are live on entry moved
  let outs := Alloc.liveOut f
  let entryIn : Alloc.RSet := match f.blocks with
    | b :: _ => Alloc.blockIn b ((outs.get? b.label).getD {})
    | [] => {}
  for (p, r) in f.params.zip argRegs do
    if !a.loc.contains p then st fr r p
  for (p, j) in (f.params.drop argRegs.length).zipIdx do
    if !a.loc.contains p then
      ins (i64 (.mov (xr .rax) (om (mem .rbp (inArgOff j)))))
      st fr .rax p
  let regMoves := (f.params.zip argRegs).filterMap fun (p, r) =>
    if entryIn.contains p then (a.loc.get? p).map (·, Src.reg r) else none
  let stkMoves := (f.params.drop argRegs.length).zipIdx.filterMap fun (p, j) =>
    if entryIn.contains p then (a.loc.get? p).map (·, Src.mem (mem .rbp (inArgOff j))) else none
  pmove fr (regMoves ++ stkMoves)
  let mut labs ← recordSince n0 f.name false
  let nexts := (f.blocks.drop 1).map (some ·.label) ++ [none]
  for ((b, ms), next) in (f.blocks.zip (StackMap.callMaps f)).zip nexts do
    let out := (outs.get? b.label).getD {}
    let atTerm := (StackMap.termUses b.term).foldl (fun s r => s.insert r) out
    -- the live set after each instruction
    let afters := (b.insts.foldr (fun i (after, acc) => (Alloc.before i after, after :: acc))
      (atTerm, [])).2
    let n ← outLen
    lbl (labelOf f.name b.label)
    labs := labs ++ (← recordSince n f.name true (a.refRegs f (Alloc.blockIn b out).toList))
    for ((i, sm), after) in (b.insts.zip ms).zip afters do
      let n ← outLen
      emitInstA a sm i
      let live := match i with
        | .call ds _ _ => after.toList.filter (!ds.contains ·)
        | _ => ((Alloc.uses i).foldl (fun s r => s.insert r) after).toList.filter
            (!(Alloc.defs i).contains ·)
      labs := labs ++ (← recordSince n f.name true (a.refRegs f live))
    let n ← outLen
    emitTermA a next b.term
    labs := labs ++ (← recordSince n f.name true (a.refRegs f atTerm.toList))
  -- the abort edges
  let n ← outLen
  if f.blocks.any (·.insts.any fun | .addChk .. => true | _ => false) then
    lbl (labelOf f.name "ovf")
    movl .rdi AbortKind.overflow.code
    callSym abortFn
    ud2
  labs := labs ++ (← recordSince n f.name true)
  let n ← outLen
  if f.checkStack then
    lbl (labelOf f.name "stk")
    match growth with
    | none =>
        movl .rdi AbortKind.stack.code
        callSym abortFn
        ud2
    | some _ =>
        for r in argRegs do ins (i64 (.push (or_ r)))
        movl .rdi fr.size
        callSym StackMap.morestackSym
        let l ← freshL f.name
        lbl l
        let e := StackMap.checkMap f
        let saveOff (r : IR.Reg) : Int := match f.params.idxOf? r with
          | some i => if i < argRegs.length then -(8 * ((i : Int) + 1))
                      else inArgOff (i - argRegs.length)
          | none => 0
        recordMap l (e.stack.map saveOff) (e.heap.map saveOff)
        for r in argRegs.reverse do ins (i64 (.pop (xr r)))
        jmpTo (labelOf f.name "chk")
  labs := labs ++ (← recordSince n f.name false)
  dir s!".size {f.name}, .-{f.name}"
  pure labs

/-- The items and safepoints of an allocated function, if its items read back as themselves
(`Scc.Emit.X64.Item.roundTrips`); `refs`: references in registers (level 5). The save words
live in freed scalar slots (`savesOf`), so with `refs` the allocation tries fewer callee-saved
registers until they fit (`allocRefs`). Also the function's record for the version 2 GC
tables. -/
def funcA (p : IR.Program) (areas : List (Sym × Nat)) (bad : Alloc.RSet) (sel : Bool) (refs : Bool)
    (f : IR.Func) : Except String (List Item × List Map × Alloc.Result × GcTabV2.Info) := do
  let res := if refs then allocRefs areas bad f else Alloc.colour f (Alloc.candidates f) bad
  let (labels, s) ← (emitFuncA p.abortFn p.growth areas f res sel).run {}
  let saves ← savesOf f (frameOf areas f) res
  let info : GcTabV2.Info :=
    { labels, saves := [(f.name, saves.map fun (m, o) => (Scc.Cert.MapsX64.regNum m, o))] }
  let its := s.out.reverse
  match its.find? (!·.roundTrips) with
  | some it => throw s!"{f.name}: item does not read back: {(render [it]).toOption.getD "?"}"
  | none => pure (its, s.maps.reverse, res, info)

/-- The checker's number of a machine register (`Scc.Be.Loc.reg`: `Reg64`'s constructor
order). -/
def regIdx : Reg64 → Nat
  | .rax => 0 | .rbx => 1 | .rcx => 2 | .rdx => 3 | .rsi => 4 | .rdi => 5 | .rsp => 6 | .rbp => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- The registers of each call's safepoint of `ft` that the allocation `res` keeps in machine
registers, with those registers, in the order the emitter records the calls' safepoints (block
order, then instruction order; the stack stub's safepoint, if any, comes after them). -/
def regRoots (ft : IR.Func) (res : Alloc.Result) : List (List (IR.Reg × Reg64)) :=
  ((StackMap.callMaps ft).flatten.filterMap id).map fun e =>
    (e.stack ++ e.heap).filterMap fun r => (res.loc.get? r).map (r, ·)

/-- **The checker's witness** for the code of `ft` (the function after the IR passes, emitted
with the allocation `res`, safepoints `ms`) against `fo` (the lowering's function): at each
block entry of `fo`, its live registers (`StackMap.liveIns`) at their machine registers or
their slots in `ft`'s frame; at each call's safepoint, its listed slots and the registers that
hold its references (`regRoots`). -/
def witness (p : IR.Program) (areas : List (Sym × Nat)) (fo ft : IR.Func) (res : Alloc.Result)
    (ms : List Map) : Except String Scc.Be.FuncW := do
  let fr := frameOf areas ft
  let saves ← savesOf ft fr res
  let loc (r : IR.Reg) : Scc.Be.Loc :=
    match res.loc.get? r with
    | some m => .reg (regIdx m)
    | none => match fr.slots.find? (·.1 == r) with
      | some (_, k) => .slot (-(8 * ((k : Int) + 1)))
      | none => .slot 0
  let rr := regRoots ft res
  if p.growth.isSome && !(ms.length == rr.length || ms.length == rr.length + 1) then
    throw s!"{ft.name}: {ms.length} safepoints for {rr.length} calls"
  let regsAt (i : Nat) : List Scc.Be.Loc := ((rr[i]?).getD []).map fun (_, m) => .reg (regIdx m)
  pure { frameSize := fr.size, outWords := outWords areas ft,
         maps := (StackMap.liveIns fo).map fun (l, rs) => (l, rs.map fun r => (r, loc r)),
         safepoints := if p.growth.isSome then
           ms.zipIdx.map fun ((l, st, hp), i) => (l, (st ++ hp).map .slot ++ regsAt i) else [],
         saved := saves.map fun (m, o) => (regIdx m, o) }

/-- **Check** the items `its` of an allocated function `ft` against `fo` (see `witness`). -/
def checkA (p : IR.Program) (areas : List (Sym × Nat)) (fo ft : IR.Func) (its : List Item)
    (ms : List Map) (res : Alloc.Result) : Except String Unit := do
  let w ← witness p areas fo ft res ms
  let code := its.filterMap fun | .d d => some d | _ => none
  Scc.Be.checkFuncE p.abortFn fo code w

/-- The options of the quality back end. -/
structure Opts where
  /-- See "Levels" in the module docstring. -/
  level : Nat := 4
  /-- Run the refusal checker (see "The refusal checker"). -/
  check : Bool := false
  deriving Inhabited

/-- Whether references go in registers (level 5; see "References in registers"). -/
def Opts.refs (o : Opts) : Bool := o.level ≥ 5

/-- The IR passes of level `n` (see the module docstring). -/
def passes (n : Nat) (p : IR.Program) : IR.Program :=
  let p := if n ≥ 3 then Inline.inline p else p
  let p := if n ≥ 2 then { p with funcs := p.funcs.map Loop.loopify } else p
  if n ≥ 4 then { p with funcs := p.funcs.map Opt.opt } else p

/-- Whether the emitter's selection improvements are on (`AF.sel`): at level 4 and up, and not
with `--granule` (which `--host raw` implies): the granule pass may put filler and a word before
any block label, so no block may be entered by fall-through (`Scc.Emit.Granule`). -/
def sel (o : Opts) (granule : Bool) : Bool := o.level ≥ 4 && !granule

/-- One emission of `p` (see the module docstring); with `chk = some orig`, each allocated function
is checked against its namesake in `orig`: the items and safepoints of each function, its record
for the version 2 GC tables, and the reason it refused the check, if it did. -/
def emitOnce (o : Opts) (granule : Bool) (p : IR.Program) (chk : Option IR.Program) :
    Except String (List (List Item × List Map × GcTabV2.Info × Option String)) := do
  let areas ← emitPre p
  let bad := Alloc.clobberers p
  p.funcs.mapM fun f => do
    let spill (why : String) : Except String (List Item × List Map × GcTabV2.Info × Option String) := do
      let (its, _, ms) ← emitFuncAt p areas f 0
      pure ((if why.isEmpty then its else .comment why :: its), ms, {}, none)
    if Alloc.eligible f then
      match funcA p areas bad (sel o granule) o.refs f with
      | .ok (its, ms, res, info) =>
        match chk with
        | none => pure (its, ms, info, none)
        | some orig =>
          let fo := (orig.funcs.find? (·.name == f.name)).getD f
          match checkA p areas fo f its ms res with
          | .ok () => pure (its, ms, info, none)
          | .error m => pure (its, ms, info, some m)
      | .error m => spill s!"scc-be-x64: spill-all: {m}"
    else spill ""

/-- The checker's keyed inputs (`Scc.Be.prep`) of every allocated function of `p` (the lowering
`orig` after the IR passes) that the checker accepts, with its name and its instruction count:
what a kernel run of the checker decides (`scc-be-lean`). -/
def checkInputs (o : Opts) (orig p : IR.Program) :
    Except String (List (String × Nat × IR.Func × List Directive × Scc.Be.FuncW)) := do
  let areas ← emitPre p
  let bad := Alloc.clobberers p
  let rs ← p.funcs.mapM fun f => do
    if !Alloc.eligible f then return none
    match funcA p areas bad (o.level ≥ 4) o.refs f with
    | .error _ => pure none
    | .ok (its, ms, res, _) =>
      let fo := (orig.funcs.find? (·.name == f.name)).getD f
      let w ← witness p areas fo f res ms
      let code := its.filterMap fun | .d d => some d | _ => none
      if (Scc.Be.checkFuncE p.abortFn fo code w).toBool then
        let n := (code.filter fun | .instr _ => true | _ => false).length
        pure (some (f.name, n, fo, code, w))
      else pure none
  pure rs.reduceOption

/-- The register names of the checker's driver, by `regIdx`. -/
def regName (n : Nat) : String :=
  (["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15"][n]?).getD s!"r?{n}"

/-- **Witness lines** in the format of the checker's driver (`scc-be-check --wit`) for every
allocated function of `p` (the lowering `orig` after the IR passes of level `o.level`):
`F frame N`, `F out N`, `F save REG OFF`, and for each block of the **post-pass** function and
each register live at its entry `F LABEL REG LOC`; at level 5, per safepoint that lists a
reference in a machine register, `F spadd LABEL REG` and `F spdel LABEL OFF` (OFF the register's
unwritten slot); with inlining (level 3 and up), per inlined
call site, in the inliner's numbering order, `F inline BLOCK IDX CALLEE` (BLOCK and IDX the call's
block in `orig`'s function and its index there; the inlined bodies are the callees of `orig`). -/
def witLines (o : Opts) (orig p : IR.Program) (inlined : Bool) : Except String (List String) := do
  let areas ← emitPre p
  let bad := Alloc.clobberers p
  let ls ← p.funcs.mapM fun f => do
    if !Alloc.eligible f then return []
    match funcA p areas bad (o.level ≥ 4) o.refs f with
    | .error _ => pure []
    | .ok (_, ms, res, _) =>
      let w ← witness p areas f f res ms
      let n := f.name
      let locS : Scc.Be.Loc → String
        | .reg r => regName r
        | .slot off => toString off
      let fo := (orig.funcs.find? (·.name == n)).getD f
      let sites := if inlined then Inline.sites orig fo else []
      let fr := frameOf areas f
      let slotS (r : IR.Reg) : String := match fr.slots.find? (·.1 == r) with
        | some (_, k) => toString (-(8 * ((k : Int) + 1)))
        | none => "0"
      let rr := regRoots f res
      let sp := if p.growth.isSome then (ms.zip rr).flatMap fun ((l, _, _), rs) =>
          rs.flatMap fun (r, m) => [s!"{n} spadd {l} {regName (regIdx m)}", s!"{n} spdel {l} {slotS r}"]
        else []
      pure ([s!"{n} frame {w.frameSize}", s!"{n} out {w.outWords}"] ++
        w.saved.map (fun (r, off) => s!"{n} save {regName r} {off}") ++
        w.maps.flatMap (fun (l, m) => m.map fun (r, lc) => s!"{n} {l} {r} {locS lc}") ++ sp ++
        sites.map (fun (b, k, g) => s!"{n} inline {b} {k} {g}"))
  pure ls.flatten

/-- The items and safepoints of a program `p` (the lowering `orig` after the IR passes), the
program they are the emission of (see the module docstring and "The refusal checker"), and the
record for the version 2 GC tables of its allocated functions. -/
def itemsMaps (o : Opts) (granule : Bool) (orig p : IR.Program) :
    Except String (IR.Program × (List Item × List Map) × GcTabV2.Info) := do
  if o.level == 0 then return (p, ← emitItemsMaps p, {})
  let post (p : IR.Program) (rs : List (List Item × List Map × GcTabV2.Info × Option String)) :
      Except String (IR.Program × (List Item × List Map) × GcTabV2.Info) := do
    pure (p, ← emitPost p (rs.map fun (its, ms, _) => (its, ms)),
      rs.foldl (fun acc (_, _, i, _) => acc ++ i) {})
  if !o.check then return ← post p (← emitOnce o granule p none)
  let rs ← emitOnce o granule p (some orig)
  let refused := (p.funcs.zip rs).filterMap fun (f, (_, _, _, e)) => e.map (f.name, ·)
  if refused.isEmpty then return ← post p rs
  -- the refused functions from the lowering, spill-all
  let pick (f : IR.Func) : IR.Func :=
    if refused.any (fun x => x.1 == f.name) then (orig.funcs.find? (·.name == f.name)).getD f else f
  let p2 := { p with funcs := p.funcs.map pick }
  let areas2 ← emitPre p2
  let rs2 ← emitOnce o granule p2 (some orig)
  let parts ← (p2.funcs.zip rs2).mapM fun (f, (its, ms, info, e)) => do
    match refused.find? (fun x => x.1 == f.name) with
    | some (_, why) =>
      let (its, _, ms) ← emitFuncAt p2 areas2 f 0
      let why := String.ofList (why.toList.map fun c => if c == '\n' then ' ' else c)
      pure (.comment s!"scc-be-x64: unchecked, spill-all: {why}" :: its, ms, ({} : GcTabV2.Info), none)
    | none =>
      if let some m := e then throw s!"{f.name}: the refusal checker refuses the second emission: {m}"
      pure (its, ms, info, none)
  post p2 parts

/-- **IR passes with restricted functions** (see "Levels"): the lowering `l` with its restricted
functions unchecked (`Restricted.apply`), and that lowering after `pass`.
The restricted functions' byte budgets are checked on the rewritten IR (`Restricted.applyE`);
each restricted function over its budget there gets back its body from before the passes, and
the budgets are checked once more; if one is over again (a caller of a function given back),
every restricted function gets back its body from before the passes, as without the passes
(their needs are then those `l0` was accepted with). Any other refusal of `applyE` (a non-tail cycle, a boundary
check over `maxCheck`) is a refusal. On a program without restricted declarations: `l` and
`pass l.ir`. -/
def passesRWith (pass : IR.Program → IR.Program) (l : Scc.Lower.Lowered) :
    Except String (Scc.Lower.Lowered × Scc.Lower.Lowered) := do
  let (l0, _) ← Scc.Lower.Restricted.apply .x64 l
  let p := pass l0.ir
  match Scc.Lower.Restricted.applyE .x64 { l0 with ir := p } with
  | .ok (l1, _) => pure (l0, l1)
  | .error (.other m) => throw m
  | .error (.budget over) =>
    let back (names : List IR.Sym) (f : IR.Func) : IR.Func :=
      if names.contains f.name then (l0.ir.funcs.find? (·.name == f.name)).getD f else f
    let retry (names : List IR.Sym) :=
      Scc.Lower.Restricted.applyE .x64 { l0 with ir := { p with funcs := p.funcs.map (back names) } }
    match retry (over.map (·.1)) with
    | .ok (l1, _) => pure (l0, l1)
    | .error (.other m) => throw m
    | .error (.budget _) =>
      -- a caller of a reverted function over its budget now: every restricted function back
      match retry ((Scc.Lower.Restricted.syms l0.checked.prog).map (·.1)) with
      | .ok (l1, _) => pure (l0, l1)
      | .error r => throw r.msg

/-- `passesRWith` with the passes of level `n`. These never take a restricted function over its
budget: inlining and loops leave unchecked functions alone (`Scc.Be.Inline.inlinable`,
`Scc.Be.Inline.inlineFunc`, `Scc.Be.Loop.applies`), and `Scc.Be.Opt.opt` only drops
instructions, blocks and calls or rewrites operands into registers and immediates the function
already has, so a function's registers, calls and tail calls (its frame and its callees, as
`Restricted.applyE` counts them) only shrink. The fallback guards passes that may grow a frame.

The byte budgets and boundary checks `Restricted.applyE` computes on the emitted IR hold for this
emitter's code: `emitFuncA` gives every function the spill-all frame `frameOf` (`push %rbp`, then
`sub %rsp, size`), which is `Scc.Lower.frameE`'s frame; the callee-saved saves of level 5 go to
freed slot words inside it (`savesOf`), outgoing arguments to its outgoing area, tail-call
arguments to the caller's area above it; and the grow stub's pushes are taken only by
stack-checked functions, never restricted ones. -/
def passesR (n : Nat) (l : Scc.Lower.Lowered) :
    Except String (Scc.Lower.Lowered × Scc.Lower.Lowered) :=
  passesRWith (passes n) l

/-- The emission of a lowered program: `itemsMaps` of the lowering after `passesRWith pass`
(by default `passesR o.level`; tests pass others), and every
other field as `Scc.Lower.X64.emitAll` computes it from the items (format 1 GC tables); with the
record for the version 2 tables (`GcTabV2.withTables`, which the driver applies at level 5). The
restricted boundary checks are not written here (`Scc.Be.DriverX64.emitAllR`). -/
def emitAll (o : Opts) (granule : Bool) (l : Scc.Lower.Lowered)
    (pass : IR.Program → IR.Program := passes o.level) :
    Except String (Emitted × GcTabV2.Info) := do
  let (l0, l) ← passesRWith pass l
  let orig := l0.ir
  let (ir, (items, sps), info) ← itemsMaps o granule orig l.ir
  let l := { l with ir }
  let tables := tablesOf l.ir items none
  pure ({ low := l, items, safepoints := sps, prog := textDirectives items,
          secs := Scc.Emit.Data.Secs.ofProgram l.ir.data (if l.ir.growth.isSome then some sps else none)
            (tblOf tables)
          need := (Scc.Lower.stackNeed .x64 l.ir).toOption
          tables }, info)

end Scc.Be.EmitX64
