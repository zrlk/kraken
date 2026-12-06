import Scc.Be.IRSem

/-!
# Symbolic execution of x64 machine code (untrusted)

`Scc.Be.X64Sym.run` executes the machine code of one IR block (the directives between its
label and the next block or stub label, in Kraken's x64 syntax, exactly the `Directive`s the
emitter produces and the certificate's parser reads back) on a symbolic machine state:
sixteen registers, the frame words (by offset from the frame base, `%rbp` in a body), lazy
flags, and the ordered list of memory and system events.

* Frame words: a 64-bit access whose address normalises to `FB + c` (`aFB` the frame base
  atom) is a frame access and makes no event; anything else is a memory event.
* Flags are kept as "the flags of this operation" (`Flags`); reading flags of an operation
  whose flags are undefined in this model (`and or xor shl shr sar imul inc dec` and calls)
  refuses.
* Writes of 32-bit registers zero-extend; 8- and 16-bit writes merge.
* Control: `jcc` forks (both paths, the condition as a path condition), a jump to a label of
  the same region continues there, anything else is an exit (`Exit`): to a block label, to the
  overflow abort or the stack stub, a tail call (`jmp sym`), `ret`, `ud2`.
* Calls: arguments by the IR's count (the IR block's event at the same index, `oracle`),
  results `res i k` in `%rax %rdx %rcx %rsi %rdi %r8`, `%r9 %r10 %r11` and the outgoing area
  (`[%rsp, %rsp + 8·outWords)`, which a callee's tail call may write) clobbered.

Out of scope (refused): `div idiv` (the IR division templates), high-byte registers, variable
32-bit shifts, `adc sbb` and the other forms the emitters do not produce.
-/

namespace Scc.Be.X64Sym

open Scc.Be

/-- Lazy flags. -/
inductive Flags where
  | undef
  /-- The flags of `a - b` at width `w` (`cmp`, `sub`). -/
  | sub (w a b : Nat)
  /-- The flags of `a + b` at width `w`. -/
  | add (w a b : Nat)
  /-- The flags of a logical result `r` at width `w` (`test`). -/
  | logic (w r : Nat)
  deriving Inhabited

/-- Sixteen registers, a complete binary tree of depth 4 (by `Reg64` index). -/
inductive RF where
  | leaf (v : Nat)
  | node (l r : RF)
  deriving Inhabited

def RF.get : Nat → RF → Nat → Nat
  | _, .leaf v, _ => v
  | 0, .node l _, _ => match l with | .leaf v => v | _ => 0
  | d + 1, .node l r, i => if i % 2 == 0 then get d l (i / 2) else get d r (i / 2)

def RF.set : Nat → RF → Nat → Nat → RF
  | _, .leaf _, _, v => .leaf v
  | 0, .node _ r, _, v => .node (.leaf v) r
  | d + 1, .node l r, i, v => if i % 2 == 0 then .node (set d l (i / 2) v) r else .node l (set d r (i / 2) v)

/-- The tree of a list of 16 values (least significant index bit at the root). -/
def RF.ofList : Nat → List Nat → RF
  | 0, l => .leaf (l.headD 0)
  | d + 1, l =>
    let ev := (l.zipIdx.filter fun (_, i) => i % 2 == 0).map (·.1)
    let od := (l.zipIdx.filter fun (_, i) => i % 2 == 1).map (·.1)
    .node (ofList d ev) (ofList d od)

def RF.length (_ : RF) : Nat := 16

structure St where
  regs : RF
  frame : Trie Nat := .nil
  flags : Flags := .undef
  conds : List Nat := []
  evs : List Ev := []
  nev : Nat := 0
  /-- Per call event: the values in the listed safepoint slots. -/
  refs : List (Nat × List Nat) := []
  /-- Per call event: the values in the listed safepoint registers (each must be a live
  reference, W-R4). -/
  rrefs : List (Nat × List Nat) := []
  /-- The word `ret` popped. -/
  retv : Nat := 0
  deriving Inhabited

structure Ctx where
  fn : String
  /-- Keys of the labels that end a region (block and stub labels), as a set. -/
  labels : NMap Unit
  ovf : Nat
  stk : Nat
  /-- Safepoint label key to the listed locations: frame words and callee-saved registers. -/
  maps : NMap (List Loc)
  /-- The prologue: frame word 0 is not yet the caller's `%rbp`. -/
  prologue : Bool
  frameSize : Nat
  outWords : Nat
  /-- The IR's events by index (call arities). -/
  oracle : Trie Ev

def regIdx : Reg64 → Nat
  | .rax => 0 | .rbx => 1 | .rcx => 2 | .rdx => 3 | .rsi => 4 | .rdi => 5 | .rsp => 6 | .rbp => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14
  | .r15 => 15

def iRax : Nat := 0
def iRcx : Nat := 2
def iRdx : Nat := 3
def iRsp : Nat := 6
def iRbp : Nat := 7

def argIdx : List Nat := [5, 4, 3, 2, 8, 9]
def retIdx : List Nat := [0, 3, 2, 4, 5, 8]
def sysIdx : List Nat := [5, 4, 3, 10, 8, 9]
/-- Callee-saved registers other than `%rbp` and `%rsp`. -/
def savedIdx : List Nat := [1, 12, 13, 14, 15]

def bitsOf : Width → Nat
  | .W8 => 8 | .W16 => 16 | .W32 => 32 | .W64 => 64

def getR (s : St) (i : Nat) : Nat := RF.get 4 s.regs i
def setR (s : St) (i v : Nat) : St := { s with regs := RF.set 4 s.regs i v }

def frameInit (cx : Ctx) (o : Int) : Nat :=
  if o == 8 then aRet else if o == 0 && !cx.prologue then aCallerFp else slotCode o

def frameGet (cx : Ctx) (s : St) (o : Int) : TM Nat :=
  match s.frame.get? depth (slotCode o) with
  | some v => pure v
  | none => intern (.atom (frameInit cx o))

def frameSet (s : St) (o : Int) (v : Nat) : St :=
  { s with frame := s.frame.set depth (slotCode o) v }

def trunc (w : Width) (v : Nat) : TM Nat :=
  match w with | .W64 => pure v | w => ext false (bitsOf w) v

def readReg {w : Width} (s : St) : Reg w → CM Nat
  | .low r _ => lift (trunc w (getR s (regIdx r)))
  | _ => throw "high-byte register"

def writeReg {w : Width} (s : St) (r : Reg w) (v : Nat) : CM St := do
  match r with
  | .low r _ =>
    let i := regIdx r
    match w with
    | .W64 => pure (setR s i v)
    | .W32 => pure (setR s i (← lift (ext false 32 v)))
    | w => do
      let b := bitsOf w
      let hi ← lift (band (getR s i) (← k (Ones - (pow2 b - 1))))
      let lo ← lift (ext false b v)
      pure (setR s i (← lift (bor hi lo)))
  | _ => throw "high-byte register"

def constVal (w : Nat) : ConstExpr → CM Nat
  | .int64 i => pure ((i.toInt % (pow2 w : Int)).toNat)
  | _ => throw "symbolic immediate"

def addrOf (s : St) (a : AddrExpr) : CM Nat := do
  let base ← match a.base, a.disp with
    | none, _ => lift (k 0)
    | some (.reg r), _ => pure (getR s (regIdx r))
    | some .rip, .sub (.label l) .after_current_instruction => lift (intern (.sym (key l)))
    | some .rip, _ => throw "rip-relative address"
  let base ← match a.idx with
    | none => pure base
    | some ix => lift (do add base (← mulk (getR s (regIdx ix.reg)) (bitsOf ix.scale / 8)))
  match a.base, a.disp with
  | some .rip, _ => pure base
  | _, d => do lift (addk base (← constVal 64 d))

/-- The frame offset of an address, if it is `FB + c`. -/
def frameOff? (a : Nat) : TM (Option Int) := do
  let fb ← intern (.atom aFB)
  let (c, ts) ← linOf a
  match ts with
  | [(x, 1)] => if x == fb then return some (if c < pow2 63 then (c : Int) else (c : Int) - M64) else return none
  | _ => return none

def ev (s : St) (e : Ev) : St × Nat := ({ s with evs := e :: s.evs, nev := s.nev + 1 }, s.nev)

/-- A memory operand: a frame offset (`%rbp`-relative while `%rbp` is the frame base, without
building the address) or an address value. -/
def memRef (s : St) (a : AddrExpr) : CM (Sum Int Nat) := do
  match a.base, a.idx, a.disp with
  | some (.reg r), none, .int64 d =>
    if getR s (regIdx r) == 4 * aFB + 1 then return .inl d.toInt
    else return .inr (← addrOf s a)
  | _, _, _ => return .inr (← addrOf s a)

/-- A frame word the code may access: in a body, at or above the stack pointer of the body
(`FB - frameSize`). Words below it are not the function's: a call's return address and the
callee's frame go there, so nothing kept there survives a call. The prologue builds the frame
and is not restricted. -/
def frameOk (cx : Ctx) (w : Nat) (o : Int) : Bool :=
  w == 64 && o % 8 == 0 && (cx.prologue || decide (-(cx.frameSize : Int) ≤ o))

def frameErr (w : Nat) (o : Int) : String := s!"frame access of width {w} at {o} (outside the frame or not a word)"

def load (cx : Ctx) (s : St) (w : Nat) (a : Nat) : CM (St × Nat) := do
  match ← lift (frameOff? a) with
  | some o =>
    if frameOk cx w o then pure (s, ← lift (frameGet cx s o))
    else throw (frameErr w o)
  | none =>
    let (s, i) := ev s (.load w a)
    pure (s, ← lift (intern (.ld i w)))

def store (cx : Ctx) (s : St) (w : Nat) (a v : Nat) : CM St := do
  match ← lift (frameOff? a) with
  | some o =>
    if frameOk cx w o then pure (frameSet s o v)
    else throw (frameErr w o)
  | none => pure (ev s (.store w a (← lift (ext false w v)))).1

def frameLoad (cx : Ctx) (s : St) (w : Nat) (o : Int) : CM (St × Nat) := do
  if frameOk cx w o then pure (s, ← lift (frameGet cx s o))
  else throw (frameErr w o)

def readRM {w : Width} (cx : Ctx) (s : St) : RegOrMem w → CM (St × Nat)
  | .reg r => do pure (s, ← readReg s r)
  | .mem a => do
    match ← memRef s a with
    | .inl o => frameLoad cx s (bitsOf w) o
    | .inr v => load cx s (bitsOf w) v

def readOp {w : Width} (cx : Ctx) (s : St) : Operand w → CM (St × Nat)
  | .regOrMem rm => readRM cx s rm
  | .imm c => do pure (s, ← lift (k (← constVal (bitsOf w) c)))

def writeRM {w : Width} (cx : Ctx) (s : St) (d : RegOrMem w) (v : Nat) : CM St :=
  match d with
  | .reg r => writeReg s r v
  | .mem a => do
    match ← memRef s a with
    | .inl o =>
      if frameOk cx (bitsOf w) o then pure (frameSet s o v)
      else throw (frameErr (bitsOf w) o)
    | .inr ad => store cx s (bitsOf w) ad v

/-- A condition code on the flags. -/
def condOf (cc : CondCode) : Flags → CM Nat
  | .undef => throw "flags read after an instruction that leaves them undefined"
  | .sub w a b => do
    let (ua, ub, sa, sb) ← if w == 64 then pure (a, b, a, b) else lift (do
      pure (← ext false w a, ← ext false w b, ← ext true w a, ← ext true w b))
    lift <| match cc with
      | .z => cmpN cEq ua ub | .nz => cmpN cNe ua ub
      | .c => cmpN cUlt ua ub | .nc => cmpN cUle ub ua
      | .a => cmpN cUlt ub ua | .be => cmpN cUle ua ub
      | .l => cmpN cSlt sa sb | .ge => cmpN cSle sb sa
      | .le => cmpN cSle sa sb | .g => cmpN cSlt sb sa
  | .add w a b =>
    if w != 64 then throw "flags of a narrow add" else
    match cc with
    | .c => lift (carry true a b)
    | .nc => lift (carry false a b)
    | .z => lift (do cmpN cEq (← add a b) (← k 0))
    | .nz => lift (do cmpN cNe (← add a b) (← k 0))
    | _ => throw "signed condition on the flags of an add"
  | .logic w r => do
    let (u, sg) ← if w == 64 then pure (r, r) else lift (do pure (← ext false w r, ← ext true w r))
    let z ← lift (k 0)
    lift <| match cc with
      | .z | .be => cmpN cEq u z | .nz | .a => cmpN cNe u z
      | .c => cfalse | .nc => ctrue
      | .l => cmpN cSlt sg z | .ge => cmpN cSle z sg
      | .le => cmpN cSle sg z | .g => cmpN cSlt z sg

def assume (s : St) (c : Nat) : CM (Option St) := do
  match ← lift (condConst? c) with
  | some true => pure (some s)
  | some false => pure none
  | none => pure (some { s with conds := c :: s.conds })

/-- The result of a width-`w` operation (zero-extended above 32 bits by `writeReg`). -/
def shiftCount : ShiftCountExpr → CM (Option Nat)
  | .cl => pure none
  | .imm8 c => do pure (some (← constVal 8 c))

/-- Flags of a two-operand ALU operation at width `w` on `a`, `b` with result `r`. -/
inductive FlagRule where
  | undef | sub | add | logic

def mkFlags (fr : FlagRule) (w a b r : Nat) : Flags :=
  match fr with
  | .undef => .undef
  | .sub => .sub w a b
  | .add => .add w a b
  | .logic => .logic w r

/-- `d := f d src` with flags `fr`; `write = false` for `cmp`/`test` (flags only). -/
def alu2 {w : Width} (cx : Ctx) (s : St) (d : RegOrMem w) (src : Operand w)
    (f : Nat → Nat → TM Nat) (fr : FlagRule) (write : Bool) : CM St := do
  let (s, a) ← readRM cx s d
  let (s, b) ← readOp cx s src
  let r ← lift (f a b)
  let s ← if write then writeRM cx s d r else pure s
  pure { s with flags := mkFlags fr (bitsOf w) a b r }

/-- `d := f d` with flags `fr` (`neg`: the flags of `0 - d`). -/
def alu1 {w : Width} (cx : Ctx) (s : St) (d : RegOrMem w) (f : Nat → TM Nat) (fr : FlagRule) :
    CM St := do
  let (s, a) ← readRM cx s d
  let r ← lift (f a)
  let s ← writeRM cx s d r
  pure { s with flags := mkFlags fr (bitsOf w) 0 a r }

/-- `r := f src` for a register destination; flags undefined unless `keep`. -/
def unaryTo {w w' : Width} (cx : Ctx) (s : St) (r : Reg w) (src : RegOrMem w') (f : Nat → TM Nat)
    (keep : Bool) : CM St := do
  let (s, v) ← readRM cx s src
  let s ← writeReg s r (← lift (f v))
  pure (if keep then s else { s with flags := .undef })

/-- Shifts: `kind` 0 `shl`, 1 `shr`, 2 `sar`. -/
def shiftOp {w : Width} (cx : Ctx) (s : St) (d : RegOrMem w) (c : ShiftCountExpr) (kind : Nat) :
    CM St := do
  let (s, a) ← readRM cx s d
  let n ← shiftCount c
  let wb := bitsOf w
  let v ← match n with
    | some n =>
      if wb == 64 then lift (if kind == 0 then shlk a n else if kind == 1 then lshrk a n else ashrk a n)
      else if wb == 32 then lift (do
        if kind == 0 then shlk a (n % 32)
        else if kind == 1 then lshrk (← ext false 32 a) (n % 32)
        else ashrk (← ext true 32 a) (n % 32))
      else throw "narrow shift"
    | none =>
      if wb == 64 then lift (shv (if kind == 0 then opShl else if kind == 1 then opLshr else opAshr) a (getR s iRcx))
      else throw "variable narrow shift"
  let s ← writeRM cx s d v
  pure { s with flags := .undef }

def setccOp {w : Width} (cx : Ctx) (s : St) (cc : CondCode) (d : RegOrMem w) : CM St := do
  let c ← condOf cc s.flags
  writeRM cx s d (← lift (ite c (← k 1) (← k 0)))

def cmovOp {w : Width} (cx : Ctx) (s : St) (cc : CondCode) (r : Reg w) (src : RegOrMem w) : CM St := do
  let c ← condOf cc s.flags
  let (s, v) ← readRM cx s src
  let old ← readReg s r
  writeReg s r (← lift (ite c v old))

def pushOp {w : Width} (cx : Ctx) (s : St) (src : Operand w) : CM St := do
  if bitsOf w != 64 then throw "narrow push"
  let (s, v) ← readOp cx s src
  let sp ← lift (addk (getR s iRsp) (M64 - 8))
  store cx (setR s iRsp sp) 64 sp v

def popOp {w : Width} (cx : Ctx) (s : St) (d : RegOrMem w) : CM St := do
  if bitsOf w != 64 then throw "narrow pop"
  let sp := getR s iRsp
  let (s, v) ← load cx s 64 sp
  writeRM cx (setR s iRsp (← lift (addk sp 8))) d v

def movfsOp {w : Width} (s : St) (d : Reg w) (a : AddrExpr) : CM St := do
  match a.base, a.idx, a.disp with
  | none, none, .int64 o =>
    if o.toInt == 0 then writeReg s d (← lift (intern (.atom aTp)))
    else if o.toInt == 8 then writeReg s d (← lift (intern (.atom aStkLim)))
    else throw "%fs offset"
  | _, _, _ => throw "%fs access"

/-- `xchg`/`xadd` with memory (`op` 0 / 1): an atomic event. -/
def rmwOp {w : Width} (s : St) (op : Nat) (r : Reg w) (a : AddrExpr) : CM St := do
  let ad ← addrOf s a
  if (← lift (frameOff? ad)).isSome then throw "atomic on the frame"
  let v ← readReg s r
  let (s, i) := ev s (.rmw op ad v)
  let s ← writeReg s r (← lift (intern (.ld i (bitsOf w))))
  pure (if op == 0 then s else { s with flags := .undef })

def mulOp {w : Width} (cx : Ctx) (s : St) (src : RegOrMem w) : CM St := do
  if bitsOf w != 64 then throw "narrow mul"
  let (s, b) ← readRM cx s src
  let a := getR s iRax
  let hi ← lift (umulh a b)
  let lo ← lift (mulv a b)
  pure { (setR (setR s iRdx hi) iRax lo) with flags := .undef }

/-- Execute one non-control operation (each form through a small helper: the kernel unfolds
this dispatcher once per instruction). -/
def exec {w : Width} (cx : Ctx) (s : St) (op : Operation w) : CM St :=
  match op with
  | .mov d src => do let (s, v) ← readOp cx s src; writeRM cx s d v
  | .movzx (w' := w') (.reg d) src => unaryTo cx s d src (ext false (bitsOf w')) true
  | .movsx (w' := w') (.reg d) src => unaryTo cx s d src (ext true (bitsOf w')) true
  | .lea r a => do writeReg s r (← addrOf s a)
  | .add d src => alu2 cx s d src add .add true
  | .sub d src => alu2 cx s d src sub .sub true
  | .cmp a b => alu2 cx s a b sub .sub false
  | .test a b => alu2 cx s a b band .logic false
  | .and d src => alu2 cx s d src (bit opAnd) .undef true
  | .or d src => alu2 cx s d src (bit opOr) .undef true
  | .xor d src => alu2 cx s d src (bit opXor) .undef true
  | .not d => do let (s, a) ← readRM cx s d; writeRM cx s d (← lift (notv a))
  | .neg d => alu1 cx s d neg .sub
  | .inc d => alu1 cx s d (addk · 1) .undef
  | .dec d => alu1 cx s d (addk · Ones) .undef
  | .shl d c => shiftOp cx s d c 0
  | .shr d c => shiftOp cx s d c 1
  | .sar d c => shiftOp cx s d c 2
  | .imul none (.reg d) src => alu2 cx s (.reg d) src mulv .undef true
  | .imul (some (.reg d)) src1 src2 => do
    let (s, a) ← readRM cx s src1
    let (s, b) ← readOp cx s src2
    let s ← writeReg s d (← lift (mulv a b))
    pure { s with flags := .undef }
  | .mul src => mulOp cx s src
  | .setcc cc d => setccOp cx s cc d
  | .cmovcc cc r src => cmovOp cx s cc r src
  | .push src => pushOp cx s src
  | .pop d => popOp cx s d
  | .movfs (.reg d) (.regOrMem (.mem a)) => movfsOp s d a
  | .xchg r (.mem a) => rmwOp s 0 r a
  | .xadd _ (.mem a) r => rmwOp s 1 r a
  | .mfence => pure (ev s (.fence 2)).1
  | .lfence => pure (ev s (.fence 3)).1
  | .tzcnt r src => unaryTo cx s r src (uop opCtz) false
  | .popcnt r src => unaryTo cx s r src (uop opPopcnt) false
  | .cqo => do
    if bitsOf w != 64 then throw "narrow cqo"
    pure (setR s iRdx (← lift (ashrk (getR s iRax) 63)))
  | .nop _ | .nopalign _ _ => pure s
  | _ => throw "unsupported instruction"

/-- The IR event at index `i`: its argument count. -/
def arity (cx : Ctx) (i : Nat) (isCall : Bool) : CM Nat :=
  match cx.oracle.get? depth i with
  | some (.call _ args) => if isCall then pure args.length else throw "call where the IR has a system call"
  | some (.sys _ args) => if !isCall then pure args.length else throw "system call where the IR has a call"
  | _ => throw "call or system call without an IR counterpart"

/-- Clobber words after call event `i`. -/
def clobber (cx : Ctx) (s : St) (i : Nat) : TM St := do
  let rec setRegs : List Nat → Nat → St → TM St
    | [], _, s => pure s
    | r :: rs, j, s => do setRegs rs (j + 1) (setR s r (← intern (.res i j)))
  let s ← setRegs (retIdx ++ [9, 10, 11]) 0 s
  let rec setOut : Nat → Nat → St → TM St
    | 0, _, s => pure s
    | n + 1, j, s => do
      setOut n (j + 1) (frameSet s (-(cx.frameSize : Int) + 8 * j) (← intern (.res i (16 + j))))
  let s ← setOut cx.outWords 0 s
  pure { s with flags := .undef }

def callArgs (cx : Ctx) (s : St) (n : Nat) (regs : List Nat) : CM (List Nat) := do
  let inRegs := (regs.take n).map (getR s)
  let st ← CM.mapL (List.range (n - regs.length)) fun j => do
    let a ← lift (addk (getR s iRsp) (8 * j))
    let (_, v) ← load cx s 64 a
    pure v
  pure (inRegs ++ st)

def leaf (s : St) (x : Exit) : Leaf St :=
  { conds := s.conds, exit := x, st := s, evs := s.evs, refs := s.refs }

/-- The rest of `region` after label `lk`, if the label is in it. -/
def after (lk : Nat) : List KD → Option (List KD)
  | [] => none
  | .lbl l :: r => if l == lk then some r else after lk r
  | _ :: r => after lk r

def exitOf (cx : Ctx) (lk : Nat) : Exit :=
  if lk == cx.ovf then .abort else if lk == cx.stk then .stk else .goto lk

/-- One step of `run`: the leaves that end here, or the code and state to continue with (one
or two continuations: a conditional jump continues on both paths). -/
inductive Step where
  | done (ls : List (Leaf St))
  | cont (ks : List (List KD × St)) (ls : List (Leaf St))

/-- Execute one directive `d` (followed by `ds`) of `region` from state `s`. -/
def step (cx : Ctx) (region : List KD) (d : KD) (ds : List KD) (s : St) : CM Step :=
    match d with
    | .lbl lk =>
      if (cx.labels.get? lk).isSome then pure (.done [leaf s (exitOf cx lk)]) else pure (.cont [(ds, s)] [])
    | .data => throw "data in code"
    | .ins (.avx ..) _ => throw "vector instruction"
    | .ins (.regular _ _ op) lk =>
      match op with
      | .jcc cc _ => do
        let c ← condOf cc s.flags
        let nc ← lift (negC c)
        let (tk, tl) ← match ← assume s c with
          | none => pure ([], [])
          | some st =>
            if (cx.labels.get? lk).isSome then pure ([], [leaf st (exitOf cx lk)])
            else match after lk region with
            | some r => pure ([(r, st)], [])
            | none => pure ([], [leaf st (exitOf cx lk)])
        let fk ← match ← assume s nc with
          | none => pure []
          | some sf => pure [(ds, sf)]
        pure (.cont (tk ++ fk) tl)
      | .jmp _ =>
        if lk == 0 then throw "indirect jump"
        else if (cx.labels.get? lk).isSome then pure (.done [leaf s (exitOf cx lk)])
        else match after lk region with
          | some r => pure (.cont [(r, s)] [])
          -- a tail call (its arguments are read off the state by the check)
          | none => pure (.done [leaf s (.tail lk [])])
      | .ret => do
        let sp := getR s iRsp
        let (s, v) ← load cx s 64 sp
        let s := setR s iRsp (← lift (addk sp 8))
        pure (.done [leaf { s with retv := v } (.ret [])])
      | .ud2 => pure (.done [leaf s .unreach])
      | .call _ =>
        if lk == 0 then throw "indirect call" else do
          let i := s.nev
          let n ← arity cx i true
          let args ← callArgs cx s n argIdx
          let (s1, _) := ev s (.call lk args)
          let s1 ← lift (clobber cx s1 i)
          -- the safepoint label right after the call, if any
          let s1 ← match ds with
            | .lbl l :: _ =>
              match cx.maps.get? l with
              | some offs => do
                let vs ← CM.mapL offs fun l => match l with
                  | .slot o => lift (frameGet cx s1 o)
                  | .reg r =>
                    if memN savedIdx r then pure (getR s1 r)
                    else throw "a safepoint lists a register that the call clobbers"
                let rvs := offs.filterMap fun l => match l with
                  | .reg r => some (getR s1 r)
                  | .slot _ => none
                pure { s1 with refs := (i, vs) :: s1.refs, rrefs := (i, rvs) :: s1.rrefs }
              | none => pure s1
            | _ => pure s1
          pure (.cont [(ds, s1)] [])
      | .syscall => do
        let i := s.nev
        let n ← arity cx i false
        let nr ← match ← lift (constOf? (getR s iRax)) with
          | some nr => pure nr
          | none => throw "system call number not a constant"
        let args ← callArgs cx s n sysIdx
        let (s1, _) := ev s (.sys nr args)
        let s1 := setR s1 iRax (← lift (intern (.res i 0)))
        let s1 := setR s1 iRcx (← lift (intern (.res i 1)))
        let s1 := setR s1 11 (← lift (intern (.res i 2)))
        pure (.cont [(ds, { s1 with flags := .undef })] [])
      | op => do pure (.cont [(ds, ← exec cx s op)] [])

/-- Execute the pending paths `ks` (code and state each) of `region`; `acc` the leaves so far.
Each step takes one directive of the first path (explicit state passing; the fuel bounds the
total number of steps). -/
def runW (cx : Ctx) (region : List KD) : Nat → List (List KD × St) → List (Leaf St) → Tab →
    Except String (List (Leaf St)) × Tab
  | _, [], acc, t => (.ok acc, t)
  | 0, _ :: _, _, t => (.error "fuel", t)
  | _ + 1, ([], _) :: _, _, t => (.error "code falls off the end of its region", t)
  | f + 1, (d :: ds, s) :: ks, acc, t =>
    match (step cx region d ds s).go t with
    | (.ok (.done ls), t') => runW cx region f ks (ls ++ acc) t'
    | (.ok (.cont ks' ls), t') => runW cx region f (ks' ++ ks) (ls ++ acc) t'
    | (.error e, t') => (.error e, t')

/-- Execute the code `code` of `region` from state `s`. -/
def run (cx : Ctx) (region : List KD) (code : List KD) (s : St) : Tab →
    Except String (List (Leaf St)) × Tab :=
  runW cx region (8 * (region.length + 1) * (region.length + 1)) [(code, s)] []

/-- The initial state of a region: registers hold their entry atoms, except `%rsp`/`%rbp`
(frame base relative). -/
def init (cx : Ctx) : TM St := do
  let fb ← intern (.atom aFB)
  let rec regs : Nat → Nat → TM (List Nat)
    | 0, _ => pure []
    | n + 1, i => do
      let v ← if i == iRsp then (if cx.prologue then addk fb 8 else addk fb (M64 - cx.frameSize))
        else if i == iRbp then (if cx.prologue then intern (.atom aCallerFp) else pure fb)
        else intern (.atom i)
      pure (v :: (← regs n (i + 1)))
  pure { regs := RF.ofList 4 (← regs 16 0) }

end Scc.Be.X64Sym
