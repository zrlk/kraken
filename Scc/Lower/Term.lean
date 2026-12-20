import Scc.Frontend
import Scc.Lower.Builder
import Scc.Lower.DevMem
import Scc.Lower.Sum

/-!
# Lowering WeakCore terms to the IR

Each code block `f` becomes the IR function `Names.user f`.  A value of a
WeakCore type is its words in `TermRun`'s order (every variable is bound to a
type, for shape only, and a list of words; products are concatenated;
existential packages and index singletons are erased), except that a
locative is two words, `(base, offset)` (`Scc.Obj`, `Scc/LAYOUT.md`): the
lowering keeps, for every variable, its shape type and one IR operand per
word.  Values: a number is its 64-bit pattern, a `Ptr` (and a `ThreadId`) is
an object's base address, a `Loc` is a base and an offset word, and `null` is
0.

Memory follows the bipartite object layout: an object made by `new` or
`newBuf` has one header word, its scalar words at non-negative offsets from
its base and its trace (reference) words at negative ones; the layout map
`Obj.slots` sends each word of a cell's value to its region and index
(`cellAddrs`).  Stores write the words in the value's order, so the model's
unit order is kept.  An address derived from a base (`cellAddrs`) is used at
once and is never live across a call, so frames and the stack maps only ever
see bases.

Arguments and results are passed flattened, one IR argument per word (at most
`maxArgs`/`maxRets`; argument words past the target's registers go on the
stack, `IR.Core`'s calling convention; every `tail` stays a jump, the
emitters size argument areas so that it fits, `IR.StackMap.argAreas`).  A
spawned block takes at most
`maxSpawnArgs` words.  The output extern `print`, the machine externs `park`
and `unpark`, and `spawn` call the runtime (`Scc.Lower.Runtime`).

Every register that holds a word of a typed value is recorded by kind
(`markWords`): trace words in `Func.heapRegs`, the stack maps' heap lists,
and scalar words in `Func.scalarRegs`.

`Int` `+` is always a checked addition (`Inst.addChk`, the abort edge);
`Int` `-` is the saturating subtraction,
which is exactly WeakCore's truncated `Nat` subtraction.

This lowering is not verified; the certificates check its output.
-/

open CoreLang CoreTerm
open Scc.IR

namespace Scc.Lower

/-! ## Symbol names -/

namespace Names

/-- A WeakCore name as assembler-symbol characters: letters, digits and `_`
are kept, anything else (`'`, Greek letters) is `_u<hex>_`. -/
def mangle (s : String) : String :=
  String.join (s.toList.map fun c =>
    if (c.isAlphanum && c.toNat < 128) || c == '_' then c.toString
    else s!"_u{String.ofList (Nat.toDigits 16 c.toNat)}_")

/-- The IR function of code block `f`. -/
def user (f : String) : Sym := "wc_" ++ mangle f

def heap : Sym := "scc_rt_heap"
/-- The heap counter: the source units (`Frontend.words` of each object plus
one) allocated so far (`Runtime.allocF`, `Runtime.heapCells`), which is also
the arena's cursor in 16-byte cells. -/
def heapUse : Sym := "scc_rt_heap_use"
/-- The pinned region (TCBs): a separate `.bss` range, so "pinned" is a
property of the address. -/
def pinned : Sym := "scc_rt_pinned"
/-- The pinned region's bump cursor. -/
def pinnedNext : Sym := "scc_rt_pinned_next"
/-- The shared stack pool (only stack contents live there). -/
def stacks : Sym := "scc_rt_stacks"
/-- The pool's bump cursor (bytes of the pool handed out so far). -/
def stackNext : Sym := "scc_rt_stack_next"
/-- The spin lock of the pool's free arrays. -/
def stackLock : Sym := "scc_rt_stack_lock"
/-- The free counts, one word per size class. -/
def stackFreeN : Sym := "scc_rt_stack_free_n"
/-- The free arrays of all size classes, one after the other. -/
def stackFree : Sym := "scc_rt_stack_free"
def stackTake : Sym := "scc_rt_stack_take"
def stackRelease : Sym := "scc_rt_stack_release"
/-- The single exit of `stackTake`: a `nop` reached with the range's base and
size in the first two argument registers, after the range is taken. -/
def takeSite : Sym := "scc_rt_take_site"
/-- The first instruction of `stackRelease`: a `nop` reached with the range's
base and size in the first two argument registers, before the range is
given back. -/
def releaseSite : Sym := "scc_rt_release_site"
def grow : Sym := "scc_rt_grow"
/-- The number of threads spawned so far (successful or not). -/
def nthreads : Sym := "scc_rt_nthreads"
/-- `scc_rt_thread_reserve()`: count a spawn and return its thread index;
abort `threads` past `Layout.maxThreads`. -/
def threadReserve : Sym := "scc_rt_thread_reserve"
def sigign : Sym := "scc_rt_sigign"
def alloc : Sym := "scc_rt_alloc"
def threadInit : Sym := "scc_rt_thread_init"
def print : Sym := "scc_rt_print"
def park : Sym := "scc_rt_park"
def unpark : Sym := "scc_rt_unpark"
def abort : Sym := "scc_rt_abort"
def start : Sym := "scc_rt_start"
def mainThread : Sym := "scc_rt_main"
/-- The thread entry trampoline for spawns of block `f`. -/
def thread (f : String) : Sym := "scc_rt_thr_" ++ mangle f
def abortMsg (k : AbortKind) : Sym := s!"scc_rt_msg{k.code}"
/-- The abort routine of kind `k`: its message, then `exit_group(101)`. -/
def abortKind (k : AbortKind) : Sym := s!"scc_rt_abort_{k.name}"
/-- The label on the `exit_group(101)` trap instruction of `abortKind k`
(the AArch64 `svc` / x64 `syscall` itself, not the routine's entry): the
abort outcome of kind `k` is the execution reaching this instruction. -/
def abortExit (k : AbortKind) : Sym := s!"scc_rt_abort_{k.name}_exit"
/-- The allocator for thread control blocks (aborts with `AbortKind.threads`). -/
def allocTcb : Sym := "scc_rt_alloc_tcb"
/-- `--host raw`: the kernel's device-memory creation (WeakCore's `devNew`, `Scc.Lower.DevMem`):
`(device handle, bytes, alignment)`, the memory's address or 0 (kernel routine slot 14). -/
def devmemCreate : Sym := "scc_rt_devmem_create"
/-- `--host raw`: the kernel's device-memory mapping for a device's DMA (WeakCore's `devMap`):
`(device handle, base)`, the bus word or 0 (kernel routine slot 15). -/
def devmemMap : Sym := "scc_rt_devmem_map"
/-- `--host raw`: the kernel's device-memory unmapping (WeakCore's `devUnmap`): `(device handle,
bus word)` (kernel routine slot 16). -/
def devmemUnmap : Sym := "scc_rt_devmem_unmap"
/-- `--host raw`: handler binding's `rebind` (kernel routine slot 17). -/
def rebind : Sym := "scc_rt_rebind"
/-- `--host raw`: the lending routines (WeakCore's lending operations, `Scc.Lower.DevMem`,
"Lending"), kernel routine slots 18-23. -/
def lnTry : Sym := "scc_rt_ln_try"
def lnNew : Sym := "scc_rt_ln_new"
def lend : Sym := "scc_rt_lend"
def lendTry : Sym := "scc_rt_lend_try"
def takeBack : Sym := "scc_rt_take_back"
def devMapO : Sym := "scc_rt_devmap_o"

end Names

/-! ## Values -/

/-- A variable: its shape type and one operand per word. -/
abbrev Env := List (String × Ty × List Operand)

/-- What the term lowering knows about the program. -/
structure Ctx where
  prog : Prog
  externs : List (String × Frontend.Extern)
  /-- The block being lowered. -/
  fn : String
  /-- The object header's configuration. -/
  obj : ObjLayout := {}
  /-- The removed stack depth counter, kept until its proofs go: the
  program lowering (`lowerWithMarks`) always lowers with `none`, a plain call
  per call of a code block.  With `some n` (no longer used), a call of a
  code block bumps the thread's depth word (`Tcb.depth`) around the call and
  aborts with `AbortKind.stack` when the new depth would exceed `n`
  (`callBlock`). -/
  frames : Option Nat := none

/-- The refusal of a type with no runtime layout.  A niche sum of more than `Obj.nicheArmsMax`
arms is named: its payload-free arms' words would reach the header test's floor `2^8`
(`Obj.bigNiche`, `Scc/LAYOUT.md` §8). -/
def layoutErr (t : Ty) : String :=
  match Obj.bigNiche t with
  | some k => s!"a niche sum of {k} arms is refused (at most {Obj.nicheArmsMax}: a payload-free arm's word is its index, and must not pass the header test)"
  | none => s!"no runtime layout for type {repr t}"

/-- The refusal of a zero value (`zero`, `newBuf`) of a type holding a niche sum whose zero
word is not 0: its zero arm is not arm 0 (`TermRun.zeroWords`), and the lowering zero-fills
(`Sum.zeroIsZero`). -/
def zeroErr (t : Ty) : String :=
  s!"a zero value of a sum whose zero word is not 0 is not lowered yet (the zero arm is not its first arm): {repr t}"

/-- Words of a value of type `t` (`Obj.valWords`: a locative is two). -/
def words (t : Ty) : B Nat :=
  match Obj.valWords t with
  | some n => pure n
  | none => throw (layoutErr t)

/-- `(n, m)` of a fragment type. -/
def regOf (t : Ty) : B (Nat × Nat) :=
  match Obj.regOf t with
  | some r => pure r
  | none => throw (layoutErr t)

/-- The header counts of an object or array element of type `t`
(`Obj.counts`: its regions with their alignment gaps, so that the size
`1 + len·(n + m)` covers the gaps).  The accesses use `regOf`'s layout, so a
type on which the two differ (one with a 16-byte pair) is refused until the
lowering places pairs. -/
def countsOf (o : ObjLayout) (t : Ty) : B (Nat × Nat) := do
  let r ← regOf t
  match Obj.counts o t with
  | some c => if c == r then pure c else
      throw s!"a type with a 16-byte pair is not lowered yet: {repr t}"
  | none => throw (layoutErr t)

/-- Why `Obj.header0` gives no header: an array of zero-width elements (refused so that every
header passes the header test, `Scc/LAYOUT.md` §8), or a count that does not fit its field. -/
def headerErr (k : Obj.HeaderKind) (n m : Nat) : String :=
  if k == .array && n + m == 0 then
    "an array of zero-width elements is refused: its header would not be self-identifying"
  else s!"an object of {n} scalar and {m} trace words does not fit the header"

/-- The header word (length 0) of kind `k` for counts `(n, m)`. -/
def header (o : ObjLayout) (k : Obj.HeaderKind) (n m : Nat) : B Nat :=
  match Obj.header0 o k n m with
  | some h => pure h
  | none => throw (headerErr k n m)

def lookupV (env : Env) (x : String) : B (Ty × List Operand) :=
  match env.find? (·.1 == x) with
  | some (_, t, ws) => pure (t, ws)
  | none => throw s!"unbound variable '{x}'"

def evalAt (env : Env) : At → B (Ty × List Operand)
  | .var x => lookupV env x
  | .lit n =>
      if n ≥ 2 ^ 64 then throw s!"the literal {n} does not fit in 64 bits"
      else pure (.intS (.lit n), [imm n])
  | .unit => pure (.unit, [])

def one (ws : List Operand) (what : String) : B Operand :=
  match ws with
  | [w] => pure w
  | _ => throw s!"{what}: expected one word, got {ws.length}"

def evalOne (env : Env) (a : At) (what : String) : B Operand := do
  one (← evalAt env a).2 what

/-- The element (mode, type) of a buffer type. -/
def bufElem : Ty → Option (Mode × Ty)
  | .refine (.loc μ (.array _ u)) _ => some (μ, u)
  | .loc μ (.array _ u) => some (μ, u)
  | _ => none

def needSome {α : Type} (o : Option α) (msg : String) : B α :=
  match o with
  | some a => pure a
  | none => throw msg

/-- A register holding operand `o` (a move for an immediate). -/
def inReg (o : Operand) (hint : String := "t") : B Reg :=
  match o with
  | .reg r => pure r
  | .imm _ => do let d ← fresh hint; emit (.mov d o); pure d

/-- `base + k·8` as an address. -/
def wordAddr (base : Reg) (k : Nat) (off : Int := 0) : Addr := ⟨base, off + 8 * k⟩

/-- Record the kind of every register among `ws`, the words of a value of
type `t`: those of trace words (references, locative bases, `ThreadId`s) in
`Func.heapRegs`, for the stack maps; the others (a locative's offset word,
scalars) in `Func.scalarRegs`.  Exact: the words must match `Obj.traceMask t`
one for one. -/
def markWords (t : Ty) (ws : List Operand) : B Unit := do
  let bs ← needSome (Obj.traceMask t) s!"no runtime layout for type {repr t}"
  if bs.length != ws.length then
    throw s!"{ws.length} words for a value of {bs.length} words (type {repr t})"
  for (b, w) in bs.zip ws do
    match w with
    | .reg r => if b then markHeap r else markScalar r
    | .imm _ => pure ()

/-- A reference value's `(base, offset word)`: a `Ptr` is its base (offset
0), a `Loc` its two words. -/
def refOf (ws : List Operand) (what : String) : B (Operand × Operand) :=
  match ws with
  | [p] => pure (p, imm 0)
  | [b, o] => pure (b, o)
  | _ => throw s!"{what}: expected a reference, got {ws.length} words"

/-- A lending routine's `(device handle, count)` or `(token, count)` argument: two words. -/
def lendPair (env : Env) (a : At) (what : String) : B (Operand × Operand) := do
  let (_, ws) ← evalAt env a
  match ws with
  | [h, k] => pure (h, k)
  | _ => throw s!"{what}: expected two words, got {ws.length}"

/-- The header of a lendable buffer of `k` cells of `τ` at `b - 8`, stored after its creation
and after each take-back (`Scc.Lower.DevMem`, "Lending"): the header `newBuf` would give, with
`k` in its length field. `τ` must be a one-word scalar cell, so the header is at `b - 8` under
either header placement (`Scc/LAYOUT.md` §2) and the cells are `k` words from `b`. -/
def lendHeader (o : ObjLayout) (τ : Ty) (b : Reg) (k : Operand) : B Unit := do
  let (en, em) ← countsOf o τ
  unless en == 1 && em == 0 do
    throw s!"a lendable buffer holds one-word scalar cells only, not {repr τ}"
  let h ← header o .array en em
  let kl ← binR .shl k (imm (Obj.lenShift o)) "len"
  let hw ← binR .or kl (imm h) "hdr"
  emit (.store .plain .w64 ⟨b, -8⟩ hw)

/-- `a + b` on offset words, folding immediates. -/
def offAdd (a b : Operand) : B Operand :=
  match a, b with
  | .imm x, .imm y => pure (.imm (x + y))
  | .imm x, o | o, .imm x => if x == 0 then pure o else binR .add a b "off"
  | _, _ => binR .add a b "off"

/-- `i · c` on offset words, folding immediates. -/
def offMul (i : Operand) (c : Nat) : B Operand :=
  match i with
  | .imm x => pure (.imm (x * UInt64.ofNat c))
  | _ => if c == 0 then pure (imm 0) else binR .mul i (imm c) "off"

/-- Whether `d` is a signed 32-bit number: an x86-64 memory operand's `disp32`. A displacement
outside it cannot be encoded (`Scc.Emit.X64.checkDisp32` refuses such an address). -/
def disp32 (d : Int) : Bool := decide (-2 ^ 31 ≤ d) && decide (d < 2 ^ 31)

/-- `cellAddrs`' addresses for a constant offset whose halves `sb` and `tb` do not fold into
the displacements (some displacement would not be a `disp32`): the scalar words through a
register holding `b + sb`, the trace words through one holding `b − tb`. -/
def cellAddrsBig (b : Reg) (sb tb : Nat) (bias : Int) (sl : List (Bool × Nat)) : B (List Addr) := do
  let sbase ← if sl.any (!·.1) then inReg (← binR .add (.reg b) (imm sb) "sb") else pure b
  let tbase ← if sl.any (·.1) then inReg (← binR .sub (.reg b) (imm tb) "tb") else pure b
  pure (sl.map fun (tr, i) => if tr then ⟨tbase, -(bias + 8 * i)⟩ else ⟨sbase, 8 * i⟩)

/-- The addresses of the words with layout slots `sl` in the cell at base register `b` and
constant offset word `w`, the offset folded into the displacements: scalar word `i` at
`b + lo(w) + 8·i`, trace word `j` at `b − hi(w) − bias − 8·j`. -/
def immAddrs (b : Reg) (bias : Int) (w : UInt64) (sl : List (Bool × Nat)) : List Addr :=
  let sb : Int := w.toNat % 2 ^ Obj.halfBits
  let tb : Int := w.toNat / 2 ^ Obj.halfBits
  sl.map fun (tr, i) => if tr then ⟨b, -(bias + tb + 8 * i)⟩ else ⟨b, sb + 8 * i⟩

/-- `cellAddrs` at a constant offset word `w`: `immAddrs` when every displacement is then a
`disp32`, else the halves in registers (`cellAddrsBig`): a slot 2 GiB or more into an object. -/
def cellAddrsImm (b : Reg) (bias : Int) (w : UInt64) (sl : List (Bool × Nat)) : B (List Addr) :=
  if (immAddrs b bias w sl).all (fun a => disp32 a.disp) then pure (immAddrs b bias w sl)
  else cellAddrsBig b (w.toNat % 2 ^ Obj.halfBits) (w.toNat / 2 ^ Obj.halfBits) bias sl

/-- The address of each word of a value of type `u` in the cell at locative
`(base, off)`, in value order (`Obj.slots`): scalar word `i` at
`base + lo(off) + 8·i`, trace word `j` at `base − hi(off) − traceBias − 8·j`.
A constant offset folds into the displacements when every displacement is then a `disp32`;
otherwise its halves are added in registers (`cellAddrsImm`). -/
def cellAddrs (o : ObjLayout) (base off : Operand) (u : Ty) : B (List Addr) := do
  let sl ← needSome (Obj.slots u 0 0) s!"no runtime layout for type {repr u}"
  let b ← inReg base "base"
  let bias := Obj.traceBias o
  match off with
  | .imm w => cellAddrsImm b bias w sl
  | .reg _ =>
      let sbase ← if sl.any (!·.1) then do
          let lo ← fresh "lo"
          emit (.ext false .w32 lo off)
          inReg (← binR .add (.reg b) (.reg lo) "sb")
        else pure b
      let tbase ← if sl.any (·.1) then do
          let hi ← binR .lshr off (imm Obj.halfBits) "hi"
          inReg (← binR .sub (.reg b) hi "tb")
        else pure b
      pure (sl.map fun (tr, i) => if tr then ⟨tbase, -(bias + 8 * i)⟩ else ⟨sbase, 8 * i⟩)

/-- Load a value at the given word addresses. -/
def loadAt (o : Order) (as : List Addr) (hint : String) : B (List Operand) :=
  as.mapM fun a => do
    let d ← fresh hint
    emit (.load o .w64 d a)
    pure (Operand.reg d)

/-- A compare-and-swap of the one-word value of type `u` in the cell at
`(base, off)`: `e` to `n`, acquire-release (`Inst.cas`). The word read goes to a
fresh scalar register (it is only compared, never kept). -/
def casPlain (o : ObjLayout) (base off : Operand) (u : Ty) (e n : Operand) : B Reg := do
  let a ← match ← cellAddrs o base off u with
    | [a] => pure a
    | _ => throw "cas: not a one-word cell"
  let d ← fresh "casold"
  emit (.cas d a e n)
  markScalar d
  pure d

/-- Store a value's words at the given word addresses, in value order. -/
def storeAt (o : Order) (as : List Addr) (ws : List Operand) : B Unit := do
  if as.length != ws.length then
    throw s!"store: {ws.length} words for a cell of {as.length}"
  for (a, w) in as.zip ws do
    emit (.store o .w64 a w)

/-- The locative of slot `i` of the buffer at `(base, off)` with element
type `u`: the offset advances by `i` element strides (`Obj.stride`). -/
def slotLoc (base off i : Operand) (u : Ty) : B (Operand × Operand) := do
  let (n, m) ← regOf u
  pure (base, ← offAdd off (← offMul i (Obj.stride n m)))

/-! ## Mixed locatives: `(base, sOff, tOff)`

A locative to a mixed pointee (scalar and trace words; `Obj.locMixed`) is three words: its base and
one 64-bit byte offset per region, so neither region is limited to 4 GiB.  Every other locative
keeps the packed offset word, and its code is unchanged.  The kind is static: a value of three
words in a reference position is a mixed locative, and `fld` only narrows. -/

/-- A mixed locative's words `(base, sOff, tOff)`, if `ws` has three. -/
def ref3? (ws : List Operand) : Option (Operand × Operand × Operand) :=
  match ws with
  | [b, so, to] => some (b, so, to)
  | _ => none

/-- The register and displacement that reach a region of the cell at base register `b` and byte
offset `off` (`sub`: the trace region, below the base).  A constant offset below 2^30 folds into
the displacement, so that every displacement stays well inside a signed 32-bit field (x86-64's
disp32); a larger one, or a run-time one, is added to (subtracted from) the base in a register.
`used`: the value has words in that region (else nothing is emitted). -/
def regionBase (b : Reg) (sub : Bool) (off : Operand) (used : Bool) : B (Reg × Int) :=
  match off with
  | .imm w =>
      if w.toNat < 2 ^ 30 then pure (b, if sub then -(w.toNat : Int) else w.toNat)
      else regionAdd b sub off used
  | .reg _ => regionAdd b sub off used
where
  regionAdd (b : Reg) (sub : Bool) (off : Operand) (used : Bool) : B (Reg × Int) :=
    if used then do
      let r ← inReg (← binR (if sub then .sub else .add) (.reg b) off (if sub then "tb" else "sb"))
      pure (r, 0)
    else pure (b, 0)

/-- The address of each word of a value of type `u` in the cell at the mixed locative
`(base, sOff, tOff)`, in value order (`Obj.slots`): scalar word `i` at `base + sOff + 8·i`, trace
word `j` at `base − tOff − traceBias − 8·j`.  Constant offsets below 2^30 fold into the
displacements. -/
def cellAddrs3 (o : ObjLayout) (base so to : Operand) (u : Ty) : B (List Addr) := do
  let sl ← needSome (Obj.slots u 0 0) s!"no runtime layout for type {repr u}"
  let b ← inReg base "base"
  let bias := Obj.traceBias o
  let (sbase, sd) ← regionBase b false so (sl.any (!·.1))
  let (tbase, td) ← regionBase b true to (sl.any (·.1))
  pure (sl.map fun (tr, i) => if tr then ⟨tbase, td - (bias + 8 * i)⟩ else ⟨sbase, sd + 8 * i⟩)

/-- The mixed locative of slot `i` of the buffer at `(base, sOff, tOff)` with element type `u`:
each offset advances by `i` times the element's words in its region. -/
def slotLoc3 (base so to i : Operand) (u : Ty) : B (Operand × Operand × Operand) := do
  let (n, m) ← regOf u
  pure (base, ← offAdd so (← offMul i (8 * n)), ← offAdd to (← offMul i (8 * m)))

/-- `x · 2^32` on offset words, folding immediates. -/
def offHi (x : Operand) : B Operand :=
  match x with
  | .imm v => pure (.imm (v <<< 32))
  | _ => binR .shl x (imm Obj.halfBits) "hi"

/-- The words of a locative of mode `μ` to `c` at base `b` and byte offsets `(so, to)`: three
words if `c` is mixed, else the packed form: a scalar-only (or empty) pointee's offset word is
`so`, a trace-only pointee's is `to · 2^32` (both halves below 2^32: an object is below 4 GiB, as
the runtime's allocator enforces until the packed form goes). -/
def locWords (μ : Mode) (c : Ty) (b so to : Operand) : B (List Operand) :=
  if Obj.locMixed μ c then pure [b, so, to]
  else do
    let (_, m) ← regOf c
    if m == 0 then pure [b, so] else pure [b, ← offHi to]

/-- The words of a locative of mode `μ` to `c` reached by `fld` from a packed one (`(base, off)`):
the same two words, or, when `c` is mixed (a field of a `Ptr`'s record; a non-mixed pointee has no
mixed field), `(base, lo(off), hi(off))`, whose offset is then a constant. -/
def locOf2 (μ : Mode) (c : Ty) (base off : Operand) : B (List Operand) :=
  if Obj.locMixed μ c then
    match off with
    | .imm w => pure [base, .imm (w &&& 0xffffffff), .imm (w >>> 32)]
    | .reg _ => throw "fld: a mixed field of a packed locative at a run-time offset"
  else pure [base, off]

/-- `fld i` on the mixed locative `(b, so, to)` to the pair `c1 × c2` (`TermRun`'s field step):
field 0 at the same offsets, field 1 past `c1`'s words in each region; the result narrows to
the field's kind (`locWords`). -/
def fld3 (μ : Mode) (i : Nat) (b so to : Operand) (c1 c2 : Ty) : B (Ty × List Operand) :=
  if i == 0 then do pure (.loc μ c1, ← locWords μ c1 b so to)
  else do
    let (n, m) ← regOf c1
    pure (.loc μ c2, ← locWords μ c2 b (← offAdd so (imm (8 * n))) (← offAdd to (imm (8 * m))))

/-! ## Device registers -/

/-- A fresh device register holding the register word `r` (`Func.devRegs`): its one definition. -/
def devReg (r : Operand) : B Reg := do
  let dv ← fresh "dev"
  emit (.mov dv r)
  markScalar dv
  markDev dv
  pure dv

/-- The IR order of a device access of WeakCore order `mo`. -/
def devOrder : Mo → Order
  | .plain => .plain
  | .acq => .acq
  | .rel => .rel

/-! ## Device-memory cells (`Scc.Lower.DevMem`)

A `Ptr dev τ` is the cells' address, one word, and a `Loc dev τ` is `(base, offset)`: the base is
the address the creation returned, unchanged (a trace word, as every `Ptr`: there is no collector,
`--gc none`, so nothing reads it as a heap reference, and a collector must skip the device-memory
pool), and the byte offset is in the scalar word, a constant or, for a slot at a run-time index, a
register (`devSlot`). Each access forms its address in a fresh cell register (`Func.cellRegs`, its
one definition, scalar) right before it, and makes one access of exactly its width per cell
(`Scc.Lower.Device`, "Single-width cells"). -/

/-- A fresh cell register holding the device-memory address `base`, or `base + off`
(`Func.cellRegs`): its one definition. -/
def cellReg (base : Operand) (off : Option Operand := none) : B Reg := do
  let c ← fresh "cell"
  match off with
  | some o => emit (.bin .add c base o)
  | none => emit (.mov c base)
  markScalar c
  markCell c
  pure c

/-- The cells of a value of type `u` at the device-memory locative `(base, off)`, and the fresh cell
register they are reached through: with a constant offset, the register holds `base` and the cells
are at their offsets in the slot (`DevMem.cellsAt`); with a register offset, it holds
`base + off` and the cells are at their offsets from the value's first cell (`DevMem.relCells`,
refused when those depend on the value's place in its slot). -/
def devCells (base off : Operand) (u : Ty) (what : String) : B (Reg × List (Nat × Width)) := do
  match off with
  | .imm w =>
      let cs ← needSome (DevMem.cellsAt w.toNat u)
        s!"{what}: device memory holds only 8/16/32/64-bit integer cells and records of them, not {repr u}"
      -- a slot at 2 GiB or more into the buffer: the register holds `base + off` and the cells
      -- are at their offsets from it, so that every displacement is a `disp32`
      if cs.all (fun c => disp32 c.1) then do
        let c ← cellReg base
        pure (c, cs)
      else do
        let c ← cellReg base (some (imm w.toNat))
        pure (c, cs.map fun (d, wd) => (d - w.toNat, wd))
  | .reg _ =>
      let cs ← needSome (DevMem.relCells u)
        s!"{what}: at a run-time device-memory offset, the cells of {repr u} are not at fixed places"
      pure (← cellReg base off, cs)

/-- Load a value of type `u` from device memory at `(base, off)`: one load per cell, each at its
width (zero-extended, the `fix` representation), through one fresh cell register. -/
def devLoad (o : Order) (base off : Operand) (u : Ty) (hint : String) : B (List Operand) := do
  let (c, cs) ← devCells base off u "load"
  cs.mapM fun (d, w) => do
    let v ← fresh hint
    emit (.load o w v ⟨c, (d : Int)⟩)
    pure (Operand.reg v)

/-- Store the words `vs` of a value of type `u` to device memory at `(base, off)`: one store per
cell, each at its width, in value order, through one fresh cell register. -/
def devStore (o : Order) (base off : Operand) (u : Ty) (vs : List Operand) : B Unit := do
  let (c, cs) ← devCells base off u "store"
  if cs.length != vs.length then
    throw s!"store: {vs.length} words for {cs.length} device-memory cells"
  for ((d, w), v) in cs.zip vs do
    emit (.store o w ⟨c, (d : Int)⟩ v)

/-- The locative of slot `i` of the device buffer at `(base, off)` with element type `u`
(`DevMem`, "Arrays"): `(base, off + i · stride u)`, the base unchanged and the byte offset a
constant or a register (the scalar word; its trace half is 0). The address is formed only at
each access (`devCells`). No bounds check: WeakCore's checker accepts `b[i]` only when `i < k` is
provable. -/
def devSlot (base off i : Operand) (u : Ty) : B (List Operand) := do
  let st ← needSome (DevMem.stride u)
    s!"b[i]: device memory holds only 8/16/32/64-bit integer cells and records of them, not {repr u}"
  pure [base, ← offAdd off (← offMul i st)]

/-- Field `i` of the device-memory pair `c1 × c2` at `(base, off)` (cells laid out flat over the
root's leaves, `DevMem`): field 0 at the same offset; field 1 at `DevMem.fld1At` for a constant
offset, or `DevMem.relFld1` bytes further for a register offset. -/
def devFld (i : Nat) (base off : Operand) (c1 c2 : Ty) : B (Ty × List Operand) := do
  if i == 0 then return (.loc .dev c1, [base, off])
  let bad := s!"fld: not a device-memory cell: {repr (Ty.prod c1 c2)}"
  match off with
  | .imm w => pure (.loc .dev c2, [base, imm (← needSome (DevMem.fld1At w.toNat c1 c2) bad)])
  | .reg _ =>
      let d ← needSome (DevMem.relFld1 c1 c2)
        s!"fld: at a run-time device-memory offset, the fields of {repr (Ty.prod c1 c2)} are not at fixed places"
      pure (.loc .dev c2, [base, ← offAdd off (imm d)])

/-- What the non-null branch of `ifnull` binds for `a : t` with word `p`: as TermRun's `tstep`, the
same word, `Ptr μ u` for `t = Ptr? μ u`; for a device array `Ptr? dev Array[n] u`, the device
buffer `{Loc dev Array[n] u | ini ≥ n}` (WeakCore's checker), the locative `(p, 0)`. -/
def ifnullBind (t : Ty) (p : Operand) : B (Ty × List Operand) :=
  match t with
  | .ptrOpt .dev (.array n u) => pure (.refine (.loc .dev (.array n u)) (.ini n), [p, imm 0])
  | .ptrOpt μ u => pure (.ptr μ u, [p])
  | _ => throw "ifnull: not a nullable reference"

/-! ## Fixed-width arithmetic

A `fix sg w` value is held as its `w`-bit pattern, zero-extended to 64 bits
(`TermRun.fmask`); operations compute on 64 bits and mask back. -/

def toWidth : Wd → Width
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64

/-! ## Windows -/

/-- The words of a window operation's argument `((window, length), offset)`, each in a register. -/
def winRegs (env : Env) (a : At) (what : String) : B (Reg × Reg × Reg) := do
  let (_, ws) ← evalAt env a
  match ws with
  | [b, len, o] => pure (← inReg b "wbase", ← inReg len "wlen", ← inReg o "woff")
  | _ => throw s!"{what}: expected a window, its length and an offset, got {ws.length} words"

/-- **A checked read** of width `w` and order `mo` at offset `o` of the window `(b, len)`
(WeakCore's `winOk`, `winRd`): the bounds check of an indexed access (`Device.boundsBlocks`: size and
alignment `w` bytes, on the offset), then, on its success path only, one device access through a
fresh device register (the check's address, its one definition); the flag and the value. The
failure path makes no access and gives flag 0 and value 0. -/
def winRead (b len o : Reg) (w : Wd) (mo : Mo) : B (Reg × Reg) := do
  let (dv, t, f, v) := (← fresh "dev", ← fresh "chk", ← fresh "flag", ← fresh "wv")
  for r in [dv, t, f, v] do markScalar r
  markDev dv
  let (l, ok, fail, join) :=
    (← freshLabel "rd", ← freshLabel "rdok", ← freshLabel "rdfail", ← freshLabel "rdjoin")
  placeBlocks (Device.boundsBlocks l b len o dv t (toWidth w) ok fail)
  startBlock ok
  emit (.load (devOrder mo) (toWidth w) v ⟨dv, 0⟩)
  emit (.mov f (imm 1))
  terminate (.jmp join)
  startBlock fail
  emit (.mov f (imm 0))
  emit (.mov v (imm 0))
  terminate (.jmp join)
  startBlock join
  pure (f, v)

/-- Zero-extend the low `w` bits (`fmask`). -/
def mask (w : Wd) (a : Operand) : B Operand := do
  if w == .w64 then pure a
  else do let d ← fresh "m"; emit (.ext false (toWidth w) d a); pure (.reg d)

/-- Sign-extend the low `w` bits (`fval` as a 64-bit pattern). -/
def sext (w : Wd) (a : Operand) : B Operand := do
  if w == .w64 then pure a
  else do let d ← fresh "s"; emit (.ext true (toWidth w) d a); pure (.reg d)

/-- The value of an operand as a signed or unsigned 64-bit word. -/
def fval (sg : Bool) (w : Wd) (a : Operand) : B Operand :=
  if sg then sext w a else pure a

def fop (sg : Bool) (w : Wd) (o : FOp) (x y : Operand) : B Operand := do
  match o with
  | .add => mask w (← binR .add x y)
  | .sub => mask w (← binR .sub x y)
  | .mul => mask w (← binR .mul x y)
  | .and => binR .and x y
  | .or => binR .or x y
  | .xor => binR .xor x y
  | .div =>
      if sg then mask w (← binR .sdiv (← sext w x) (← sext w y))
      else binR .udiv x y
  | .rem =>
      if sg then mask w (← binR .srem (← sext w x) (← sext w y))
      else binR .urem x y
  | .shl =>
      let amt ← binR .and y (imm (w.bits - 1))
      mask w (← binR .shl x amt)
  | .shr =>
      let amt ← binR .and y (imm (w.bits - 1))
      if sg then mask w (← binR .ashr (← sext w x) amt)
      else binR .lshr x amt

def fcmp (sg : Bool) (w : Wd) (o : FCmp) (x y : Operand) : B Operand := do
  let x ← fval sg w x
  let y ← fval sg w y
  let c : Cond := match o, sg with
    | .eq, _ => .eq | .ne, _ => .ne
    | .lt, true => .slt | .lt, false => .ult
    | .le, true => .sle | .le, false => .ule
  let d ← fresh "c"
  emit (.setc c d x y)
  pure (.reg d)

def fop1 (w : Wd) (o : FOp1) (x : Operand) : B Operand := do
  match o with
  | .not => binR .xor x (.imm (if w == .w64 then UInt64.ofNat (2 ^ 64 - 1) else UInt64.ofNat (2 ^ w.bits - 1)))
  | .neg => do let d ← fresh "n"; emit (.un .neg d x); mask w (.reg d)

/-- `cvt`: read the source as `TermRun.srcVal` does (a `fix` by its value,
anything else by its bits) and wrap to `w` bits. -/
def cvt (src : Ty) (w : Wd) (x : Operand) : B Operand := do
  let v ← match src with
    | .fix sg w' => fval sg w' x
    | _ => pure x
  mask w v

/-- The bit position of lane `j mod lanes` of width `w`. -/
def laneShift (w : Wd) (j : Operand) : B Operand := do
  let jj ← binR .and j (imm (w.lanes - 1))
  binR .mul jj (imm w.bits)

def lane (w : Wd) (x j : Operand) : B Operand := do
  let sh ← laneShift w j
  mask w (← binR .lshr x sh)

def setLane (w : Wd) (x j v : Operand) : B Operand := do
  let sh ← laneShift w j
  let m : Operand := .imm (if w == .w64 then UInt64.ofNat (2 ^ 64 - 1) else UInt64.ofNat (2 ^ w.bits - 1))
  let hole ← binR .shl m sh
  let nhole ← fresh "nh"
  emit (.un .not nhole hole)
  let cleared ← binR .and x (.reg nhole)
  let vm ← mask w v
  let vs ← binR .shl vm sh
  binR .or cleared vs

def bitOp : BitOp → B BinOp
  | .and => pure .and | .or => pure .or | .xor => pure .xor
  | .shl => pure .shl | .shr => pure .lshr
  | .wadd => pure .add | .wsub => pure .sub | .wmul => pure .mul | .mulhi => pure .umulh
  | .msb16 => throw "bits msb16 is not supported"

def bit1Op : BitOp1 → UnOp
  | .not => .not | .ctz => .ctz | .popcnt => .popcnt

/-! ## Operations -/

/-- Call a block (or an extern) with flattened arguments; `n` result words. -/
def callBlock (cx : Ctx) (f : String) (args : List Operand) (nres : Nat) : B (List Operand) := do
  match cx.externs.find? (·.1 == f) with
  | some (_, .print) =>
      -- (((b, o), m), n): write min(n, 8·m) bytes from the slice's first
      -- byte, at b + lo(o) (bytes are scalars: element layout (1, 0)).
      match args with
      | [b, o, m, n] =>
          let s ← match o with
            | .imm w => offAdd b (.imm (w % (2 ^ 32 : Nat).toUInt64))
            | .reg _ => do
                let lo ← fresh "lo"
                emit (.ext false .w32 lo o)
                binR .add b (.reg lo) "s"
          let cap ← binR .mul m (imm 8) "cap"
          let k ← fresh "k"
          emit (.select .ult k n cap n cap)
          emit (.call [] Names.print [s, .reg k])
          pure []
      | _ => throw "print: unexpected argument shape"
  | none =>
      if args.length > maxArgs then
        throw s!"call of '{f}': {args.length} argument words (at most {maxArgs})"
      if nres > maxRets then
        throw s!"call of '{f}': {nres} result words (at most {maxRets})"
      let ds ← (List.range nres).mapM fun _ => fresh "r"
      match cx.frames with
      | none => emit (.call ds (Names.user f) args)
      | some fr =>
        -- The depth counter: `d + 1 > fr` aborts (stack); else the call runs
        -- at depth `d + 1` and the depth is `d` again after it.  Only the
        -- owning thread accesses its TCB's counter (plain accesses), and the
        -- thread pointer is read again after the call, so only `d` (a
        -- scalar) is live across it.
        let tp ← fresh "tp"
        emit (.getTp tp)
        let d ← fresh "depth"
        emit (.load .plain .w64 d ⟨tp, Tcb.depth⟩)
        markScalar d
        let d1 ← binR .add (.reg d) (imm 1) "depth"
        let ldeep ← freshLabel "deep"
        let lcall ← freshLabel "call"
        terminate (.br .ugt d1 (imm fr) ldeep lcall)
        startBlock ldeep
        emit (.call [] Names.abort [imm AbortKind.stack.code])
        terminate .unreachable
        startBlock lcall
        emit (.store .plain .w64 ⟨tp, Tcb.depth⟩ d1)
        emit (.call ds (Names.user f) args)
        let tp2 ← fresh "tp"
        emit (.getTp tp2)
        emit (.store .plain .w64 ⟨tp2, Tcb.depth⟩ (.reg d))
      pure (ds.map .reg)

/-- The layout of a spawned thread's TCB with argument type `T`: the TCB's
fields are its first scalar words, the argument's scalar words follow them
and its trace words form the TCB's trace region (`Obj.slots` from scalar
index `Tcb.size / 8`).  Returns the header and the argument words' slots. -/
def tcbLayout (o : ObjLayout) (T : Ty) : B (Nat × List (Bool × Nat)) := do
  let sl ← needSome (Obj.slots T (Tcb.size / 8) 0) s!"no runtime layout for type {repr T}"
  let n := Tcb.size / 8 + sl.countP (!·.1)
  let m := sl.countP (·.1)
  pure (← header o .pinned n m, sl)

/-- The address of an argument word in a TCB (`tcbLayout`). -/
def tcbArgAddr (o : ObjLayout) (tcb : Reg) : Bool × Nat → Addr
  | (true, j) => ⟨tcb, -(Obj.traceBias o + 8 * j)⟩
  | (false, i) => ⟨tcb, 8 * i⟩

/-- `spawn f a` (`f` takes `T`): a thread index (`Names.threadReserve`, which
aborts past the thread cap), a TCB in the pinned region holding the index
(with room for the argument words, `tcbLayout`, which it does not write), a
stack, and a `clone` into `f`'s trampoline with the argument words as its
arguments: the first in the `clone` argument, the others in the
`IR.spawnReg` registers, written right before it.  The result, the child's
`ThreadId`, is its TCB's address. -/
def spawn (o : ObjLayout) (f : String) (T : Ty) (args : List Operand) : B Operand := do
  let tidx ← fresh "tidx"
  emit (.call [tidx] Names.threadReserve [])
  markScalar tidx
  let (hdr, sl) ← tcbLayout o T
  if sl.length != args.length then
    throw s!"spawn of '{f}': {args.length} argument words for a layout of {sl.length}"
  if sl.length > maxSpawnArgs then
    throw s!"spawn of '{f}': {sl.length} argument words (at most {maxSpawnArgs})"
  let tcb ← fresh "tcb"
  emit (.call [tcb] Names.allocTcb [imm hdr, imm 1])
  markHeap tcb
  emit (.store .plain .w64 ⟨tcb, Tcb.index⟩ (.reg tidx))
  let top ← fresh "top"
  emit (.call [top] Names.threadInit [.reg tcb])
  let r ← fresh "clone"
  -- No safepoint between these moves and the `clone`, which reads them
  -- (`Inst.clone`).
  for (w, k) in args.drop 1 |>.zipIdx do
    emit (.mov (spawnReg (k + 1)) w)
  -- A spawn is a full barrier on the parent, and the child starts from the
  -- parent's views after it (`TermSpawnStep`); the fence makes that explicit
  -- rather than relying on the kernel's `clone` path.
  emit (.fence .full)
  emit (.clone r (.reg top) (.reg tcb) (Names.thread f) (args.head?.getD (imm 0)))
  let bad ← freshLabel "spawnfail"
  let ok ← freshLabel "spawned"
  terminate (.br .slt (.reg r) (imm 0) bad ok)
  startBlock bad
  emit (.call [] Names.abort [imm AbortKind.threads.code])
  terminate .unreachable
  startBlock ok
  pure (.reg tcb)

/-- Handler binding's `rebind{r, l}((s, ln), (code, env))` (WeakCore's `BindDecls`; the binding
start, `Frontend.Entry.lines`): kernel routine slot 17 with the slot, the line token and the new
handler package; it returns the old package (two words). The line token comes back unchanged
(WeakCore's `rebind` returns the `Line[l]` it was given). The front end refuses a user block named
`rebind`, so no compiled block is called here. The first rebind of a line returns the runtime's
default closure `{0, 0}`: unit code can only pass such a package on (WeakCore refuses a load through
its environment, of an abstract `{share, noOwn}` type, and the front end refuses `callc`), so
neither word is ever dereferenced. -/
def lowerRebind (env : Env) (a : At) : B (Ty × List Operand) := do
  let (t, ws) ← evalAt env a
  let (sl, ln, c, e) ← match ws with
    | [sl, ln, c, e] => pure (sl, ln, c, e)
    | _ => throw s!"rebind: expected a slot, a line token and a handler package, got {ws.length} words"
  let (lt, ht) ← match t with
    | .prod (.prod _ lt) ht => pure (lt, ht)
    | _ => throw "rebind: the argument is not ((slot, line), handler)"
  let c0 ← fresh "oldc"
  let e0 ← fresh "olde"
  emit (.call [c0, e0] Names.rebind [sl, ln, c, e])
  pure (.prod lt ht, [ln, .reg c0, .reg e0])

/-- Lower one operation: its shape type and words. -/
def lowerOp (cx : Ctx) (env : Env) (x : String) : Op → B (Ty × List Operand)
  | .atom a => evalAt env a
  | .pair a b => do
      let (t, ws) ← evalAt env a
      let (u, us) ← evalAt env b
      pure (.prod t u, ws ++ us)
  | .add a b => do
      let p ← evalOne env a "+"
      let q ← evalOne env b "+"
      -- Every `Int` addition keeps its overflow check (see `Scc.Frontend`).
      let d ← fresh x
      emit (.addChk d p q)
      pure (.int, [.reg d])
  | .sub a b => do
      -- WeakCore's checker accepts `a - b` only for index-typed operands with
      -- `b ≤ a` provable (`checkOp`'s `.sub`, CoreTerm.lean:1575–1587), so the
      -- floor is never reached by a checked program.  The saturating form is
      -- exact for `TermRun.subW` (truncated `Nat` subtraction) whatever the
      -- typing, which keeps the typing invariant out of the lowering's proof.
      let p ← evalOne env a "-"
      let q ← evalOne env b "-"
      let d ← fresh x
      emit (.subSat d p q)
      pure (.int, [.reg d])
  | .rem a n => do
      -- WeakCore's checker accepts `a mod n` only for `n : Int[v+1]` (`checkOp`'s `.rem`), so a
      -- checked program never divides by 0; `TermRun` gives no step at 0, and `urem x 0 = x`.
      let p ← evalOne env a "mod"
      let q ← evalOne env n "mod"
      pure (.int, [← binR .urem p q x])
  | .band a m => do
      -- `TermRun` computes `(a % 2^64) &&& m`: one 64-bit `and`.
      let p ← evalOne env a "&"
      let q ← evalOne env m "&"
      pure (.int, [← binR .and p q x])
  | .new a _ => do
      let (t, ws) ← evalAt env a
      let (n, m) ← countsOf cx.obj t
      let h ← header cx.obj .obj n m
      let p ← fresh x
      -- the source units of the object: its words and one
      let w := (Frontend.words t).getD (n + m)
      unless n + m ≤ 2 * w do
        throw s!"new: {n + m} runtime words for {w} source words do not fit {w + 1} heap cells"
      let u := w + 1
      emit (.call [p] Names.alloc [imm h, imm 1, imm u])
      storeAt .plain (← cellAddrs cx.obj (.reg p) (imm 0) t) ws
      pure (.ptr .own t, [.reg p])
  | .publish a => do
      let (t, ws) ← evalAt env a
      emit (.fence .st)
      match t with
      | .ptr _ u => pure (.ptr .pub u, ws)
      | .refine (.loc _ (.array n u)) ψ => pure (.refine (.loc .pub (.array n u)) ψ, ws)
      | _ => throw "publish: not a pointer or buffer"
  | .newBuf n τ => do
      unless Sum.zeroIsZero τ do throw (zeroErr τ)
      let k ← evalOne env n "newBuf"
      let (en, em) ← countsOf cx.obj τ
      let h ← header cx.obj .array en em
      let p ← fresh x
      -- the source units of the buffer: `k` times its element's words, and
      -- one (`scc_rt_alloc` checks `k` before it reads them, so a wrapped
      -- product is never counted)
      let ew := (Frontend.words τ).getD (en + em)
      -- the buffer's `1 + k·(en + em)` words fit its `u` 16-byte cells
      -- (`scc_rt_alloc` places it at `16·old`)
      unless en + em ≤ 2 * ew do
        throw s!"newBuf: {en + em} runtime words per element for {ew} source words do not fit the heap cells"
      let u ← match ew, k with
        | 0, _ => pure (imm 1)
        | _, .imm v => pure (imm (v.toNat * ew + 1))
        | 1, _ => binR .add k (imm 1) "u"
        | _, _ => do binR .add (← binR .mul k (imm ew) "uk") (imm 1) "u"
      -- The arena is never reused and starts zeroed: the cells are born zero
      -- (and every trace slot null).
      emit (.call [p] Names.alloc [imm h, k, u])
      let bt : Ty := .refine (.loc .own (.array (.lit 0) τ)) (.ini (.lit 0))
      if Obj.locMixed .own (.array (.lit 0) τ) then pure (bt, [.reg p, imm 0, imm 0])
      else pure (bt, [.reg p, imm 0])
  | .idx b i => do
      let (t, bw) ← evalAt env b
      if let some (b3, so, to) := ref3? bw then
        let iv ← evalOne env i "b[i]"
        let (μ, u) ← needSome (bufElem t) "b[i]: not a buffer"
        let (b', so', to') ← slotLoc3 b3 so to iv u
        return (.loc μ u, [b', so', to'])
      let (base, off) ← refOf bw "b[i]"
      let iv ← evalOne env i "b[i]"
      let (μ, u) ← needSome (bufElem t) "b[i]: not a buffer"
      if μ == .dev then
        return (.loc μ u, ← devSlot base off iv u)
      let (base, off) ← slotLoc base off iv u
      pure (.loc μ u, [base, off])
  | .fld i a => do
      let (t, aw) ← evalAt env a
      if let some (b3, so, to) := ref3? aw then
        let (μ, u) ← needSome (cellOf t) "fld: not a reference"
        match unfold1 u with
        | .prod c1 c2 => return ← fld3 μ i b3 so to c1 c2
        | _ => throw "fld: not a pair cell"
      let (base, off) ← refOf aw "fld"
      let (μ, u) ← needSome (cellOf t) "fld: not a reference"
      match unfold1 u with
      | .prod c1 c2 =>
          if μ == .dev then devFld i base off c1 c2
          else if i == 0 then pure (.loc μ c1, ← locOf2 μ c1 base off)
          else do
            let (n, m) ← regOf c1
            pure (.loc μ c2, ← locOf2 μ c2 base (← offAdd off (imm (Obj.stride n m))))
      | _ => throw "fld: not a pair cell"
  | .load acq a => do
      let (t, aw) ← evalAt env a
      if let some (b3, so, to) := ref3? aw then
        let (_, u) ← needSome (cellOf t) "load: not a reference"
        return (u, ← loadAt (if acq then .acq else .plain) (← cellAddrs3 cx.obj b3 so to u) x)
      let (base, off) ← refOf aw "load"
      let (μ, u) ← needSome (cellOf t) "load: not a reference"
      if μ == .dev then
        return (u, ← devLoad (if acq then .acq else .plain) base off u x)
      pure (u, ← loadAt (if acq then .acq else .plain) (← cellAddrs cx.obj base off u) x)
  | .loadAt b i => do
      let (t, bw) ← evalAt env b
      if let some (b3, so, to) := ref3? bw then
        let iv ← evalOne env i "load b[i]"
        let (_, u) ← needSome (bufElem t) "load b[i]: not a buffer"
        let (b', so', to') ← slotLoc3 b3 so to iv u
        return (u, ← loadAt .plain (← cellAddrs3 cx.obj b' so' to' u) x)
      let (base, off) ← refOf bw "load b[i]"
      let iv ← evalOne env i "load b[i]"
      let (μ, u) ← needSome (bufElem t) "load b[i]: not a buffer"
      -- WeakCore refuses `loadAt` on device memory; the lowering does too
      if μ == .dev then throw "load b[i]: not on device memory"
      let (base, off) ← slotLoc base off iv u
      pure (u, ← loadAt .plain (← cellAddrs cx.obj base off u) x)
  | .store rel a v _ => do
      let (t, aw) ← evalAt env a
      if let some (b3, so, to) := ref3? aw then
        let (_, u) ← needSome (cellOf t) "store: not a reference"
        let (_, vs) ← evalAt env v
        storeAt (if rel then .rel else .plain) (← cellAddrs3 cx.obj b3 so to u) vs
        return (.unit, [])
      let (base, off) ← refOf aw "store"
      let (μ, u) ← needSome (cellOf t) "store: not a reference"
      let (_, vs) ← evalAt env v
      if μ == .dev then
        devStore (if rel then .rel else .plain) base off u vs
      else
        storeAt (if rel then .rel else .plain) (← cellAddrs cx.obj base off u) vs
      pure (.unit, [])
  | .xchg a v => do
      -- On a cell this thread holds exclusively: a plain load, then a plain store.
      let (t, aw) ← evalAt env a
      if let some (b3, so, to) := ref3? aw then
        let (_, u) ← needSome (cellOf t) "xchg: not a reference"
        let (_, vs) ← evalAt env v
        let as ← cellAddrs3 cx.obj b3 so to u
        let old ← loadAt .plain as x
        storeAt .plain as vs
        return (u, old)
      let (base, off) ← refOf aw "xchg"
      let (μ, u) ← needSome (cellOf t) "xchg: not a reference"
      -- WeakCore refuses `xchg` on device memory; the lowering does too
      if μ == .dev then throw "xchg: not on device memory"
      let (_, vs) ← evalAt env v
      let as ← cellAddrs cx.obj base off u
      let old ← loadAt .plain as x
      storeAt .plain as vs
      pure (u, old)
  | .xchgAt b i v => do
      let (t, bw) ← evalAt env b
      if let some (b3, so, to) := ref3? bw then
        let iv ← evalOne env i "xchg b[i]"
        let (_, u) ← needSome (bufElem t) "xchg b[i]: not a buffer"
        let (b', so', to') ← slotLoc3 b3 so to iv u
        let (_, vs) ← evalAt env v
        let as ← cellAddrs3 cx.obj b' so' to' u
        let old ← loadAt .plain as x
        storeAt .plain as vs
        return (u, old)
      let (base, off) ← refOf bw "xchg b[i]"
      let iv ← evalOne env i "xchg b[i]"
      let (μ, u) ← needSome (bufElem t) "xchg b[i]: not a buffer"
      -- WeakCore refuses `xchgAt` on device memory; the lowering does too
      if μ == .dev then throw "xchg b[i]: not on device memory"
      let (base, off) ← slotLoc base off iv u
      let (_, vs) ← evalAt env v
      let as ← cellAddrs cx.obj base off u
      let old ← loadAt .plain as x
      storeAt .plain as vs
      pure (u, old)
  | .bufInit b i v => do
      -- Initialise slot `i` (the checker's `ini`) of an own buffer: a plain
      -- store; the result is the same buffer.
      let (t, bw) ← evalAt env b
      if let some (b3, so, to) := ref3? bw then
        let iv ← evalOne env i "bufInit"
        let (_, u) ← needSome (bufElem t) "bufInit: not a buffer"
        let (b', so', to') ← slotLoc3 b3 so to iv u
        let (_, vs) ← evalAt env v
        storeAt .plain (← cellAddrs3 cx.obj b' so' to' u) vs
        return (t, bw)
      let (base, off) ← refOf bw "bufInit"
      let iv ← evalOne env i "bufInit"
      let (μ, u) ← needSome (bufElem t) "bufInit: not a buffer"
      -- WeakCore refuses `bufInit` on device memory (born initialised); the lowering does too
      if μ == .dev then throw "bufInit: not on device memory"
      let (sb, so) ← slotLoc base off iv u
      let (_, vs) ← evalAt env v
      storeAt .plain (← cellAddrs cx.obj sb so u) vs
      pure (t, bw)
  | .fence f => do
      emit (.fence (match f with | .ld => .ld | .st => .st | .full => .full))
      pure (.unit, [])
  | .pack a _ τ => do pure (τ, (← evalAt env a).2)
  | .packT a _ τ => do pure (τ, (← evalAt env a).2)
  | .nameI a => evalAt env a
  | .zero τ => do
      unless Sum.zeroIsZero τ do throw (zeroErr τ)
      let n ← words τ
      pure (τ, List.replicate n (imm 0))
  -- `null : Ptr? μ τ`: the word 0 (WeakCore's `null` is the all-zero word, `TermRun.zeroWords`;
  -- no heap address is 0).
  | .null μ τ => pure (.ptrOpt μ τ, [imm 0])
  -- `devNew hd none τ : Ptr? dev τ` (`Scc.Lower.DevMem`): the kernel routine of slot 14 with the
  -- device handle's word, the cells' size (`Device.cellLayout`) and the alignment 8; it returns
  -- the zero-filled cells' address, or 0 (`null`).
  | .devNew hd none τ => do
      let h ← evalOne env hd "devNew"
      let n ← needSome (DevMem.size τ)
        s!"devNew: device memory holds only 8/16/32/64-bit integer cells and records of them, not {repr τ}"
      let p ← fresh x
      emit (.call [p] Names.devmemCreate [h, imm n, imm 8])
      pure (.ptrOpt .dev τ, [.reg p])
  -- `devNew hd (some n) τ : Ptr? dev Array[k] τ` (`Scc.Lower.DevMem`, "Arrays"): the same routine
  -- with `k · stride τ` bytes, `k` the value of `n`; with 0 bytes (creating nothing, `null`) when
  -- that is more than `arrBytesMax` (so the product never wraps), and for `k = 0`.
  | .devNew hd (some n) τ => do
      let h ← evalOne env hd "devNew"
      let st ← needSome (DevMem.stride τ)
        s!"devNew: device memory holds only 8/16/32/64-bit integer cells and records of them, not {repr τ}"
      let (nt, nw) ← evalAt env n
      let k ← one nw "devNew"
      let bytes ← match k with
        | .imm v => pure (imm (if v.toNat * st ≤ DevMem.arrBytesMax then v.toNat * st else 0))
        | .reg _ => do
            let m ← offMul k st
            let b ← fresh "bytes"
            emit (.select .ule b k (imm (DevMem.arrBytesMax / st)) m (imm 0))
            pure (Operand.reg b)
      let p ← fresh x
      emit (.call [p] Names.devmemCreate [h, bytes, imm 8])
      -- the length's index, when the operand's type names it (the shape is what the lowering uses)
      let j := match nt with
        | .intS j => j
        | _ => .lit 0
      pure (.ptrOpt .dev (.array j τ), [.reg p])
  | .call f _ a _ => do
      match cx.prog.find? (·.name == f) with
      | some d =>
        let (_, ws) ← evalAt env a
        let n ← words d.retTy
        pure (d.retTy, ← callBlock cx f ws n)
      -- `rebind` is no compiled block (the front end refuses a user block of that name)
      | none => if f == "rebind" then lowerRebind env a else throw s!"unknown block '{f}'"
  -- `spawnI` lowers as `spawn`: the child ignores the index arguments (`Frontend.opBad`), and the
  -- argument's layout is the callee's (`Frontend.spawnILayoutBad`).
  -- Each trusted routine is named, so that a routine added to `Trusted` later is not lowered as a
  -- spawn by default.
  | .tcall .spawn f _ a T _ | .tcall .spawnI f _ a T _ => do
      let (_, ws) ← evalAt env a
      pure (.tid, [← spawn cx.obj f T ws])
  | .cvt sg w a => do
      let (t, ws) ← evalAt env a
      pure (.fix sg w, [← cvt t w (← one ws "cvt")])
  | .toInt a => do pure (.int, [← evalOne env a "toInt"])
  | .asLanes sg w a => do pure (.lanes sg w, [← evalOne env a "asLanes"])
  | .fop o a b => do
      let (t, ws) ← evalAt env a
      let (sg, w) ← needSome (fixOf t) "fop: not a fixed-width value"
      pure (.fix sg w, [← fop sg w o (← one ws "fop") (← evalOne env b "fop")])
  | .fcmp o a b => do
      let (t, ws) ← evalAt env a
      let (sg, w) ← needSome (fixOf t) "fcmp: not a fixed-width value"
      pure (.int, [← fcmp sg w o (← one ws "fcmp") (← evalOne env b "fcmp")])
  | .fop1 o a => do
      let (t, ws) ← evalAt env a
      let (sg, w) ← needSome (fixOf t) "fop1: not a fixed-width value"
      pure (.fix sg w, [← fop1 w o (← one ws "fop1")])
  | .lane a j => do
      let (t, ws) ← evalAt env a
      let (sg, w) ← needSome (lanesOf t) "lane: not a lanes word"
      pure (.fix sg w, [← lane w (← one ws "lane") (← evalOne env j "lane")])
  | .setLane a j v => do
      let (t, ws) ← evalAt env a
      let (sg, w) ← needSome (lanesOf t) "setLane: not a lanes word"
      pure (.lanes sg w, [← setLane w (← one ws "setLane") (← evalOne env j "setLane")
        (← evalOne env v "setLane")])
  | .bits o a b => do
      let op ← bitOp o
      pure (.int, [← binR op (← evalOne env a "bits") (← evalOne env b "bits")])
  | .bit1 o a => do
      let d ← fresh x
      emit (.un (bit1Op o) d (← evalOne env a "bit1"))
      pure (.int, [.reg d])
  -- The machine externs `park ()` / `unpark t`: the runtime's park/unpark.
  | .ext .park _ => do emit (.call [] Names.park []); pure (.unit, [])
  | .ext .unpark a => do
      let (_, ws) ← evalAt env a
      emit (.call [] Names.unpark ws); pure (.unit, [])
  -- The thread's own id (`current ()`): the thread pointer, the TCB's address (a `ThreadId`).
  | .ext .current _ => do
      let d ← fresh x
      emit (.getTp d)
      pure (.tid, [.reg d])
  -- A code value (`fnptr f`, the front end admits it for restricted blocks only): the block's
  -- address, one scalar word. Handler binding passes it to `rebind`; nothing calls through it.
  | .fnptr f => do
      let some dcl := cx.prog.find? (·.name == f) | throw s!"fnptr: no block '{f}'"
      let k ← match dcl.kind with
        | .restricted fu st ro _ => pure (CodeKind.restricted fu st ro)
        | _ => throw s!"fnptr: '{f}' is not a restricted block"
      let d ← fresh x
      emit (.la d (Names.user f))
      pure (.code dcl.argTy dcl.retTy k, [.reg d])
  -- A shared register (`regShare`): the register's word, unchanged.
  | .ext (.regShare d w acc) a => do
      let r ← evalOne env a "regShare"
      pure (.opq (.sreg d w acc), [r])
  -- Reads and writes through a shared register (`mmioReadS`, `mmioWriteS`): as `mmioReadD` and
  -- `mmioWriteD` below, without the device handle's word.
  | .ext (.mmioRS d w acc mo) a => do
      let r ← evalOne env a "mmioReadS"
      let dv ← devReg r
      let v ← fresh x
      emit (.load (devOrder mo) (toWidth w) v ⟨dv, 0⟩)
      pure (.prod (.opq (.sreg d w acc)) (.fix false w), [r, .reg v])
  | .ext (.mmioWS d w acc mo) a => do
      let (_, ws) ← evalAt env a
      let (r, v) ← match ws with
        | [r, v] => pure (r, v)
        | _ => throw s!"mmioWriteS: expected a register and a value, got {ws.length} words"
      let dv ← devReg r
      emit (.store (devOrder mo) (toWidth w) ⟨dv, 0⟩ v)
      pure (.opq (.sreg d w acc), [r])
  -- The device-indexed register accesses (`Scc.Lower.Device`): the register word is copied into
  -- a fresh device register (its one definition, whatever the source does with the word), then
  -- one access of the register's width, in the extern's order (WeakCore's `ok` admits `acq` on
  -- reads and `rel` on writes only).  The read's value is zero-extended (WeakCore's `mod 2^w`).
  -- The device handle (the argument's first word) is not used at run time.
  | .ext (.mmioRD d w acc mo) a => do
      let (_, ws) ← evalAt env a
      let r ← match ws with
        | [_, r] => pure r
        | _ => throw s!"mmioReadD: expected a device handle and a register, got {ws.length} words"
      let dv ← devReg r
      let v ← fresh x
      emit (.load (devOrder mo) (toWidth w) v ⟨dv, 0⟩)
      pure (.prod (.opq (.regD d w acc)) (.fix false w), [r, .reg v])
  | .ext (.mmioWD d w acc mo) a => do
      let (_, ws) ← evalAt env a
      let (r, v) ← match ws with
        | [_, r, v] => pure (r, v)
        | _ => throw s!"mmioWriteD: expected a device handle, a register and a value, got {ws.length} words"
      let dv ← devReg r
      emit (.store (devOrder mo) (toWidth w) ⟨dv, 0⟩ v)
      pure (.opq (.regD d w acc), [r])
  -- The static split `regAtD[k of Blk[d, n, w, acc, stride st; tk]] b`: register `k` is at
  -- `b + k·st`, the rest of the block stays at `b` (WeakCore's `regAtD` results); address
  -- arithmetic, no access.
  | .ext (.regAtD d n w acc st tk k) a => do
      let b ← evalOne env a "regAtD"
      if k * st ≥ 2 ^ 64 then throw s!"regAtD: the offset {k * st} does not fit in 64 bits"
      let r ← offAdd b (imm (k * st))
      pure (.prod (.opq (.regD d w acc)) (.opq (.blkD d n w acc st (k :: tk))), [r, b])
  -- The window operations (WeakCore's `Win[…]` and `SWin[…]`; their results are `TermRun`'s
  -- extern results word for word, and their types `ExtName.sig`'s). A window is one word, its base
  -- address; its length travels beside it as an `Int[a]` word. The static split and the register
  -- carve are address arithmetic, and the share is the identity. The run-time split and the
  -- checked reads use the bounds check (`Device.checkBlocks`) and are total: the failure path gives
  -- WeakCore's failure values, and a failed read makes no access (`winRegs`, `winRead`).
  | .ext n@(.winSplit ..) a => do
      let (_, ws) ← evalAt env a
      let (b, o) ← match ws with
        | [b, o] => pure (b, o)
        | _ => throw s!"winSplit: expected a window and an offset, got {ws.length} words"
      pure ((ExtName.sig n).2, [b, ← offAdd b o])
  | .ext n@(.winReg ..) a => do
      let b ← evalOne env a "winReg"
      pure ((ExtName.sig n).2, [b])
  | .ext n@(.winShare ..) a => do
      let (_, ws) ← evalAt env a
      unless ws.length == 2 do
        throw s!"winShare: expected a window and its length, got {ws.length} words"
      pure ((ExtName.sig n).2, ws)
  -- The run-time split at `o` (WeakCore's `splitPt`): the check with size 0 and alignment `2^k` on
  -- the offset gives `[b, o, b + o, A - o]`; its failure, `[b, 0, b, A]` (an empty head, the whole
  -- window as the tail).
  | .ext n@(.winSplitD _ _ _ _ _ k) a => do
      let (b, len, o) ← winRegs env a "winSplitD"
      if k ≥ 64 then throw s!"winSplitD: an alignment of 2^{k} bytes is not lowered (at most 2^63)"
      let (sp, tb, tl, t) := (← fresh "split", ← fresh "tail", ← fresh "tlen", ← fresh "chk")
      for r in [sp, tb, tl, t] do markScalar r
      let (l, ok, fail, join) :=
        (← freshLabel "split", ← freshLabel "splitok", ← freshLabel "splitfail", ← freshLabel "splitjoin")
      placeBlocks (Device.checkBlocks l b len o tb t 0 (2 ^ k) .off ok fail)
      startBlock ok
      emit (.mov sp (.reg o))
      emit (.bin .sub tl (.reg len) (.reg o))
      terminate (.jmp join)
      startBlock fail
      emit (.mov sp (imm 0))
      emit (.mov tb (.reg b))
      emit (.mov tl (.reg len))
      terminate (.jmp join)
      startBlock join
      pure ((ExtName.sig n).2, [.reg b, .reg sp, .reg tb, .reg tl])
  -- The checked reads at a run-time offset (WeakCore's `winOk`, `winRd`): `[b, A, f, v]` for the
  -- exclusive window, `[f, v]` for the shared one.
  | .ext n@(.winReadAtD _ _ _ _ _ w _ mo) a => do
      let (b, len, o) ← winRegs env a "winReadAtD"
      let (f, v) ← winRead b len o w mo
      pure ((ExtName.sig n).2, [.reg b, .reg len, .reg f, .reg v])
  | .ext n@(.winReadS _ _ _ _ _ w _ mo) a => do
      let (b, len, o) ← winRegs env a "winReadS"
      let (f, v) ← winRead b len o w mo
      pure ((ExtName.sig n).2, [.reg f, .reg v])
  -- WeakCore's map and unmap (`Scc.Lower.DevMem`, "Mapping"): kernel routine slots 15 and 16, in
  -- the runtime's argument order. Map's argument is the device handle and a whole creation result:
  -- `Ptr dev τ` (one word), or the device buffer `(base, off)`, whose address `base + off` is the
  -- creation's (its offset is 0). Map's result is the bus word, 0 when it maps nothing.
  | .ext (.devMap _ _ _) a => do
      let (_, ws) ← evalAt env a
      let (h, q) ← match ws with
        | [h, p] => pure (h, p)
        | [h, b, o] => do pure (h, ← offAdd b o)
        | _ => throw s!"devMap: expected a device handle and device memory, got {ws.length} words"
      let r ← fresh x
      emit (.call [r] Names.devmemMap [h, q])
      pure (.fix false .w64, [.reg r])
  | .ext (.devUnmap _) a => do
      let (_, ws) ← evalAt env a
      let (h, w) ← match ws with
        | [h, w] => pure (h, w)
        | _ => throw s!"devUnmap: expected a device handle and a bus word, got {ws.length} words"
      emit (.call [] Names.devmemUnmap [h, w])
      pure (.unit, [])
  -- `inl[τ] a`, `inr[τ] a` on a niche or wide sum (`Scc.Lower.Sum.inject`, uncertified): `a`
  -- as an arm of the (flattened) sum.
  | .inl τ a => do
      let (t, ws) ← evalAt env a
      let S := Ty.sum t τ
      pure (S, ← Sum.inject t ws S 0)
  | .inr τ a => do
      let (t, ws) ← evalAt env a
      let S := Ty.sum τ t
      pure (S, ← Sum.inject t ws S (Sum.armsOf τ).length)
  -- WeakCore's lending operations (`Scc.Lower.DevMem`, "Lending"): kernel routine slots 18-23. A
  -- lendable buffer is an own array of one-word cells (the front end refuses records), laid out as
  -- every array: the cells from `b`, the header at `b - 8`. Creation, its status, the lend's status
  -- and the take-back are given the cell count `k`; the lend and the read-only map are given the
  -- cells' address `q` only (the runtime knows each lendable buffer's length, and the header holds it).
  | .ext (.lnTry _ _ _) a => do
      let (h, k) ← lendPair env a "lnTry"
      let r ← fresh x
      emit (.call [r] Names.lnTry [h, k])
      pure (.int, [.reg r])
  | .ext (.lendTry _ _ _) a => do
      let (h, k) ← lendPair env a "lendTry"
      let r ← fresh x
      emit (.call [r] Names.lendTry [h, k])
      pure (.int, [.reg r])
  | .ext (.lnNew _ τ _) a => do
      let (h, k) ← lendPair env a "lnNew"
      let b ← fresh x
      emit (.call [b] Names.lnNew [h, k])
      lendHeader cx.obj τ b k
      pure (.refine (.loc .own (.array (.lit 0) τ)) (.ini (.lit 0)), [.reg b, imm 0])
  | .ext (.lend d τ k) a => do
      let (_, ws) ← evalAt env a
      let (h, q) ← match ws with
        | [h, b, o] => do pure (h, ← offAdd b o)
        | _ => throw s!"lend: expected a device handle and an own buffer, got {ws.length} words"
      -- the token is the cells' address, a scalar word in its own register (the buffer's base
      -- register is a trace word)
      let t ← fresh "tok"
      emit (.mov t q)
      let r ← fresh x
      emit (.call [r] Names.lend [h, .reg t])
      pure (.prod (.opq (.lent d τ.lcell k)) (.fix false .w64), [.reg t, .reg r])
  | .ext (.takeBack _ τ _) a => do
      let (t, k) ← lendPair env a "takeBack"
      let b ← fresh x
      emit (.call [b] Names.takeBack [t, k])
      lendHeader cx.obj τ b k
      pure (.refine (.loc .own (.array (.lit 0) τ)) (.ini (.lit 0)), [.reg b, imm 0])
  | .ext (.devMapO _ _ _) a => do
      let (_, ws) ← evalAt env a
      let (h, q) ← match ws with
        | [h, b, o] => do pure (h, ← offAdd b o)
        | _ => throw s!"devMapO: expected a device handle and an own buffer, got {ws.length} words"
      let r ← fresh x
      emit (.call [r] Names.devMapO [h, q])
      pure (.fix false .w64, [.reg r])
  | op => throw s!"operation not in the accepted fragment: {repr op}"

/-! ## Terms -/

/-- The components of a pair type, under refinements (`let (x, y) = a`). -/
def prodOf : Ty → Option (Ty × Ty)
  | .prod u w => some (u, w)
  | .refine t _ => prodOf t
  | _ => none

/-- The steps of the `cas` arm of `lowerExpr` before its branch: the cell (refused unless a plain
`pub` one-word cell: defensive, the frontend and WeakCore's checker admit no other), the
expected and new words, the compare-and-swap (`casPlain`), and the two labels. Returns the
expected word, the register of the word read, and the labels. -/
def casHead (cx : Ctx) (env : Env) (w e v : At) : B (Operand × Reg × Label × Label) := do
  let (tw, aw) ← evalAt env w
  let (base, off) ← refOf aw "cas"
  if (wordOf tw).isSome then throw "cas: on a protocol word (not lowered)"
  let (μ, u) ← needSome (cellOf tw) "cas: not a reference"
  if μ != .pub then throw "cas: not a pub cell"
  if (Obj.slots u 0 0).map List.length != some 1 then throw "cas: not a one-word cell"
  let ev ← evalOne env e "cas"
  let nv ← evalOne env v "cas"
  let d ← casPlain cx.obj base off u ev nv
  let lok ← freshLabel "casok"
  let lfail ← freshLabel "casfail"
  pure (ev, d, lok, lfail)

/-- Lower a term. The placement trace (`BState.marks`) gets, at the start of
every block and at the return point of every call, the source point there:
at the blocks the term opens (`entry`, an `if`'s branches), those variables
and the branch; at the return of the call of a code block `let x = f(a); e`,
the variables with `x` (its words in the call's result registers) and `e`;
anywhere else inside the lowering of `let x = op; e` (a runtime call, a block
of `op`'s own), the variables before it and `let x = op; e` itself. -/
def lowerExpr (cx : Ctx) (env : Env) (ex : Expr) : B Unit := do
  setHere (env, ex)
  match ex with
  | .let_ x op e => do
      let (t, ws) ← lowerOp cx env x op
      if let .call f .. := op then
        if (cx.externs.find? (·.1 == f)).isNone then
          if let some (n@(.ret ..), _) := (← get).marks.back? then
            markAt n ((x, t, ws) :: env, e)
      markWords t ws
      lowerExpr cx ((x, t, ws) :: env) e
  | .split a x y e => do
      let (t, ws) ← evalAt env a
      let (u, w) ← needSome (prodOf t) "let (x, y): not a pair"
      let n ← words u
      lowerExpr cx ((y, w, ws.drop n) :: (x, u, ws.take n) :: env) e
  | .unpack a _ x e => do
      let (t, ws) ← evalAt env a
      match t with
      | .iex b => lowerExpr cx ((x, b, ws) :: env) e
      | _ => throw "unpack: not an index package"
  | .unpackT a _ x e => do
      let (t, ws) ← evalAt env a
      match t with
      | .tex _ b => lowerExpr cx ((x, Ty.substT 0 .unit b, ws) :: env) e
      | _ => throw "unpack: not a type package"
  | .ifeq a b yes no => do
      let p ← evalOne env a "if"
      let q ← evalOne env b "if"
      let ly ← freshLabel "then"
      let ln ← freshLabel "else"
      terminate (.br .eq p q ly ln)
      startBlock ly
      markAt (.block ly) (env, yes)
      lowerExpr cx env yes
      startBlock ln
      markAt (.block ln) (env, no)
      lowerExpr cx env no
  | .iflt a b x lt ge => do
      -- `iflt a < b as x`: an unsigned comparison (WeakCore's numbers are `Nat`, and the
      -- source step tests `n < m`, TermRun's `tstep`), with `x` bound to `a`'s word in both
      -- branches, as the source step binds it.
      let (t, aw) ← evalAt env a
      let p ← one aw "iflt"
      let q ← evalOne env b "iflt"
      let ly ← freshLabel "lt"
      let ln ← freshLabel "ge"
      terminate (.br .ult p q ly ln)
      let env' := (x, t, [p]) :: env
      startBlock ly
      markAt (.block ly) (env', lt)
      lowerExpr cx env' lt
      startBlock ln
      markAt (.block ln) (env', ge)
      lowerExpr cx env' ge
  | .ifnull a isNull y nonNull => do
      -- `ifnull a then e₁ else y => e₂`: a compare of `a`'s one word with 0 (`null`; no heap
      -- address is 0).  As the source step (TermRun's `tstep`): on `null` the environment is
      -- unchanged; otherwise `y : Ptr μ u` is bound to the same word, or for a device array the
      -- device buffer at it (`ifnullBind`).
      let (t, aw) ← evalAt env a
      let p ← one aw "ifnull"
      let (yt, yw) ← ifnullBind t p
      let ln ← freshLabel "null"
      let ly ← freshLabel "nonnull"
      terminate (.br .eq p (imm 0) ln ly)
      startBlock ln
      markAt (.block ln) (env, isNull)
      lowerExpr cx env isNull
      let env' := (y, yt, yw) :: env
      startBlock ly
      markAt (.block ly) (env', nonNull)
      lowerExpr cx env' nonNull
  | .cas _ _ w e v t ok fail => do
      -- `cas` on a plain `pub` one-word cell (the frontend admits no other cell): one
      -- acquire-release compare-and-swap whatever the source's orders (`casHead`), then, as
      -- the source step (TermRun's `tstep`), `ok` with `t : Unit` bound iff the value read is
      -- `e`, else `fail`.
      let (ev, d, lok, lfail) ← casHead cx env w e v
      terminate (.br .eq (.reg d) ev lok lfail)
      let env' := (t, .unit, []) :: env
      startBlock lok
      markAt (.block lok) (env', ok)
      lowerExpr cx env' ok
      startBlock lfail
      markAt (.block lfail) (env, fail)
      lowerExpr cx env fail
  | .ret a => do
      let (_, ws) ← evalAt env a
      terminate (.ret ws)
  | .tail f _ a _ => do
      let (_, ws) ← evalAt env a
      if (cx.externs.find? (·.1 == f)).isSome then
        let rs ← callBlock cx f ws 0
        terminate (.ret rs)
      else
        if ws.length > maxArgs then
          throw s!"tail call of '{f}': {ws.length} argument words (at most {maxArgs})"
        terminate (.tail (Names.user f) ws)
  | .case a x e₁ y e₂ => do
      -- `case` on a niche or wide sum (`Scc.Lower.Sum.caseOf`, uncertified): one block per arm
      -- of the scrutinee, each re-injecting into its branch's type, then the two branches.
      let (t, ws) ← evalAt env a
      let (u, w) ← needSome (Sum.armsOfCase t) "case: not a sum"
      let (lx, jx, ly, jy) ← Sum.caseOf u w ws
      let envx := (x, u, jx.map .reg) :: env
      startBlock lx
      markAt (.block lx) (envx, e₁)
      lowerExpr cx envx e₁
      let envy := (y, w, jy.map .reg) :: env
      startBlock ly
      markAt (.block ly) (envy, e₂)
      lowerExpr cx envy e₂
  | _ => throw "term not in the accepted fragment"

/-- The register `retsByRef` addresses the result block with. -/
def retRefReg : Reg := "scc.res"

/-- **A by-reference result** (`lowerDeclMarks`' `byRef`): every `ret ws` of `f` with words
becomes `la scc.res s`, the stores of `ws` at `scc.res + 8·i` (plain, 64-bit) and `ret []`.
`scc.res` holds a data address: a scalar word. -/
def retsByRef (s : Sym) (f : Func) : Func :=
  let rw (b : Block) : Option Block := match b.term with
    | .ret ws@(_ :: _) => some { b with
        insts := b.insts ++ [.la retRefReg s] ++
          ws.zipIdx.map (fun (w, i) => .store .plain .w64 ⟨retRefReg, Int.ofNat (8 * i)⟩ w),
        term := .ret [] }
    | _ => none
  let any := f.blocks.any fun b => (rw b).isSome
  { f with blocks := f.blocks.map (fun b => (rw b).getD b),
           scalarRegs := if any then f.scalarRegs ++ [retRefReg] else f.scalarRegs }

/-- Lower one code block, with its placement trace (`lowerExpr`). With `byRef = some s` (a
device start's `setup` whose result exceeds `maxRets` words, `Scc.Lower.lowerBoard`) the result
words are stored into the data item `s` instead of returned (`retsByRef`), so the result has no
word limit here; the rewrite runs before the block is split (`splitFuncMarks`), whose pieces
return too. -/
def lowerDeclMarks (prog : Prog) (externs : List (String × Frontend.Extern)) (d : Decl)
    (obj : ObjLayout := {}) (frames : Option Nat := none) (byRef : Option Sym := none) :
    Except String (Func × Array (Node × Point)) := do
  let n ← match Obj.valWords d.argTy with
    | some n => pure n
    | none => throw s!"block '{d.name}': no runtime layout for its argument"
  if n > maxArgs then throw s!"block '{d.name}': {n} argument words (at most {maxArgs})"
  match Obj.valWords d.retTy with
  | some r => if r > maxRets then
      if byRef.isNone then throw s!"block '{d.name}': {r} result words (at most {maxRets})"
  | none => throw s!"block '{d.name}': no runtime layout for its result"
  let params := (List.range n).map fun k => s!"{d.arg}.{k}"
  let cx : Ctx := { prog, externs, fn := d.name, obj, frames }
  let fm := buildFuncMarks (Names.user d.name) params true do
    markWords d.argTy (params.map .reg)
    markAt (.block "entry") ([(d.arg, d.argTy, params.map .reg)], d.body)
    lowerExpr cx [(d.arg, d.argTy, params.map .reg)] d.body
  match byRef with
  | none => fm
  | some s => (fun (f, ms) => (retsByRef s f, ms)) <$> fm

/-- The parameter register of a block whose argument is passed by reference
(`lowerDeclMarksRef`): the address of the argument's words. -/
def argRefReg : Reg := "scc.arg"

/-- **A block whose argument is passed by reference** (a device start's `setup` whose argument
exceeds `maxArgs` words, a window start's function packages, `Scc.Lower.lowerBoard`):
`lowerDeclMarks` with one parameter, the address of the argument's words (`argRefReg`, a scalar
word), from which the entry loads them in order (plain, 64-bit) into the registers the argument
has otherwise; so the argument has no word limit here. `byRef` as in `lowerDeclMarks`. -/
def lowerDeclMarksRef (prog : Prog) (externs : List (String × Frontend.Extern)) (d : Decl)
    (obj : ObjLayout := {}) (frames : Option Nat := none) (byRef : Option Sym := none) :
    Except String (Func × Array (Node × Point)) := do
  let n ← match Obj.valWords d.argTy with
    | some n => pure n
    | none => throw s!"block '{d.name}': no runtime layout for its argument"
  match Obj.valWords d.retTy with
  | some r => if r > maxRets then
      if byRef.isNone then throw s!"block '{d.name}': {r} result words (at most {maxRets})"
  | none => throw s!"block '{d.name}': no runtime layout for its result"
  let ws := (List.range n).map fun k => s!"{d.arg}.{k}"
  let cx : Ctx := { prog, externs, fn := d.name, obj, frames }
  let fm := buildFuncMarks (Names.user d.name) [argRefReg] true do
    markScalar argRefReg
    for (w, k) in ws.zipIdx do
      emit (.load .plain .w64 w ⟨argRefReg, Int.ofNat (8 * k)⟩)
    markWords d.argTy (ws.map .reg)
    markAt (.block "entry") ([(d.arg, d.argTy, ws.map .reg)], d.body)
    lowerExpr cx [(d.arg, d.argTy, ws.map .reg)] d.body
  match byRef with
  | none => fm
  | some s => (fun (f, ms) => (retsByRef s f, ms)) <$> fm

/-- Lower one code block. -/
def lowerDecl (prog : Prog) (externs : List (String × Frontend.Extern)) (d : Decl)
    (obj : ObjLayout := {}) (frames : Option Nat := none) : Except String Func :=
  (·.1) <$> lowerDeclMarks prog externs d obj frames

end Scc.Lower
