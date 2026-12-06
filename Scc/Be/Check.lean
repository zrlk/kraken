import Scc.Be.X64Sym

/-!
# The back-end checker (untrusted, spike)

`checkFunc f code w` decides, for an IR function `f`, the x64 code `code` emitted for it
(Kraken directives from the function's label up to the next function) and a witness `w`
(frame size, outgoing area, a location map at each block entry, the safepoints' listed
slots), that every block's machine code implements the block:

* each IR block is symbolically executed (`Scc.Be.IRSem`) from its entry map, and its machine
  region (`Scc.Be.X64Sym`) from the same atoms;
* every machine leaf (path) has an IR leaf with the same path conditions and the same exit;
  along it, the same events in the same order; at a jump to block `l`, every register of
  `l`'s entry map holds its IR value in its location; at `ret`, the results are in the result
  registers; at a tail call, the arguments are in the argument registers and the incoming
  area;
* the frame stays the frame: `%rsp = FB - frameSize` and `%rbp = FB` at every jump between
  blocks, the saved `%rbp` and the return address in their words, `%rbx %r12-%r15` unchanged,
  and both restored at `ret` and tail calls;
* at a call, every reference register live after it holds its value in one of the locations
  its safepoint lists (when the program records safepoints): a frame word, or a callee-saved
  register (`rbx r12-r15`; a listed caller-saved register refuses). A callee-saved register's
  value at the safepoint label is its value before the call. Two readings this rests on:
  (1) it is the **non-moving** reading of "unchanged across the call": once the collector
  moves objects, a listed register (like a listed slot) is preserved only up to relocation, and
  that is an obligation of the moving collector (its walker rewrites the register's save
  location), not something this check sees; (2) callees that are not checked (`scc_rt_*`, the
  kernel's routines) are assumed to follow the SysV callee-saved contract (`rbx rbp r12-r15`
  restored); every checked callee proves it (`leaveInv`);
* register roots (the v2 tables' rules): a safepoint lists only registers the function saves
  (W-R1) and no save word (W-R2); the save list names distinct callee-saved registers and
  words; a listed register holds a reference live after the call (W-R4; listed slots may
  over-list, which is safe for a non-moving collector and is what scc's v1 tables do);
* the prologue (from the function label to the entry block) establishes the entry map from
  the calling convention (parameters in `%rdi %rsi %rdx %rcx %r8 %r9`, then the incoming
  area), with the frame invariant; its stack check's branch to the stack stub is not
  checked here (the frame mechanism);
* the overflow stub calls the abort routine with `AbortKind.overflow`;
* a self tail call may be a jump to the entry block with the arguments in the entry map's
  parameter locations (a loop).

Equality is equality of hash-consed normal forms (`Scc.Be.Term`): sound, incomplete.
-/

namespace Scc.Be

open Scc.IR

/-- The witness for one function. -/
structure FuncW where
  frameSize : Nat
  outWords : Nat
  /-- The location map at each block's entry. -/
  maps : List (IR.Label × List (IR.Reg × Loc))
  /-- The listed locations of each safepoint label (empty when the program records none):
  frame words, and callee-saved registers (`rbx r12 r13 r14 r15`). -/
  safepoints : List (String × List Loc) := []
  /-- Callee-saved registers (`Reg64` index) that the body keeps in a frame word (saved by the
  prologue, restored before `ret` and tail calls); the others stay in their register. -/
  saved : List (Nat × Int) := []
  deriving Repr, Inhabited

namespace Check

def keyMap (m : List (IR.Reg × Loc)) : LocMap := m.map fun (r, l) => (key r, l)

def isEnd (ends : NMap Unit) : KD → Bool
  | .lbl l => (ends.get? l).isSome
  | _ => false

/-- The region of label `lk`: the code after it up to the next ending label. -/
def region (ends : NMap Unit) (lk : Nat) (code : List KD) : Option (List KD) :=
  (X64Sym.after lk code).map fun r =>
    let body := r.takeWhile fun d => !isEnd ends d
    -- the ending label itself (a fall-through exit)
    body ++ (r.drop body.length).take 1

def chk (b : Bool) (msg : String) : CM Unit := if b then pure () else throw msg

def locVal (cx : X64Sym.Ctx) (s : X64Sym.St) : Loc → TM Nat
  | .reg r => pure (X64Sym.getR s r)
  | .slot o => X64Sym.frameGet cx s o

/-- Where the function-entry value of callee-saved register `r` is kept in the body. -/
def savedLoc (saved : List (Nat × Int)) (r : Nat) : Loc :=
  match saved.find? (·.1 == r) with
  | some (_, o) => .slot o
  | none => .reg r

/-- The frame invariant of a jump between blocks (or of the prologue's exit): the frame base,
`%rsp`, the saved `%rbp` and the return address, and each callee-saved register's entry value
in its place (`saved`). -/
def frameInv (cx : X64Sym.Ctx) (s : X64Sym.St) (saved : List (Nat × Int)) : CM Unit := do
  let fb ← lift (intern (.atom aFB))
  chk (X64Sym.getR s X64Sym.iRbp == fb) "%rbp is not the frame base"
  chk (X64Sym.getR s X64Sym.iRsp == (← lift (addk fb (M64 - cx.frameSize)))) "%rsp moved"
  chk ((← lift (X64Sym.frameGet cx s 0)) == (← lift (intern (.atom aCallerFp)))) "saved %rbp overwritten"
  chk ((← lift (X64Sym.frameGet cx s 8)) == (← lift (intern (.atom aRet)))) "return address overwritten"
  for r in X64Sym.savedIdx do
    let l := savedLoc saved r
    -- in the prologue the entry value is the register's own atom; in a body, its place's
    let want ← lift (intern (.atom (if cx.prologue then r else l.code)))
    chk ((← lift (locVal cx s l)) == want) "callee-saved register value lost"

/-- The frame invariant of a return or tail call (`%rsp` at `spOff` above the frame base). -/
def leaveInv (s : X64Sym.St) (saved : List (Nat × Int)) (spOff : Nat) : CM Unit := do
  let fb ← lift (intern (.atom aFB))
  chk (X64Sym.getR s X64Sym.iRbp == (← lift (intern (.atom aCallerFp)))) "%rbp not restored"
  chk (X64Sym.getR s X64Sym.iRsp == (← lift (addk fb spOff))) "%rsp not restored"
  for r in X64Sym.savedIdx do
    chk (X64Sym.getR s r == (← lift (intern (.atom (savedLoc saved r).code)))) "callee-saved register not restored"

/-- Every register of map `m` holds its IR value (`irv`) in its location. -/
def mapOk (cx : X64Sym.Ctx) (s : X64Sym.St) (irv : NMap Nat) (m : LocMap) (what : String) :
    CM Unit := do
  for (r, l) in m do
    match irv.get? r with
    | none => throw s!"{what}: a register of the entry map has no value"
    | some v => chk ((← lift (locVal cx s l)) == v) s!"{what}: a register is not in its location {repr l}"

/-- The tail call's arguments: registers, then the incoming area. -/
def tailArgs (cx : X64Sym.Ctx) (s : X64Sym.St) (n : Nat) : TM (List Nat) := do
  let regs := (X64Sym.argIdx.take n).map (X64Sym.getR s)
  let rest ← ((List.range (n - 6)).mapM fun (j : Nat) => X64Sym.frameGet cx s (16 + 8 * (j : Int)))
  pure (regs ++ rest)

def subsetN (a b : List Nat) : Bool := a.all (memN b)

/-- The static data of a function. -/
structure FCtx where
  fn : String
  fnKey : Nat
  /-- IR label key to machine label key. -/
  labels : List (Nat × Nat)
  /-- Machine label key to the entry map. -/
  maps : NMap LocMap
  /-- The labels that end a region, as a set. -/
  ends : NMap Unit
  ovf : Nat
  stk : Nat
  entry : Nat
  params : List Nat
  refRegs : List Nat
  devRegs : List Nat
  sp : NMap (List Loc)
  /-- Whether the program records safepoints. -/
  hasSp : Bool
  frameSize : Nat
  outWords : Nat
  saved : List (Nat × Int) := []
  /-- Diagnostic only (`checkFuncStrictE`): also refuse a listed location that holds no live
  reference (over-listing; not a soundness condition). -/
  strictSlots : Bool := false

def mapOf (fc : FCtx) (lk : Nat) : CM LocMap :=
  match fc.maps.get? lk with
  | some m => pure m
  | none => throw s!"{fc.fn}: no entry map for a target"

/-- Match one machine leaf against the IR leaves. -/
def matchLeaf (fc : FCtx) (cx : X64Sym.Ctx) (ir : List (Leaf IRSem.St)) (m : Leaf X64Sym.St)
    (prologue : Bool) : CM Unit := do
  let s := m.st
  let cands := ir.filter fun l => prologue || l.conds == m.conds
  let exitOk (l : Leaf IRSem.St) : Bool :=
    match l.exit, m.exit with
    | .goto a, .goto b => a == b
    | .ret _, .ret _ => true
    | .tail f _, .tail g _ => f == g
    | .tail f _, .goto b => f == fc.fnKey && b == fc.entry
    | .abort, .abort | .stk, .stk | .unreach, .unreach => true
    | _, _ => false
  match cands.find? exitOk with
  | none => throw s!"{fc.fn}: a machine path ({repr m.exit}, {m.conds.length} conditions) has no IR counterpart"
  | some l => do
    chk (l.evs == m.evs) s!"{fc.fn}: events differ ({l.evs.length} IR, {m.evs.length} machine)"
    for (i, need) in l.refs do
      match assocGet? m.refs i with
      | some got => do
        chk (subsetN need got) s!"{fc.fn}: a live reference is not in a listed slot"
        chk (!fc.strictSlots || subsetN got need) s!"{fc.fn}: a listed location holds no live reference"
      | none => chk (need.isEmpty || !fc.hasSp) s!"{fc.fn}: call without a safepoint map"
    -- W-R4: a listed register holds a reference live after the call
    for (i, rv) in s.rrefs do
      chk (subsetN rv ((assocGet? l.refs i).getD []))
        s!"{fc.fn}: a safepoint lists a register that holds no live reference"
    match l.exit, m.exit with
    | .goto _, .goto b => do
      frameInv cx s fc.saved
      mapOk cx s l.st.regs (← mapOf fc b) "jump"
    | .tail _ args, .goto _ => do
      -- a self tail call as a loop: the arguments into the entry map's parameters
      frameInv cx s fc.saved
      let em ← mapOf fc fc.entry
      for (r, loc) in em do
        match (fc.params.zip args).find? (·.1 == r) with
        | some (_, v) => chk ((← lift (locVal cx s loc)) == v) s!"{fc.fn}: loop argument not in place"
        | none => pure ()
    | .ret vs, .ret _ => do
      leaveInv s fc.saved 16
      chk (s.retv == (← lift (intern (.atom aRet)))) s!"{fc.fn}: returns to a wrong address"
      for (v, r) in vs.zip X64Sym.retIdx do
        chk (X64Sym.getR s r == v) s!"{fc.fn}: a result is not in its register"
      chk (vs.length ≤ 6) s!"{fc.fn}: too many results"
    | .tail _ args, .tail _ _ => do
      leaveInv s fc.saved 8
      chk ((← lift (X64Sym.frameGet cx s 8)) == (← lift (intern (.atom aRet)))) s!"{fc.fn}: return address overwritten"
      chk ((← lift (tailArgs cx s args.length)) == args) s!"{fc.fn}: tail-call arguments not in place"
    | _, _ => pure ()

/-- A list as a trie by index. -/
def trieOfList {α : Type} (l : List α) : Trie α :=
  (l.foldl (fun (t, i) x => (t.set depth i x, i + 1)) ((Trie.nil : Trie α), 0)).1

def mctx (fc : FCtx) (prologue : Bool) (oracle : List Ev) : X64Sym.Ctx :=
  { fn := fc.fn, labels := fc.ends, ovf := fc.ovf, stk := fc.stk, maps := fc.sp,
    prologue, frameSize := fc.frameSize, outWords := fc.outWords, oracle := trieOfList oracle }

/-- The longest event list of the IR leaves, in order. -/
def oracleOf (ls : List (Leaf IRSem.St)) : List Ev :=
  (ls.foldl (fun b l => if l.evs.length > b.length then l.evs else b) []).reverse

def succs : KTerm → List Nat
  | .jmp l => [l]
  | .br _ _ _ t f => [t, f]
  | _ => []

/-- The registers a terminator reads. -/
def termUsesK : KTerm → List Nat
  | .ret vs | .tail _ vs => vs.flatMap kopUses
  | .br _ a b _ _ => kopUses a ++ kopUses b
  | _ => []

/-- Check block `b` with its machine region `code`. The references live at its end are those
its terminator reads and those of its successors' entry maps. -/
def block (fc : FCtx) (b : KBlock) (code : List KD) : CM Unit := do
  let m0 ← mapOf fc b.label
  let regs ← lift (m0.mapM fun (r, l) => do pure (r, ← intern (.atom l.code)))
  let mut out : List Nat := (termUsesK b.term).filter (memN fc.refRegs)
  for l in succs b.term do
    match fc.maps.get? l with
    | some m => out := out ++ (m.map (·.1)).filter (memN fc.refRegs)
    | none => pure ()
  let icx : IRSem.Ctx := { fn := fc.fn, devRegs := fc.devRegs, refRegs := fc.refRegs }
  let ir ← IRSem.run icx b regs out
  let cx := mctx fc false (oracleOf ir)
  let s0 ← lift (X64Sym.init cx)
  let ms ← CM.mk (X64Sym.run cx code code s0)
  CM.forL ms fun m => matchLeaf fc cx ir m false

/-- Check the prologue: from the calling convention to the entry block's map. -/
def prologue (fc : FCtx) (code : List KD) : CM Unit := do
  let cx := mctx fc true []
  let s0 ← lift (X64Sym.init cx)
  let ms ← CM.mk (X64Sym.run cx code code s0)
  let pv ← lift ((fc.params.zip (List.range fc.params.length)).mapM fun (p, j) => do
    let loc : Loc := if j < 6 then .reg (X64Sym.argIdx.getD j 0) else .slot (16 + 8 * ((j - 6 : Nat) : Int))
    pure (p, ← intern (.atom loc.code)))
  for m in ms do
    match m.exit with
    | .stk => pure ()
    | .goto b => do
      chk (b == fc.entry) s!"{fc.fn}: the prologue does not go to the entry block"
      chk m.evs.isEmpty s!"{fc.fn}: the prologue has events"
      -- the frame invariant (the body's frame base is the prologue's)
      frameInv cx m.st fc.saved
      let em ← mapOf fc b
      -- only parameters have values at entry; other live registers are unassigned
      mapOk cx m.st (NMap.ofList pv) (em.filter fun (r, _) => memN fc.params r) "prologue"
    | _ => throw s!"{fc.fn}: unexpected prologue exit"

/-- The overflow stub: the abort routine with `AbortKind.overflow`. -/
def ovfStub (fc : FCtx) (abortFn : Nat) (code : List KD) : CM Unit := do
  let one ← lift (k AbortKind.overflow.code)
  let cx := mctx fc false [.call abortFn [one]]
  let s0 ← lift (X64Sym.init cx)
  let ms ← CM.mk (X64Sym.run cx code code s0)
  for m in ms do
    chk (m.exit == .unreach && m.evs == [.call abortFn [one]] && m.conds.isEmpty)
      s!"{fc.fn}: overflow stub"

end Check

/-- The keyed witness. -/
structure KW where
  frameSize : Nat
  outWords : Nat
  maps : List (Nat × LocMap)
  safepoints : List (Nat × List Loc)
  saved : List (Nat × Int)
  deriving DecidableEq, Repr, Inhabited

/-- The keyed inputs of `checkK`. -/
structure KIn where
  abortFn : Nat
  /-- The overflow and stack stub labels (`.L<fn>.ovf`, `.L<fn>.stk`). -/
  ovf : Nat
  stk : Nat
  fn : KFunc
  code : List KD
  w : KW
  deriving DecidableEq, Repr, Inhabited

/-- The keyed code. -/
def keyCode (code : List Directive) : List KD := code.map kd

/-- The keyed location maps of function `fn`. -/
def keyMaps (fn : String) (ms : List (String × List (IR.Reg × Loc))) : List (Nat × LocMap) :=
  ms.map fun (l, m) => (key (mkLabel fn l), Check.keyMap m)

/-- The keyed safepoint lists. -/
def keySps (sps : List (String × List Loc)) : List (Nat × List Loc) :=
  sps.map fun (l, o) => (key l, o)

/-- Key the inputs (one key per occurrence of a name). -/
def prep (abortFn : String) (f : IR.Func) (code : List Directive) (w : FuncW) : KIn :=
  { abortFn := key abortFn, ovf := key (mkLabel f.name "ovf"), stk := key (mkLabel f.name "stk"),
    fn := kfunc f, code := keyCode code,
    w := { frameSize := w.frameSize, outWords := w.outWords, maps := keyMaps f.name w.maps,
           safepoints := keySps w.safepoints, saved := w.saved } }

/-! Keying distributes over `++`: a certificate keys its literals piece by piece. -/

theorem keyCode_append (a b : List Directive) : keyCode (a ++ b) = keyCode a ++ keyCode b :=
  List.map_append ..

theorem keyMaps_append (fn : String) (a b : List (String × List (IR.Reg × Loc))) :
    keyMaps fn (a ++ b) = keyMaps fn a ++ keyMaps fn b :=
  List.map_append ..

theorem keySps_append (a b : List (String × List Loc)) : keySps (a ++ b) = keySps a ++ keySps b :=
  List.map_append ..

open Check in
/-- The static context of a keyed function. -/
def fctxK (x : KIn) : FCtx :=
  let f := x.fn
  let w := x.w
  let blockLabels := f.blocks.map (·.label)
  let ends := (x.ovf :: x.stk :: blockLabels).foldl (fun m l => NMap.set m l ()) .nil
  { fn := toString f.name, fnKey := f.name, labels := blockLabels.map fun l => (l, l),
    maps := NMap.ofList w.maps, ends,
    ovf := x.ovf, stk := x.stk, entry := (f.blocks.headD default).label, params := f.params,
    refRegs := f.refRegs, devRegs := f.devRegs, sp := NMap.ofList w.safepoints,
    hasSp := !w.safepoints.isEmpty, frameSize := w.frameSize, outWords := w.outWords,
    saved := w.saved }

/-- A witness frame location: a word of the body's frame (`[FB - frameSize, FB)`) or an
incoming argument word (`FB + 16 + 8j`); never the saved `%rbp`, the return address or a word
below the frame. -/
def slotOk (frameSize : Nat) (o : Int) : Bool :=
  o % 8 == 0 && ((decide (-(frameSize : Int) ≤ o) && decide (o < 0)) || decide (16 ≤ o))

def locOkW (frameSize : Nat) : Loc → Bool
  | .slot o => slotOk frameSize o
  | .reg r => r != 6 && r != 7

/-- Every location the witness names is a frame word or argument word, or a register other than
`%rsp`/`%rbp`. -/
def witOk (w : KW) : Bool :=
  w.maps.all (fun (_, m) => m.all fun (_, l) => locOkW w.frameSize l) &&
  w.safepoints.all (fun (_, ls) => ls.all (locOkW w.frameSize)) &&
  w.saved.all fun (_, o) => slotOk w.frameSize o

def nodupN : List Nat → Bool
  | [] => true
  | x :: xs => !memN xs x && nodupN xs

def nodupI : List Int → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupI xs

/-- The save list: callee-saved registers (`rbx r12-r15`), each once, in distinct words. -/
def savesOk (w : KW) : Bool :=
  w.saved.all (fun (r, _) => memN X64Sym.savedIdx r) && nodupN (w.saved.map (·.1)) &&
    nodupI (w.saved.map (·.2))

/-- The register-root rules on the safepoint lists: a listed register is one the function saves
(W-R1: otherwise it still holds the caller's value, which the caller's own entry lists), and no
save word is listed (W-R2: a save word holds the caller's register, not this frame's root). -/
def spRootsOk (w : KW) : Bool :=
  w.safepoints.all fun (_, ls) => ls.all fun l => match l with
    | .reg r => w.saved.any (·.1 == r)
    | .slot o => !w.saved.any (·.2 == o)

open Check in
/-- Part `i` of the check of a keyed function, each on a fresh table: 0 the prologue, `j + 1`
block `j`, `n + 1` (`n` blocks) the overflow stub.  The parts are independent, so a
certificate can decide each in its own declaration (kernel memory is per declaration). -/
def checkPartE (x : KIn) (i : Nat) (strict : Bool := false) : Except String Unit :=
  let f := x.fn
  let fc := { fctxK x with strictSlots := strict }
  let n := f.blocks.length
  let act : CM Unit :=
    if f.blocks.isEmpty then throw "no blocks"
    else if !witOk x.w then throw "a witness location is outside the frame"
    else if !savesOk x.w then throw "a save list entry is not a distinct callee-saved register and word"
    else if !spRootsOk x.w then
      throw "a safepoint lists a register the function does not save, or a save word (W-R1/W-R2)"
    else if i == 0 then
      match region fc.ends f.name x.code with
      | some r => tryCatch (prologue fc r) fun e => throw s!"prologue: {e}"
      | none => throw "no function label"
    else if i ≤ n then
      let b := f.blocks.getD (i - 1) default
      match region fc.ends b.label x.code with
      | some r => tryCatch (block fc b r) fun e => throw s!"block {b.label}: {e}"
      | none => throw "no code for a block"
    else
      match region fc.ends x.ovf x.code with
      | some r => ovfStub fc x.abortFn r
      | none => pure ()
  act.run.run' {}

/-- The number of parts of `checkPartE`. -/
def nParts (x : KIn) : Nat := x.fn.blocks.length + 2

def checkPart (x : KIn) (i : Nat) : Bool :=
  match checkPartE x i with
  | .ok _ => true
  | .error _ => false

/-- All parts, in order (the first refusal). -/
def checkPartsFrom (x : KIn) : Nat → Nat → Except String Unit
  | 0, _ => .ok ()
  | m + 1, i => match checkPartE x i with
    | .ok _ => checkPartsFrom x m (i + 1)
    | .error e => .error e

/-- Check a keyed function against its keyed code and witness. -/
def checkKE (x : KIn) : Except String Unit := checkPartsFrom x (nParts x) 0

/-- Diagnostic: the parts of `checkPartE` with `strict` (over-listed safepoint locations
refused), the refusals. -/
def checkFuncStrictE (abortFn : String) (f : Func) (code : List Directive) (w : FuncW) : List String :=
  let x := prep abortFn f code w
  (List.range (nParts x)).filterMap fun i => match checkPartE x i true with
    | .ok _ => none
    | .error e => some e

def checkK (x : KIn) : Bool :=
  match checkKE x with
  | .ok _ => true
  | .error _ => false

/-- Check function `f` (of a program whose abort routine is `abortFn`) against its code. -/
def checkFuncE (abortFn : String) (f : Func) (code : List Directive) (w : FuncW) : Except String Unit :=
  match checkKE (prep abortFn f code w) with
  | .ok u => .ok u
  | .error m =>
    -- block keys back to their labels
    let m := f.blocks.foldl (fun m b => m.replace (toString (key (mkLabel f.name b.label))) b.label) m
    .error m

def checkFunc (abortFn : String) (f : Func) (code : List Directive) (w : FuncW) : Bool :=
  checkK (prep abortFn f code w)

end Scc.Be
