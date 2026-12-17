import Scc.Lower.Term
import Scc.Lower.Lvb

/-!
# The term lowering with the loaded-value barrier (`scc --gc lvb`, uncertified)

`lowerOpLvb`, `lowerExprLvb` and `lowerDeclMarksLvb` are copies of `lowerOp`,
`lowerExpr` and `lowerDeclMarks` (`Scc.Lower.Term`) with one parameter more,
the barrier mode (`Scc.Lower.Lvb`): the four heap loads (`load`, `loadAt`,
`xchg`, `xchgAt`) go through `loadCell` and `xchgCell`, which put the barrier
after the loaded value's trace words. Copies, so that the functions the
proofs unfold stay exactly as they are; with the mode `off` the copies lower
as the originals do (checked on whole programs in `Scc/Test/LvbTest.lean`).
**Temporary**, as the barrier's IR form (`Scc.Lower.Lvb`): this module goes
when the emitter-level barrier lands.
-/

open CoreLang CoreTerm
open Scc.IR

namespace Scc.Lower

/-! ## Barriers on cell loads -/

/-- The byte distance of trace word `j` of a cell at offset word `off` below
the base: `hi(off) + traceBias + 8·j` (`cellAddrs`), folded when `off` is an
immediate. -/
def traceDisp (o : ObjLayout) (off : Operand) (j : Nat) : B Operand := do
  let hi ← match off with
    | .imm w => pure (imm (w.toNat / 2 ^ Obj.halfBits))
    | .reg _ => binR .lshr off (imm Obj.halfBits) "hi"
  offAdd hi (imm ((Obj.traceBias o).toNat + 8 * j))

/-- The loaded-value barrier (`Lvb.barrier`) on each trace word among `ws`,
the words of a value of type `u` just loaded from the cell at `(base, off)`;
nothing when `lvb` is `off`. Runs after all the value's words are loaded,
so the loads stay one contiguous group. -/
def barriers (lvb : Lvb.Mode) (cx : Ctx) (base off : Operand) (u : Ty) (ws : List Operand) : B Unit := do
  if lvb == .off then return
  let sl ← needSome (Obj.slots u 0 0) s!"no runtime layout for type {repr u}"
  for ((tr, j), w) in sl.zip ws do
    if tr then Lvb.barrier base (traceDisp cx.obj off j) (← inReg w)

/-- Load the value of type `u` in the cell at `(base, off)` with order `o`,
each trace word through the barrier (`barriers`). -/
def loadCell (lvb : Lvb.Mode) (cx : Ctx) (o : Order) (base off : Operand) (u : Ty) (hint : String) :
    B (List Operand) := do
  let ws ← loadAt o (← cellAddrs cx.obj base off u) hint
  barriers lvb cx base off u ws
  pure ws

/-- Exchange the value of type `u` in the cell at `(base, off)` for `vs`: plain
loads, the barriers, then plain stores. A barrier's slow path is a call, so
the stores take their addresses afresh after it (an address derived from a
base is never live across a call). -/
def xchgCell (lvb : Lvb.Mode) (cx : Ctx) (base off : Operand) (u : Ty) (vs : List Operand) (hint : String) :
    B (List Operand) := do
  let as ← cellAddrs cx.obj base off u
  let old ← loadAt .plain as hint
  let as ← if lvb == .off then pure as else do
    barriers lvb cx base off u old
    cellAddrs cx.obj base off u
  storeAt .plain as vs
  pure old

/-- `barriers` for a cell at a mixed locative `(base, sOff, tOff)` (`Scc.Lower.cellAddrs3`):
trace word `j` lies `tOff + traceBias + 8·j` below the base. -/
def barriers3 (lvb : Lvb.Mode) (cx : Ctx) (base to : Operand) (u : Ty) (ws : List Operand) : B Unit := do
  if lvb == .off then return
  let sl ← needSome (Obj.slots u 0 0) s!"no runtime layout for type {repr u}"
  for ((tr, j), w) in sl.zip ws do
    if tr then Lvb.barrier base (offAdd to (imm ((Obj.traceBias cx.obj).toNat + 8 * j))) (← inReg w)

/-- `loadCell` at a mixed locative `(base, sOff, tOff)`. -/
def loadCell3 (lvb : Lvb.Mode) (cx : Ctx) (o : Order) (base so to : Operand) (u : Ty) (hint : String) :
    B (List Operand) := do
  let ws ← loadAt o (← cellAddrs3 cx.obj base so to u) hint
  barriers3 lvb cx base to u ws
  pure ws

/-- `xchgCell` at a mixed locative `(base, sOff, tOff)`. -/
def xchgCell3 (lvb : Lvb.Mode) (cx : Ctx) (base so to : Operand) (u : Ty) (vs : List Operand) (hint : String) :
    B (List Operand) := do
  let as ← cellAddrs3 cx.obj base so to u
  let old ← loadAt .plain as hint
  let as ← if lvb == .off then pure as else do
    barriers3 lvb cx base to u old
    cellAddrs3 cx.obj base so to u
  storeAt .plain as vs
  pure old

/-- A compare-and-swap of the one-word value of type `u` in the cell at
`(base, off)`, `e` to `n` (`casPlain`), under barrier mode `lvb`; the word read is
returned in a scalar register, and the caller branches on it being `e`. On a trace
word with `lvb` not `off`, heal then retry: a failed CAS whose word read has a bad
bit set heals the slot (`heal(base, disp, d)`, which repairs the slot itself and is
never a collection point), and retries if the healed word is `e` (the slot held a
stale form of `e`). Healed words are canonical per object, and `e` is canonical
(the mutator's phase does not change inside the sequence, which has no safepoint),
so word equality after healing is value equality: the sequence fails only when the
cell's value differs, as the source step requires, and writes nothing on failure but
the heal routine's own repair. A retry needs the slot to have held a stale word, which
the heal replaced; so beyond the first, each retry needs a racing writer that stored a
stale word. Before the loop, `check_cas(e, n)` (`Lvb.checkCasSym`). The addresses are
taken afresh in the loop, after the heal call (as `xchgCell`). Today heal is the
identity: under `on` the mask is 0 and a failure is final; under `force` a failure on
a non-null word calls heal, which returns the word read, not `e`. -/
def casCell (lvb : Lvb.Mode) (cx : Ctx) (base off : Operand) (u : Ty) (e n : Operand) : B Reg := do
  let sl ← needSome (Obj.slots u 0 0) s!"no runtime layout for type {repr u}"
  match lvb, sl with
  | .off, _ => casPlain cx.obj base off u e n
  | _, [(true, _)] =>
      emit (.call [] Lvb.checkCasSym [e, n])
      let lretry ← freshLabel "cas_retry"
      let lchk ← freshLabel "cas_chk"
      let lheal ← freshLabel "cas_heal"
      let ldone ← freshLabel "cas_done"
      terminate (.jmp lretry)
      startBlock lretry
      let d ← casPlain cx.obj base off u e n
      terminate (.br .eq (.reg d) e ldone lchk)
      startBlock lchk
      let mk ← Lvb.loadMask
      let t ← fresh "lvbt"
      emit (.bin .and t (.reg d) (.reg mk))
      markScalar t
      terminate (.br .ne (.reg t) (.imm 0) lheal ldone)
      startBlock lheal
      let disp ← traceDisp cx.obj off 0
      if let .reg r := disp then markScalar r
      let h ← fresh "healed"
      emit (.call [h] Lvb.healSym [base, disp, .reg d])
      markHeap h
      terminate (.br .eq (.reg h) e lretry ldone)
      startBlock ldone
      pure d
  | _, _ => casPlain cx.obj base off u e n

/-! ## The copies -/

def lowerOpLvb (lvb : Lvb.Mode) (cx : Ctx) (env : Env) (x : String) : Op → B (Ty × List Operand)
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
          if i == 0 then pure (.loc μ c1, ← locOf2 μ c1 base off)
          else do
            let (n, m) ← regOf c1
            pure (.loc μ c2, ← locOf2 μ c2 base (← offAdd off (imm (Obj.stride n m))))
      | _ => throw "fld: not a pair cell"
  | .load acq a => do
      let (t, aw) ← evalAt env a
      if let some (b3, so, to) := ref3? aw then
        let (_, u) ← needSome (cellOf t) "load: not a reference"
        return (u, ← loadCell3 lvb cx (if acq then .acq else .plain) b3 so to u x)
      let (base, off) ← refOf aw "load"
      let (_, u) ← needSome (cellOf t) "load: not a reference"
      pure (u, ← loadCell lvb cx (if acq then .acq else .plain) base off u x)
  | .loadAt b i => do
      let (t, bw) ← evalAt env b
      if let some (b3, so, to) := ref3? bw then
        let iv ← evalOne env i "load b[i]"
        let (_, u) ← needSome (bufElem t) "load b[i]: not a buffer"
        let (b', so', to') ← slotLoc3 b3 so to iv u
        return (u, ← loadCell3 lvb cx .plain b' so' to' u x)
      let (base, off) ← refOf bw "load b[i]"
      let iv ← evalOne env i "load b[i]"
      let (_, u) ← needSome (bufElem t) "load b[i]: not a buffer"
      let (base, off) ← slotLoc base off iv u
      pure (u, ← loadCell lvb cx .plain base off u x)
  | .store rel a v _ => do
      let (t, aw) ← evalAt env a
      if let some (b3, so, to) := ref3? aw then
        let (_, u) ← needSome (cellOf t) "store: not a reference"
        let (_, vs) ← evalAt env v
        storeAt (if rel then .rel else .plain) (← cellAddrs3 cx.obj b3 so to u) vs
        return (.unit, [])
      let (base, off) ← refOf aw "store"
      let (_, u) ← needSome (cellOf t) "store: not a reference"
      let (_, vs) ← evalAt env v
      storeAt (if rel then .rel else .plain) (← cellAddrs cx.obj base off u) vs
      pure (.unit, [])
  | .xchg a v => do
      -- On a cell this thread holds exclusively: a plain load, then a plain store.
      let (t, aw) ← evalAt env a
      if let some (b3, so, to) := ref3? aw then
        let (_, u) ← needSome (cellOf t) "xchg: not a reference"
        let (_, vs) ← evalAt env v
        return (u, ← xchgCell3 lvb cx b3 so to u vs x)
      let (base, off) ← refOf aw "xchg"
      let (_, u) ← needSome (cellOf t) "xchg: not a reference"
      let (_, vs) ← evalAt env v
      pure (u, ← xchgCell lvb cx base off u vs x)
  | .xchgAt b i v => do
      let (t, bw) ← evalAt env b
      if let some (b3, so, to) := ref3? bw then
        let iv ← evalOne env i "xchg b[i]"
        let (_, u) ← needSome (bufElem t) "xchg b[i]: not a buffer"
        let (b', so', to') ← slotLoc3 b3 so to iv u
        let (_, vs) ← evalAt env v
        return (u, ← xchgCell3 lvb cx b' so' to' u vs x)
      let (base, off) ← refOf bw "xchg b[i]"
      let iv ← evalOne env i "xchg b[i]"
      let (_, u) ← needSome (bufElem t) "xchg b[i]: not a buffer"
      let (base, off) ← slotLoc base off iv u
      let (_, vs) ← evalAt env v
      pure (u, ← xchgCell lvb cx base off u vs x)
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
      let (_, u) ← needSome (bufElem t) "bufInit: not a buffer"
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
  | .call f _ a _ => do
      let d ← needSome (cx.prog.find? (·.name == f)) s!"unknown block '{f}'"
      let (_, ws) ← evalAt env a
      let n ← words d.retTy
      pure (d.retTy, ← callBlock cx f ws n)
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
  | op => throw s!"operation not in the accepted fragment: {repr op}"


/-- Lower a term. The placement trace (`BState.marks`) gets, at the start of
every block and at the return point of every call, the source point there:
at the blocks the term opens (`entry`, an `if`'s branches), those variables
and the branch; at the return of the call of a code block `let x = f(a); e`,
the variables with `x` (its words in the call's result registers) and `e`;
anywhere else inside the lowering of `let x = op; e` (a runtime call, a block
of `op`'s own), the variables before it and `let x = op; e` itself. -/
def lowerExprLvb (lvb : Lvb.Mode) (cx : Ctx) (env : Env) (ex : Expr) : B Unit := do
  setHere (env, ex)
  match ex with
  | .let_ x op e => do
      let (t, ws) ← lowerOpLvb lvb cx env x op
      if let .call f .. := op then
        if (cx.externs.find? (·.1 == f)).isNone then
          if let some (n@(.ret ..), _) := (← get).marks.back? then
            markAt n ((x, t, ws) :: env, e)
      markWords t ws
      lowerExprLvb lvb cx ((x, t, ws) :: env) e
  | .split a x y e => do
      let (t, ws) ← evalAt env a
      let (u, w) ← needSome (prodOf t) "let (x, y): not a pair"
      let n ← words u
      lowerExprLvb lvb cx ((y, w, ws.drop n) :: (x, u, ws.take n) :: env) e
  | .unpack a _ x e => do
      let (t, ws) ← evalAt env a
      match t with
      | .iex b => lowerExprLvb lvb cx ((x, b, ws) :: env) e
      | _ => throw "unpack: not an index package"
  | .unpackT a _ x e => do
      let (t, ws) ← evalAt env a
      match t with
      | .tex _ b => lowerExprLvb lvb cx ((x, Ty.substT 0 .unit b, ws) :: env) e
      | _ => throw "unpack: not a type package"
  | .ifeq a b yes no => do
      let p ← evalOne env a "if"
      let q ← evalOne env b "if"
      let ly ← freshLabel "then"
      let ln ← freshLabel "else"
      terminate (.br .eq p q ly ln)
      startBlock ly
      markAt (.block ly) (env, yes)
      lowerExprLvb lvb cx env yes
      startBlock ln
      markAt (.block ln) (env, no)
      lowerExprLvb lvb cx env no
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
      lowerExprLvb lvb cx env' lt
      startBlock ln
      markAt (.block ln) (env', ge)
      lowerExprLvb lvb cx env' ge
  | .ifnull a isNull y nonNull => do
      -- `ifnull a then e₁ else y => e₂`: a compare of `a`'s one word with 0 (`null`; no heap
      -- address is 0).  As the source step (TermRun's `tstep`): on `null` the environment is
      -- unchanged; otherwise `y : Ptr μ u` is bound to the same word, or for a device array the
      -- device buffer at it (`ifnullBind`; device memory never reaches `--gc lvb`, `DevMem.check`).
      let (t, aw) ← evalAt env a
      let p ← one aw "ifnull"
      let (yt, yw) ← ifnullBind t p
      let ln ← freshLabel "null"
      let ly ← freshLabel "nonnull"
      terminate (.br .eq p (imm 0) ln ly)
      startBlock ln
      markAt (.block ln) (env, isNull)
      lowerExprLvb lvb cx env isNull
      let env' := (y, yt, yw) :: env
      startBlock ly
      markAt (.block ly) (env', nonNull)
      lowerExprLvb lvb cx env' nonNull
  | .cas _ _ w e v t ok fail => do
      -- `cas` on a plain `pub` one-word cell (the frontend admits no other cell): one
      -- acquire-release compare-and-swap whatever the source's orders (the emitter
      -- obligations of Scc/DESIGN.md), then, as the source step (TermRun's `tstep`),
      -- `ok` with `t : Unit` bound iff the value read is `e`, else `fail`.
      let (tw, aw) ← evalAt env w
      let (base, off) ← refOf aw "cas"
      -- Defensive: the frontend and WeakCore's checker admit only a plain `pub` one-word cell
      -- here; refuse anything else rather than lower it.
      if (wordOf tw).isSome then throw "cas: on a protocol word (not lowered)"
      let (μ, u) ← needSome (cellOf tw) "cas: not a reference"
      if μ != .pub then throw "cas: not a pub cell"
      if (Obj.slots u 0 0).map List.length != some 1 then throw "cas: not a one-word cell"
      let ev ← evalOne env e "cas"
      let nv ← evalOne env v "cas"
      let d ← casCell lvb cx base off u ev nv
      let lok ← freshLabel "casok"
      let lfail ← freshLabel "casfail"
      terminate (.br .eq (.reg d) ev lok lfail)
      let env' := (t, .unit, []) :: env
      startBlock lok
      markAt (.block lok) (env', ok)
      lowerExprLvb lvb cx env' ok
      startBlock lfail
      markAt (.block lfail) (env, fail)
      lowerExprLvb lvb cx env fail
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
      lowerExprLvb lvb cx envx e₁
      let envy := (y, w, jy.map .reg) :: env
      startBlock ly
      markAt (.block ly) (envy, e₂)
      lowerExprLvb lvb cx envy e₂
  | _ => throw "term not in the accepted fragment"

/-- `lowerDeclMarks` with loaded-value barriers in mode `lvb`. -/
def lowerDeclMarksLvb (lvb : Lvb.Mode) (prog : Prog) (externs : List (String × Frontend.Extern)) (d : Decl)
    (obj : ObjLayout := {}) (frames : Option Nat := none) :
    Except String (Func × Array (Node × Point)) := do
  let n ← match Obj.valWords d.argTy with
    | some n => pure n
    | none => throw s!"block '{d.name}': no runtime layout for its argument"
  if n > maxArgs then throw s!"block '{d.name}': {n} argument words (at most {maxArgs})"
  match Obj.valWords d.retTy with
  | some r => if r > maxRets then throw s!"block '{d.name}': {r} result words (at most {maxRets})"
  | none => throw s!"block '{d.name}': no runtime layout for its result"
  let params := (List.range n).map fun k => s!"{d.arg}.{k}"
  let cx : Ctx := { prog, externs, fn := d.name, obj, frames }
  buildFuncMarks (Names.user d.name) params true do
    markWords d.argTy (params.map .reg)
    markAt (.block "entry") ([(d.arg, d.argTy, params.map .reg)], d.body)
    lowerExprLvb lvb cx [(d.arg, d.argTy, params.map .reg)] d.body

end Scc.Lower
