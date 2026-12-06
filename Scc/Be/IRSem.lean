import Scc.Be.KIR

/-!
# Symbolic execution of an IR block (untrusted)

`Scc.Be.IRSem.run` executes a (keyed, `Scc.Be.KIR`) IR block on a symbolic IR valuation:
every register read before it is written in the block holds the entry value of its location
in the block's entry map (`atom (code ℓ)`), so the IR and the machine side share their atoms.
The register transfer is exact (in the domain of `Scc.Be.Term`); memory and system
instructions become an ordered list of events (`Ev`: address term, width, value term); a
checked addition forks an abort leaf, a conditional branch forks two leaves.

The result is a list of leaves: path conditions, an exit (`Exit`), the valuation and the
events at the exit.  Out of scope (refused): `udiv sdiv urem srem`, `clone`, `slotAddr`,
`site`, `switchTo`.

On x64 a `fence ld`/`fence st` is no code (TSO): it makes no event here (the x64 reading of
the IR; an AArch64 instance would keep them).  A load through a device register is followed by
an `lfence` event (the emitters' rule, `Scc.Lower.Device`).
-/

namespace Scc.Be

/-- Memory and system events. -/
inductive Ev where
  | load (w a : Nat)
  | store (w a v : Nat)
  | rmw (op a v : Nat)
  | fence (f : Nat)
  | call (f : Nat) (args : List Nat)
  | sys (nr : Nat) (args : List Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Block exits; labels and symbols are keys. -/
inductive Exit where
  | goto (l : Nat)
  | ret (vs : List Nat)
  | tail (f : Nat) (args : List Nat)
  | abort
  | stk
  | unreach
  deriving DecidableEq, Repr, Inhabited

/-- A location: a machine register (`Reg64` index) or a frame word (offset from the frame
base, `%rbp` in a body). -/
inductive Loc where
  | reg (r : Nat)
  | slot (o : Int)
  deriving DecidableEq, Repr, Inhabited

def Loc.code : Loc → Nat
  | .reg r => r
  | .slot o => slotCode o

/-- A location map: IR register (key) to location. -/
abbrev LocMap := List (Nat × Loc)

abbrev CM := ExceptT String TM

def lift {α : Type} (x : TM α) : CM α := ExceptT.lift x

/-! Recursion in `CM` is written with explicit state passing (`CM.mk`, `CM.go`), so that the
recursive drivers are plain structural recursions on lists; the kernel cost of the two styles
measured about the same on micro-benchmarks. -/

/-- An action from its state transformer. -/
def CM.mk {α : Type} (f : Tab → Except String α × Tab) : CM α := ExceptT.mk (fun t => f t)

/-- Run an action. -/
def CM.go {α : Type} (x : CM α) (t : Tab) : Except String α × Tab := x.run.run t

/-- `f` on every element, in order. -/
def forL {α : Type} (f : α → CM Unit) : List α → Tab → Except String Unit × Tab
  | [], t => (.ok (), t)
  | x :: xs, t => match (f x).go t with
    | (.ok _, t') => forL f xs t'
    | (.error e, t') => (.error e, t')

def CM.forL {α : Type} (xs : List α) (f : α → CM Unit) : CM Unit := CM.mk (Scc.Be.forL f xs)

/-- `mapM` with explicit state passing. -/
def mapL {α β : Type} (f : α → CM β) : List α → Tab → Except String (List β) × Tab
  | [], t => (.ok [], t)
  | x :: xs, t => match (f x).go t with
    | (.ok y, t') => match mapL f xs t' with
      | (.ok ys, t'') => (.ok (y :: ys), t'')
      | (.error e, t'') => (.error e, t'')
    | (.error e, t') => (.error e, t')

def CM.mapL {α β : Type} (xs : List α) (f : α → CM β) : CM (List β) := CM.mk (Scc.Be.mapL f xs)

/-- `mapM` in `TM` with explicit state passing. -/
def mapT {α β : Type} (f : α → TM β) : List α → Tab → List β × Tab
  | [], t => ([], t)
  | x :: xs, t => match (f x).run t with
    | (y, t') => match mapT f xs t' with
      | (ys, t'') => (y :: ys, t'')

def TM.mapL {α β : Type} (xs : List α) (f : α → TM β) : TM (List β) := fun t => mapT f xs t

def assocGet? {β : Type} : List (Nat × β) → Nat → Option β
  | [], _ => none
  | (a, b) :: r, x => if a == x then some b else assocGet? r x

def memN : List Nat → Nat → Bool
  | [], _ => false
  | a :: r, x => a == x || memN r x

/-- A leaf of a symbolic execution: path conditions (most recent first), exit, state, events
(most recent first) and, per call event, the values that must be in a listed safepoint slot. -/
structure Leaf (σ : Type) where
  conds : List Nat
  exit : Exit
  st : σ
  evs : List Ev
  refs : List (Nat × List Nat)

namespace IRSem

structure St where
  regs : NMap Nat
  conds : List Nat := []
  evs : List Ev := []
  nev : Nat := 0
  refs : List (Nat × List Nat) := []

structure Ctx where
  fn : String
  devRegs : List Nat
  refRegs : List Nat

def rd (s : St) (r : Nat) : CM Nat :=
  match s.regs.get? r with
  | some v => pure v
  | none => throw "a register read is not in the entry map nor written before"

def opd (s : St) : KOp → CM Nat
  | .reg r => rd s r
  | .imm v => lift (k v)

def wr (s : St) (r : Nat) (v : Nat) : St := { s with regs := s.regs.set r v }

def addr (s : St) (base : Nat) (disp : Int) : CM Nat := do
  let b ← rd s base
  lift (add b (← k (disp % (M64 : Int)).toNat))

def ev (s : St) (e : Ev) : St × Nat := ({ s with evs := e :: s.evs, nev := s.nev + 1 }, s.nev)

/-- A path condition (constant conditions fold: `none` when the path is infeasible). -/
def assume (s : St) (c : Nat) : CM (Option St) := do
  match ← lift (condConst? c) with
  | some true => pure (some s)
  | some false => pure none
  | none => pure (some { s with conds := c :: s.conds })

def liveBeforeR (refs : List Nat) (i : KInst) (after : List Nat) : List Nat :=
  (kUses i).filter (memN refs) ++ after.filter fun r => !memN (kDefs i) r

/-- The reference registers live before `is` and after each instruction of `is` (only those
in `refs`), given those live at the end. -/
def refLiveGo (refs : List Nat) (out : List Nat) : List KInst → List Nat × List (List Nat)
  | [] => (out, [])
  | i :: is =>
    let (lb, as) := refLiveGo refs out is
    (liveBeforeR refs i lb, lb :: as)

def binv (op : IR.BinOp) (a b : Nat) : CM Nat :=
  match op with
  | .add => lift (add a b)
  | .sub => lift (sub a b)
  | .mul => lift (mulv a b)
  | .umulh => lift (umulh a b)
  | .and => lift (band a b)
  | .or => lift (bor a b)
  | .xor => lift (bxor a b)
  | .shl => lift (shv opShl a b)
  | .lshr => lift (shv opLshr a b)
  | .ashr => lift (shv opAshr a b)
  | .udiv | .sdiv | .urem | .srem => throw "division (out of the checker's domain)"

def setRes (i : Nat) : List Nat → Nat → St → TM St
  | [], _, s => pure s
  | d :: ds, j, s => do setRes i ds (j + 1) (wr s d (← intern (.res i j)))

def leaf (s : St) (x : Exit) : Leaf St :=
  { conds := s.conds, exit := x, st := s, evs := s.evs, refs := s.refs }

/-- One instruction: the leaves it adds (an abort edge) and the state after it (`none` when
no path continues). -/
def inst (cx : Ctx) (i : KInst) (live : List Nat) (s : St) (acc : List (Leaf St)) :
    CM (List (Leaf St) × Option St) := do
    let next (s : St) (acc : List (Leaf St)) : CM (List (Leaf St) × Option St) :=
      pure (acc, some s)
    match i with
    | .mov d a => next (wr s d (← opd s a)) acc
    | .bin op d a b => next (wr s d (← binv op (← opd s a) (← opd s b))) acc
    | .un op d a => do
      let x ← opd s a
      let v ← match op with
        | .not => lift (notv x) | .neg => lift (neg x)
        | .ctz => lift (uop opCtz x) | .popcnt => lift (uop opPopcnt x)
      next (wr s d v) acc
    | .ext sg w d a => next (wr s d (← lift (ext sg w (← opd s a)))) acc
    | .setc c d a b => do
      let cc ← lift (cmp c (← opd s a) (← opd s b))
      next (wr s d (← lift (ite cc (← k 1) (← k 0)))) acc
    | .select c d a b t f => do
      let cc ← lift (cmp c (← opd s a) (← opd s b))
      next (wr s d (← lift (ite cc (← opd s t) (← opd s f)))) acc
    | .addChk d a b => do
      let x ← opd s a
      let y ← opd s b
      let cy ← lift (carry true x y)
      let ncy ← lift (negC cy)
      let acc ← match ← assume s cy with
        | some sa => pure (leaf sa .abort :: acc)
        | none => pure acc
      match ← assume s ncy with
      | some sc => next (wr sc d (← lift (add x y))) acc
      | none => pure (acc, none)
    | .subSat d a b => do
      let x ← opd s a
      let y ← opd s b
      let c ← lift (cmpN cUlt x y)
      next (wr s d (← lift (ite c (← k 0) (← sub x y)))) acc
    | .la d f => next (wr s d (← lift (intern (.sym f)))) acc
    | .getTp d => next (wr s d (← lift (intern (.atom aTp)))) acc
    | .load w d base disp => do
      let ad ← addr s base disp
      let (s, i) := ev s (.load w ad)
      let s := if memN cx.devRegs base then (ev s (.fence 3)).1 else s
      next (wr s d (← lift (intern (.ld i w)))) acc
    | .store w base disp v => do
      let ad ← addr s base disp
      let x ← lift (ext false w (← opd s v))
      next (ev s (.store w ad x)).1 acc
    | .rmw op d base disp v => do
      let ad ← addr s base disp
      let x ← opd s v
      let (s, i) := ev s (.rmw op ad x)
      next (wr s d (← lift (intern (.ld i 64)))) acc
    | .fence f => if f == 2 then next (ev s (.fence 2)).1 acc else next s acc
    | .call ds f args => do
      let vs ← CM.mapL args (opd s)
      let (s1, i) := ev s (.call f vs)
      let need := live.filter fun r => !memN ds r
      let rv ← CM.mapL need fun r => match s.regs.get? r with
        | some v => pure v
        | none => throw "a reference register live across a call is undefined"
      let s1 := { s1 with refs := (i, rv) :: s1.refs }
      next (← lift (setRes i ds 0 s1)) acc
    | .syscall d nr args => do
      let vs ← CM.mapL args (opd s)
      let (s1, i) := ev s (.sys nr vs)
      next (wr s1 d (← lift (intern (.res i 0)))) acc
    | .other w => throw s!"{w} (out of the checker's domain)"

/-- Execute the instructions; `lv` are the reference registers live after each. -/
def insts (cx : Ctx) : List KInst → List (List Nat) → St → List (Leaf St) → Tab →
    Except String (List (Leaf St) × Option St) × Tab
  | [], _, s, acc, t => (.ok (acc, some s), t)
  | i :: is, lv, s, acc, t =>
    match (inst cx i (lv.headD []) s acc).go t with
    | (.ok (acc', some s'), t') => insts cx is lv.tail s' acc' t'
    | (.ok (acc', none), t') => (.ok (acc', none), t')
    | (.error e, t') => (.error e, t')

/-- Run block `b` from valuation `regs`; `out` are the reference registers live at its end. -/
def run (cx : Ctx) (b : KBlock) (regs : List (Nat × Nat)) (out : List Nat) : CM (List (Leaf St)) := do
  let lives := (refLiveGo cx.refRegs out b.insts).2
  let (acc, last) ← CM.mk (insts cx b.insts lives { regs := NMap.ofList regs } [])
  match last with
  | none => pure acc
  | some s =>
    match b.term with
    | .ret vs => pure (leaf s (.ret (← CM.mapL vs (opd s))) :: acc)
    | .jmp l => pure (leaf s (.goto l) :: acc)
    | .br c a b t f => do
      let cc ← lift (cmp c (← opd s a) (← opd s b))
      let nc ← lift (negC cc)
      let acc ← match ← assume s cc with
        | some st => pure (leaf st (.goto t) :: acc)
        | none => pure acc
      match ← assume s nc with
      | some sf => pure (leaf sf (.goto f) :: acc)
      | none => pure acc
    | .tail f args => pure (leaf s (.tail f (← CM.mapL args (opd s))) :: acc)
    | .unreachable => pure (leaf s .unreach :: acc)
    | .other w => throw s!"{w} (out of the checker's domain)"

end IRSem
end Scc.Be
