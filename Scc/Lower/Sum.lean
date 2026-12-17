import Scc.Lower.Builder
import Scc.Lower.Obj

/-!
# Sums: the niche and wide tiers (uncertified)

`inl`, `inr` and `case` on WeakCore's sums (`TermRun.injM`, `TermRun.projM`), with WeakCore's
encoding word for word (`TermRun.encodeArm`, `decodeArm`) and scc's layout map (`Obj.slots`):

* **niche**: one trace word: a pointer-like arm's reference plus its slot (the number of
  pointer-like arms before it, at most 6), or a payload-free arm's index `j` (below 256,
  `Obj.nicheArmsMax`), also the word of a `Ptr?` or `Loc` arm's null; then a `Loc` arm's offset
  words if the sum has a `Loc` arm, as many (one or two) as its widest `Loc` arm has (0 for the
  other arms, and for the offset words a narrower `Loc` arm has not).  An **enumeration** (no
  pointer-like arm) is one scalar word, the index.
* **wide**: the tag (scalar, the arm index), then the payload's trace word if an arm has one,
  then its scalar words if an arm has one (one, or two for a `Loc` payload with two offset
  words); an arm leaves the payload words it has not at 0.
* **boxed**: not lowered yet (refused).

The arm functions (`armsOf`, `sumHead`, `armK`, `isPtrish`, `zeroArm`) are WeakCore's
(`TermRun`), restated here so that the lowering does not import `TermRun`; `Scc.Lower.SumEq`
proves them equal to WeakCore's, so a change there breaks the build.

Every form is lowered with the existing IR (`and`, `add`, `select`, `br`, `mov`): no memory
access, no call.  A sum whose arm is itself a sum is flattened (`armsOf`).

The arm of a sum value is found by a chain of compares, one block per source arm (`dispatch`);
each arm block builds the result's words statically (`encode`) and moves them into join
registers (`intoJoin`), whose register classes follow the result type's `Obj.traceMask`.  So a
trace register may hold an arm index below 256 or a reference tagged with a slot of at most 6:
the collector classifies trace words by value (`Scc/LAYOUT.md` §7).
-/

open CoreLang Scc.IR

namespace Scc.Lower.Sum

/-! ## WeakCore's arms (`TermRun`) -/

/-- The flattened arms of a sum (`armsOf`). -/
def armsOf : Ty → List Ty
  | .sum a b => armsOf a ++ armsOf b
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => armsOf t
  | .void => []
  | t => [t]

/-- Is the head (under wrappers) a sum (`TermRun.sumHead`)? -/
def sumHead : Ty → Bool
  | .sum _ _ => true
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => sumHead t
  | _ => false

/-- An arm's kind (`TermRun.ArmK`). -/
inductive Kind | ptr | opt | nil | wide
  deriving DecidableEq, Repr

/-- An arm's kind (`armK`): a reference, a nullable reference (`Ptr?`, `Loc`),
payload-free, or wider. -/
def armK (t : Ty) : Kind :=
  let a := (info Ty.top t).arms
  if a = Arms.ptrArm then .ptr
  else if a = Arms.optArm then .opt
  else if a.wide = 0 ∧ a.ptrs = 0 then .nil
  else .wide

/-- A pointer-like arm (`isPtrish`). -/
def isPtrish (t : Ty) : Bool := armK t == .ptr || armK t == .opt

/-- The zero arm of a niche sum (`TermRun.zeroIdx .niche`): its first payload-free arm. -/
def zeroArm (t : Ty) : Option Nat := (armsOf t).findIdx? (·.payloadFree)

/-! ## The arm table -/

/-- One flattened arm of a sum: its type, WeakCore's kind (`armK`), its pointer-like
slot (niche) and its payload's runtime words (`Obj.traceMask`). -/
structure Arm where
  ty : Ty
  k : Kind
  slot : Nat
  mask : List Bool
  deriving Repr

/-- The runtime words of a sum value (`Obj.slots`). -/
inductive Shape
  /-- A niche sum with no pointer-like arm: one scalar word, the arm index. -/
  | enum
  /-- A niche sum: one trace word, then `off` offset words (0, 1 or 2): those of its widest
  `Loc` arm. -/
  | niche (off : Nat)
  /-- A wide sum: the tag, a trace payload word (`tr`), then `sc` scalar payload words (0, 1 or
  2). -/
  | wide (tr : Bool) (sc : Nat)
  deriving Repr, BEq, Inhabited

/-- A sum's arms and shape. -/
structure Table where
  arms : List Arm
  shape : Shape
  deriving Repr

/-- Is the head (under wrappers) a sum? -/
def isSum (t : Ty) : Bool := sumHead t

/-- The arm table of sum type `t`, or why it is not lowered. -/
def table (t : Ty) : Except String Table := do
  let as := armsOf t
  let sl ← match Obj.slots t 0 0 with
    | some sl => pure sl
    | none =>
        match Obj.bigNiche t with
        | some k => throw s!"a niche sum of {k} arms is refused (at most {Obj.nicheArmsMax}: a payload-free arm's word is its index, and must not pass the header test)"
        | none => throw s!"no runtime layout for the sum type {repr t}"
  let shape ← match t.tier, sl with
    | .boxed, _ => throw s!"a boxed sum (an arm of more than one word) is not lowered yet: {repr t}"
    | .niche, [(false, _)] => pure .enum
    | .niche, (true, _) :: rest =>
        if rest.all (!·.1) && rest.length ≤ 2 then pure (.niche rest.length)
        else throw s!"no runtime layout for the sum type {repr t}"
    | .wide, (false, _) :: rest =>
        if rest.countP (·.1) ≤ 1 && rest.countP (!·.1) ≤ 2 then
          pure (.wide (rest.any (·.1)) (rest.countP (!·.1)))
        else throw s!"no runtime layout for the sum type {repr t}"
    | _, _ => throw s!"no runtime layout for the sum type {repr t}"
  let rec go : List Ty → Nat → Except String (List Arm)
    | [], _ => pure []
    | a :: rest, g => do
        let k := armK a
        let mask ← match Obj.traceMask a with
          | some m => pure m
          | none => throw s!"no runtime layout for the sum arm {repr a}"
        -- a `Loc` arm (`opt`, or a wide payload): its trace word, then its offset words, at
        -- most as many as the sum has
        let locOk (n : Nat) (ws : List Bool) : Bool :=
          match ws with
          | true :: os => os.all (!·) && 1 ≤ os.length && os.length ≤ n
          | _ => false
        let ok := match shape, k, mask with
          | .enum, .nil, [] => true
          | .niche _, .nil, [] | .niche _, .ptr, [true] | .niche _, .opt, [true] => true
          | .niche off, .opt, ws => locOk off ws
          | .wide _ _, _, [] | .wide _ _, _, [false] | .wide _ _, _, [true] => true
          | .wide true sc, _, ws => locOk sc ws
          | _, _, _ => false
        unless ok do throw s!"the sum arm {repr a} has no runtime layout in its sum"
        let g' := if isPtrish a then g + 1 else g
        pure ({ ty := a, k, slot := g, mask } :: (← go rest g'))
  pure { arms := ← go as 0, shape }

/-- `table` in the builder monad. -/
def tableB (t : Ty) : B Table :=
  match table t with
  | .ok tb => pure tb
  | .error e => throw e

/-- Arm `j` of a table. -/
def armAt (tb : Table) (j : Nat) : B Arm :=
  match tb.arms[j]? with
  | some a => pure a
  | none => throw s!"sum arm {j} out of range ({tb.arms.length} arms)"

/-- `p + g`, folding immediates. -/
def addSlot (p : Operand) (g : Nat) : B Operand :=
  match p with
  | .imm v => pure (.imm (v + UInt64.ofNat g))
  | _ => if g == 0 then pure p else binR .add p (imm g) "tagged"

/-- The niche word of a pointer-like arm `j` with slot `g` whose payload word may be null (a
`Ptr?` or a `Loc`): `j` for null, else the reference plus `g`. -/
def optWord (p : Operand) (j g : Nat) : B Operand := do
  match p with
  | .imm 0 => pure (imm j)
  | .imm v => pure (.imm (v + UInt64.ofNat g))
  | _ =>
      let t ← addSlot p g
      let d ← fresh "niche"
      emit (.select .eq d p (imm 0) (imm j) t)
      pure (.reg d)

/-- `n` immediate zero words. -/
def zeros (n : Nat) : List Operand := List.replicate n (imm 0)

/-- **Encode** arm `j` with payload words `p` (its runtime words) as a value of the sum
(`TermRun.encodeArm`, word for word). -/
def encode (tb : Table) (j : Nat) (p : List Operand) : B (List Operand) := do
  let a ← armAt tb j
  match tb.shape with
  | .enum => pure [imm j]
  | .niche off =>
      match a.k, p with
      | .nil, [] => pure (imm j :: zeros off)
      | .ptr, [w] => pure ((← addSlot w a.slot) :: zeros off)
      | .opt, w :: os =>
          if os.length ≤ off then pure ((← optWord w j a.slot) :: os ++ zeros (off - os.length))
          else throw s!"inject: {p.length} payload words for sum arm {j}"
      | _, _ => throw s!"inject: {p.length} payload words for sum arm {j}"
  | .wide tr sc =>
      -- the payload's trace word (0 if it has none) and its scalar words
      let wide (tw : Operand) (sws : List Operand) : B (List Operand) :=
        if sc < sws.length then throw s!"inject: {p.length} payload words for sum arm {j}"
        else pure (imm j :: (if tr then [tw] else []) ++ sws ++ zeros (sc - sws.length))
      match a.mask, p with
      | [], [] => wide (imm 0) []
      | [false], [s] => wide (imm 0) [s]
      | [true], [t] => wide t []
      | true :: _, t :: os => wide t os
      | _, _ => throw s!"inject: {p.length} payload words for sum arm {j}"

/-- The words of a value of type `t` built from arm `j` and payload `p` (`TermRun.ofArm`): a
sum's encoding, or the payload itself for a type that is not a sum (its only arm). -/
def ofArm (t : Ty) (j : Nat) (p : List Operand) : B (List Operand) := do
  if isSum t then encode (← tableB t) j p
  else if j == 0 then pure p
  else throw s!"inject: arm {j} of a type that is not a sum"

/-- Run the arm bodies `cs` on the compare chain of `v`: the body of `(c, body)` runs where
`v = c`, the last one where no earlier one matched.  Every body ends with a terminator. -/
def chain (v : Operand) : List (Nat × B Unit) → B Unit
  | [] => terminate .unreachable
  | [(_, body)] => body
  | (c, body) :: rest => do
      let lt ← freshLabel "arm"
      let ln ← freshLabel "next"
      terminate (.br .eq v (imm c) lt ln)
      startBlock lt
      body
      startBlock ln
      chain v rest

/-- **Dispatch** on the arm of a value `ws` of the sum whose table is `tb`
(`TermRun.decodeArm`): `k j p` runs, in its own block, where the value is arm `j` with payload
words `p`, and must end with a terminator.  The niche word's arm: below 256, the index of a
payload-free arm or of a pointer-like arm's null; otherwise the pointer-like arm of slot
`w & 7`, whose reference is `w & ~7`. -/
def dispatch (tb : Table) (ws : List Operand) (k : Nat → List Operand → B Unit) : B Unit := do
  let arms := tb.arms.zipIdx
  match tb.shape, ws with
  | .enum, [w] =>
      match w with
      | .imm v => k v.toNat []
      | _ => chain w (arms.map fun (_, j) => (j, k j []))
  | .niche off, w :: os =>
      if os.length != off then throw s!"case: {ws.length} words for a niche sum" else do
      -- the arms whose word can be below 256: payload-free arms and the nulls
      let small := arms.filter fun (a, _) => a.k == .nil || a.k == .opt
      let smallBody (a : Arm) (j : Nat) : B Unit :=
        k j (if a.k == .nil then [] else imm 0 :: os.take (a.mask.length - 1))
      let ptrish := arms.filter fun (a, _) => a.k == .ptr || a.k == .opt
      let refBody (a : Arm) (j : Nat) : B Unit := do
        let base ← if ptrish.length ≤ 1 then pure w else binR .and w (immNeg 8) "untag"
        k j (base :: os.take (a.mask.length - 1))
      let bigPart : B Unit := do
        if ptrish.length ≤ 1 then
          match ptrish with
          | [(a, j)] => refBody a j
          | _ => terminate .unreachable
        else
          let g ← binR .and w (imm 7) "slot"
          chain g (ptrish.map fun (a, j) => (a.slot, refBody a j))
      match w with
      | .imm v =>
          if v.toNat < 256 then
            match tb.arms[v.toNat]? with
            | some a => smallBody a v.toNat
            | none => throw s!"case: no arm {v.toNat}"
          else bigPart
      | _ =>
          if small.isEmpty then bigPart
          else if ptrish.isEmpty then chain w (small.map fun (a, j) => (j, smallBody a j))
          else
            let ls ← freshLabel "small"
            let lb ← freshLabel "ref"
            terminate (.br .ult w (imm 256) ls lb)
            startBlock ls
            chain w (small.map fun (a, j) => (j, smallBody a j))
            startBlock lb
            bigPart
  | .wide tr sc, t :: rest => do
      let (tw, sws) ← match tr, rest with
        | true, a :: b => pure (a, b)
        | false, b => pure (imm 0, b)
        | _, _ => throw s!"case: {ws.length} words for a wide sum"
      if sws.length != sc then throw s!"case: {ws.length} words for a wide sum" else do
      let sw := (sws.head?).getD (imm 0)
      let body (a : Arm) (j : Nat) : B Unit :=
        k j (match a.mask with
          | [] => [] | [false] => [sw] | [true] => [tw] | _ => tw :: sws.take (a.mask.length - 1))
      match t with
      | .imm v =>
          match tb.arms[v.toNat]? with
          | some a => body a v.toNat
          | none => throw s!"case: no arm {v.toNat}"
      | _ => chain t (arms.map fun (a, j) => (j, body a j))
  | _, _ => throw s!"case: {ws.length} words for a sum value"

/-- Fresh join registers for a value of type `t`, of the classes its trace mask gives. -/
def joinRegs (t : Ty) : B (List Reg) := do
  let some bs := Obj.traceMask t | throw s!"no runtime layout for type {repr t}"
  bs.mapM fun b => do
    let r ← fresh (if b then "sumr" else "sumw")
    if b then markHeap r else markScalar r
    pure r

/-- Move `q` into the join registers `js` and jump to `l`. -/
def intoJoin (js : List Reg) (q : List Operand) (l : Label) : B Unit := do
  if js.length != q.length then throw s!"sum join: {q.length} words for {js.length} registers"
  for (r, o) in js.zip q do emit (.mov r o)
  terminate (.jmp l)

/-- The words `q` of a value of type `t` with every immediate trace word moved into a fresh
trace register: a function's `ret`s must agree on which result words are trace registers
(the maps checks), and a sum value's trace word is an immediate on some arms only (an arm
index, or 0 for an arm with no reference). -/
def traceRegs (t : Ty) (q : List Operand) : B (List Operand) := do
  let some bs := Obj.traceMask t | throw s!"no runtime layout for type {repr t}"
  if bs.length != q.length then throw s!"{q.length} words for a value of {bs.length} words"
  (bs.zip q).mapM fun
    | (true, o@(.imm _)) => do
        let r ← fresh "sumr"
        emit (.mov r o)
        markHeap r
        pure (.reg r)
    | (_, o) => pure o

/-- **`inl`/`inr`**: the value `ws` of type `t` as arm `off + j` of the sum `S`, `j` its own
arm (`TermRun.projM`, then `injM`).  A value that is not a sum is arm `off` directly.  A niche
value injected leftmost into a niche sum (`inl`) keeps its word: the arms of `t` are the first
arms of `S`, with the same indices and slots. -/
def inject (t : Ty) (ws : List Operand) (S : Ty) (off : Nat) : B (List Operand) := do
  let tbS ← tableB S
  if !isSum t then return ← traceRegs S (← encode tbS off ws)
  let tbT ← tableB t
  match off, tbT.shape, tbS.shape with
  | 0, .niche a, .niche b => if a ≤ b then return ← traceRegs S (ws ++ zeros (b - a)) else pure ()
  | 0, .enum, .enum => return ws
  | _, _, _ => pure ()
  let js ← joinRegs S
  let lj ← freshLabel "inj"
  dispatch tbT ws fun j p => do intoJoin js (← encode tbS (off + j) p) lj
  startBlock lj
  pure (js.map .reg)

/-- The two arm types of a `case` scrutinee. -/
def armsOfCase : Ty → Option (Ty × Ty)
  | .sum u w => some (u, w)
  | _ => none

/-- **`case`** on the value `ws` of type `u + w`: dispatch on its arm `j`; arm `j < n` (`n` the
arms of `u`) is re-injected into `u` as its arm `j`, the others into `w` as arm `j - n`
(`TermRun`'s `case` step), into join registers.  Returns the labels of the two branches and
their join registers, for the caller to lower the branches there. -/
def caseOf (u w : Ty) (ws : List Operand) : B (Label × List Reg × Label × List Reg) := do
  let t := Ty.sum u w
  let tb ← tableB t
  let n := (armsOf u).length
  let jx ← joinRegs u
  let jy ← joinRegs w
  let lx ← freshLabel "inl"
  let ly ← freshLabel "inr"
  dispatch tb ws fun j p => do
    if j < n then intoJoin jx (← ofArm u j p) lx
    else intoJoin jy (← ofArm w (j - n) p) ly
  pure (lx, jx, ly, jy)

/-! ## Zero values -/

mutual

/-- The words of the zero value of type `t` (`TermRun.zeroWords`) are all 0, or `t` has no
`Zeroable` zero.  The lowering zero-fills (`zero`, `newBuf`), so it refuses the others.  A sum's
zero is its zero arm over the flattened arms (`armsOf`) with that arm's zero payload: a niche
sum's first payload-free arm `j` (`zeroArm`), whose word is `j`; a wide sum's arm 0 (tag 0) with
its zero payload, which may hold a sum (`zeroArmZero`).  An inner sum is not judged on its own.
As the front end's `Scc.Frontend.zeroBad`; `Scc/Test/SumZeroTest.lean` checks both against
`TermRun.zeroWords`. -/
def zeroIsZero : Ty → Bool
  | .sum a b =>
      match (Ty.sum a b).tier with
      | .niche => (zeroArm (.sum a b)).all (· == 0)
      | .wide => if (armsOf a).isEmpty then zeroArmZero b else zeroArmZero a
      | .boxed => true
  | .prod a b => zeroIsZero a && zeroIsZero b
  | .array _ t => zeroIsZero t
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => zeroIsZero t
  | _ => true

/-- `zeroIsZero` of the first flattened arm of a nest of `+` (a wide sum's zero arm). -/
def zeroArmZero : Ty → Bool
  | .sum a b => if (armsOf a).isEmpty then zeroArmZero b else zeroArmZero a
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => zeroArmZero t
  | .prod a b => zeroIsZero a && zeroIsZero b
  | .array _ t => zeroIsZero t
  | _ => true

end

end Scc.Lower.Sum
