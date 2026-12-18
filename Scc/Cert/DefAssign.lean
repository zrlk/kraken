import Scc.Cert.MapsCompute
import Std.Data.HashMap

/-!
# Definite assignment of the slots the root maps list (untrusted)

A root map lists a frame slot where its register is live (`Scc.Cert.Maps.fnMaps`). Liveness
alone does not say that the slot was written on the path taken: a slot read before it is
written on some path, or whose address is taken, is listed where it may still hold whatever the
frame's memory held before (`Scc.Cert.MapsCompute`, "Over-approximated slots"). The grow
routine tolerates that for stack slots (it rewrites a listed word only if it
lies in the old stack range), but a collector that follows or rewrites a listed heap slot would
read garbage as a reference. Before a collector reads the maps, either the prologue zeroes such
slots or no map lists one.

This module checks the second: **every slot a map lists is written on every path to the map's
safe point.** Per function, over the same items and tags as the tables (`FnTags`, the text's
`Item`s):

* **The definitely written slots** before each body instruction (`defIn`): a forward *must*
  analysis over the body's control flow (`succIdx`), entered at the body's first instruction with
  the slots the prologue writes (the items from the function's entry label up to `bodyStart`,
  straight-line up to the body), meeting the predecessors by intersection, from the full slot set
  down to the greatest fixpoint. An instruction no path reaches keeps the full set (vacuous).
* **The maps** are `fnMaps`' (the reference liveness, as scc emits them). A block-entry map at
  body instruction `k` (every leader: block entries, the pre-split points, call return
  addresses) must have its slots in `defIn[k]`; a call's map, keyed at its return address, in
  `defIn[k]` plus the call's own writes. `ret` maps list registers only. A torn-read window's
  sequence-start map at its `R` (`winOf`, from the window markers `mk`) is checked like a block
  entry: its slots must be in `defIn` at `R`.
* **The parameter maps** (at each of `paramPts`: the function symbol and the stack check) list
  the tagged register parameters and the tagged **stack parameters in place**, at `16 + 8j`
  above the frame record (at the frameless symbol, the record the prologue will build). Like
  the grow stub's, a parameter-map slot at offset 16 or more counts as written: the caller wrote
  it before its call, and no other slot is listed there.
* **The grow stub's call map** lists the save-area words of the tagged parameters. The stub
  stores every argument register there before its call, but with stack-pointer-relative stores
  before the frame record is set up (x64 `pushq`, AArch64 `str xN, [sp, #8N]` before
  `add x29, sp, #64`), which the front ends do not classify as slot writes. So the ISA wrappers
  read the stub's save sequence from the emitted lines (`saves`, keyed by the stub's label) and
  its slots are checked against it like any call map's. The map also lists every tagged
  **stack parameter in place**, at `16 + 8j` above the frame record in the caller's outgoing
  area (`Scc/LAYOUT.md` §5, `StackMap.checkMap`): the caller wrote them before its call, so a
  grow-stub map slot at offset 16 or more counts as written (the callee's body copies them into
  its own slots, and no other map lists them). Where the wrapper does not recognise
  the sequence, the slots are reported as their own class (`Fail.grow`), never refused; the
  parameters themselves are defined on entry (the caller passed them).

A write through a slot's address (`Inst.slotAddr`) is not an `Ins.writes`, so an address-taken
tagged slot fails unless it is also written directly first: a refusal, never a wrong table.

`check` refuses a program (scc exits with status 2, as for the tables' check) if a **heap**
slot fails; `fails` lists every failure with its tag, for surveys.

Untrusted: this is a W1-style check in scc, not part of a certificate.
-/

namespace Scc.Cert.DefAssign
open Scc.Cert.Maps

/-- The slots the instructions among `its` write, in order. -/
def writesOf (its : List Item) : List Int :=
  its.foldl (fun acc it => match it with
    | .ins _ _ i => unionI acc i.writes
    | .label _ _ => acc) []

/-- The items after label `a` up to the label `b` (exclusive). -/
def between (items : List Item) (a b : String) : List Item :=
  let rest := (items.dropWhile fun | .label _ l => l != a | _ => true).drop 1
  rest.takeWhile fun | .label _ l => l != b | _ => true

/-- The slots the prologue of `t` writes: those of the items from its entry label (the first of
`paramPts`) up to `bodyStart`. -/
def prologueWrites (t : FnTags) (items : List Item) : List Int :=
  match t.paramPts.head? with
  | some e => writesOf (between items e t.bodyStart)
  | none => []

/-- The lines after the line `l ++ ":"` up to (excluding) the first line `stop` accepts, or
`none` if there is no such label or no such line. -/
def stubLines (lines : List String) (l : String) (stop : String → Bool) : Option (List String) :=
  match lines.dropWhile (· != l ++ ":") with
  | [] => none
  | _ :: rest =>
    let body := rest.takeWhile (!stop ·)
    if body.length < rest.length then some body else none

/-- **The slots written on every path** to each instruction of the body of `t` (see the module
docstring), as bit sets over the function's slot universe: the universe (in first-appearance
order: the prologue's writes, then each instruction's reads, writes and takes), its index, and
the set before each body instruction. The greatest fixpoint of the must analysis, computed by
sweeps in instruction order that update in place (each instruction sees its predecessors' sets
of the same sweep), from the full set down; any such chaotic iteration of the monotone equations
from the top reaches the same greatest fixpoint, and straight-line code needs one sweep and one
more to see no change. -/
def defInSets (t : FnTags) (items : List Item) : Array Int × Std.HashMap Int Nat × Array Nat :=
  let body := bodyOf t items
  let is := insOf body
  let n := is.size
  let lix := labelIdx body
  let entry := prologueWrites t items
  let add (acc : Array Int × Std.HashMap Int Nat) (os : List Int) :=
    os.foldl (fun (u, pos) o => if pos.contains o then (u, pos) else (u.push o, pos.insert o u.size)) acc
  let (univ, pos) := is.foldl (fun acc (_, _, i) => add acc (i.reads ++ i.writes ++ i.takes))
    (add (#[], {}) entry)
  let set (os : List Int) : Nat :=
    os.foldl (fun m o => match pos[o]? with | some j => m ||| (1 <<< j) | none => m) 0
  let full := (1 <<< univ.size) - 1
  let em := set entry
  let w : Array Nat := is.map fun (_, _, i) => set i.writes
  let preds : Array (List Nat) := (List.range n).foldl (fun acc k =>
      (succIdx lix n k (is[k]!).2.2).foldl (fun acc j => acc.modify j (k :: ·)) acc)
    (Array.replicate n [])
  let sweep (d : Array Nat) : Array Nat × Bool :=
    (List.range n).foldl (fun (d, ch) k =>
      let init : Option Nat := if k = 0 then some em else none
      let v := ((preds[k]!).foldl (fun acc p =>
        let o := d[p]! ||| w[p]!
        some (match acc with | some a => a &&& o | none => o)) init).getD full
      if v == d[k]! then (d, ch) else (d.set! k v, true)) (d, false)
  let rec go : Nat → Array Nat → Array Nat
    | 0, d => d
    | f + 1, d =>
      let (d', ch) := sweep d
      if ch then go f d' else d'
  (univ, pos, go (n * (univ.size + 1) + 1) (Array.replicate n full))

/-- **The slots written on every path** to each instruction of the body of `t` (see the module
docstring): `defInSets` as lists in the order of the function's slot universe. -/
def defIn (t : FnTags) (items : List Item) : Array (List Int) :=
  let (univ, _, d) := defInSets t items
  d.map fun m => univ.toList.zipIdx.filterMap fun (o, j) => if m.testBit j then some o else none

/-- A listed slot that is not written on every path to its safe point. -/
structure Fail where
  /-- The function (its entry label). -/
  fn : String
  /-- The safe point's kind and address (byte offset from the start of the text). -/
  kind : Kind
  addr : Nat
  /-- The slot (byte offset from the frame record) and its tag. -/
  slot : Int
  tag : Tag
  /-- A slot of the grow stub's call map whose save sequence was not recognised: not verified
  (module docstring), never refused. -/
  grow : Bool := false
  deriving Repr, BEq, Inhabited

/-- The failure as a line of text. -/
def Fail.render (f : Fail) : String :=
  let k := match f.kind with
    | .blockEntry => "block entry" | .call => "call" | .ret => "ret" | .seqStart => "sequence start"
  let g := match f.tag with | .heap => "heap" | .stack => "stack"
  let why := if f.grow then " (grow stub save word: unverified, its sp-relative saves are not classified as slot writes)" else ""
  s!"{f.fn}: {k} map at {f.addr}: {g} slot {f.slot}{why}"

/-- **The failures of one function** (see the module docstring); an error if its maps do not
compute. -/
def fnFails (saves : String → Option (List Int)) (t : FnTags) (items : List Item)
    (mk : WinMarks := []) : Except String (List Fail) := do
  let ms ← fnMaps t items
  let (wm, _) ← winOf mk t items (liveSlots (bodyOf t items))
  let ms := ms ++ wm
  let is := insOf (bodyOf t items)
  let (_, pos, din) := defInSets t items
  let mem (k : Nat) (o : Int) : Bool := match pos[o]? with
    | some j => (din[k]!).testBit j
    | none => false
  let fn := t.paramPts.headD t.bodyStart
  -- the addresses of the parameter maps (module docstring)
  let pre := t.paramPts.filterMap (labelAddr items)
  -- the body instruction at each address and the call returning to each address (the first,
  -- as `List.lookup` would find it)
  let idx : Std.HashMap Nat Nat := (List.range is.size).foldl (fun m k => m.insertIfNew (is[k]!).1 k) {}
  let calls : Std.HashMap Nat Nat := (List.range is.size).foldl (fun m k =>
    let (a, z, i) := is[k]!
    match i.flow with | .call _ => m.insertIfNew (a + z) k | _ => m) {}
  pure <| ms.flatMap fun m =>
    let have? : Option (Int → Bool) := match m.pt.kind with
      | .blockEntry =>
        if pre.contains m.pt.addr then some (· ≥ 16) else idx[m.pt.addr]?.map mem
      -- a window's sequence-start map, at its `R`: as a block entry's (W7)
      | .seqStart => idx[m.pt.addr]?.map mem
      | .call => match calls[m.pt.addr]? with
        | some k => some fun o => mem k o || (is[k]!).2.2.writes.contains o
        | none => (t.growStub.bind saves).map fun sv =>
          -- the incoming stack parameters, in the caller's outgoing area (module docstring)
          (sv ++ (m.roots.filterMap fun | (.slot o, _) => if o ≥ 16 then some o else none | _ => none)).contains
      | _ => none
    -- the grow stub's call map (a call map at no body call): reported, not verified
    let grow := m.pt.kind == .call && have?.isNone && !calls.contains m.pt.addr
    m.roots.filterMap fun (l, g) => match l with
      | .slot o =>
        if (have?.map (· o)).getD false then none
        else some { fn, kind := m.pt.kind, addr := m.pt.addr, slot := o, tag := g, grow }
      | .reg _ => none

/-- **Every failure** of the functions `fns` on the text `items`; `saves l` is the slots the
grow stub at label `l` writes before its call, if the ISA wrapper recognised its sequence; `mk`
the window markers (none: scc emits no window yet). -/
def fails (fns : List FnTags) (items : List Item) (saves : String → Option (List Int) := fun _ => none)
    (mk : WinMarks := []) : Except String (List Fail) := do
  pure (← fns.mapM (fnFails saves · items mk)).flatten

/-- **The check**: an error listing every heap slot a map lists before it is written on every
path to its safe point. Grow-stub save words (`Fail.grow`) and stack slots are not refused (the grow routine's range test makes an
unwritten one harmless); `fails` lists them. -/
def check (fns : List FnTags) (items : List Item) (saves : String → Option (List Int) := fun _ => none)
    (mk : WinMarks := []) : Except String Unit := do
  let heap := (← fails fns items saves mk).filter fun f => f.tag == .heap && !f.grow
  unless heap.isEmpty do
    throw (s!"definite assignment: {heap.length} heap slot(s) listed in a root map before \
      they are written on every path:\n" ++ "\n".intercalate (heap.map (·.render)))

/-- **The survey form of the check**: an error listing every failure, heap and stack, the
grow stub's unverified save words included (each line says its class). -/
def checkAll (fns : List FnTags) (items : List Item) (saves : String → Option (List Int) := fun _ => none)
    (mk : WinMarks := []) : Except String Unit := do
  let fs ← fails fns items saves mk
  unless fs.isEmpty do
    throw (s!"definite assignment: {fs.length} slot(s) listed in a root map before they are \
      written on every path:\n" ++ "\n".intercalate (fs.map (·.render)))

end Scc.Cert.DefAssign
