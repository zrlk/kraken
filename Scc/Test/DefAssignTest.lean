import Scc.Cert.DefAssign

/-!
# Tests of the definite-assignment check (`Scc.Cert.DefAssign`)

Toy functions in the tables' item form (`Scc.Cert.Maps.Item`, one byte per instruction): a slot
written on one arm of a branch only and read after the join is listed at the body's entry and at
the join without being written on every path (refused when heap-tagged, listed when
stack-tagged); written in the prologue, it passes; a call's map lists the slots live after the
call, which must be written before it; the grow stub's call map lists the words the stub saves.
-/

namespace Scc.Cert.DefAssignTest
open Scc.Cert.Maps Scc.Cert.DefAssign

/-- `f`: the prologue writes `-8` (and `pre`); the body branches over a write of `-16` and then
reads both. -/
def joinItems (pre : List Int) : List Item :=
  [.label 0 "f", .ins 0 1 { writes := -8 :: pre },
   .label 1 "f.b0", .ins 1 1 { flow := .jcc "f.b2" }, .ins 2 1 { writes := [-16] },
   .label 3 "f.b2", .ins 3 1 { reads := [-16, -8] }, .ins 4 1 { flow := .ret },
   .label 5 "f.end"]

def joinTags (g : Tag) : FnTags :=
  { paramPts := ["f"], bodyStart := "f.b0", bodyEnd := some "f.end", params := [], result := [],
    slots := [(-8, .heap), (-16, g)] }

/-- The reference form of `defIn`: the round-based (Jacobi) iteration over slot lists, as the
check first computed it; `defIn` (bit sets, in-place sweeps) must agree with it. -/
def defInRef (t : FnTags) (items : List Item) : Array (List Int) :=
  let body := bodyOf t items
  let is := insOf body
  let n := is.size
  let lix := labelIdx body
  let entry := prologueWrites t items
  let univ := is.toList.foldl (fun acc (_, _, i) => unionI acc (i.reads ++ i.writes ++ i.takes)) entry
  let preds : Array (List Nat) := (List.range n).foldl (fun acc k =>
      (succIdx lix n k (is[k]!).2.2).foldl (fun acc j => acc.modify j (k :: ·)) acc)
    (Array.replicate n [])
  let step (d : Array (List Int)) : Array (List Int) :=
    (Array.range n).map fun k =>
      let outs := (preds[k]!).map fun p => unionI (d[p]!) (is[p]!).2.2.writes
      let ins := if k = 0 then entry :: outs else outs
      if ins.isEmpty then univ else univ.filter fun o => ins.all (·.contains o)
  let rec go : Nat → Array (List Int) → Array (List Int)
    | 0, d => d
    | f + 1, d =>
      let d' := step d
      if d' == d then d else go f d'
  go ((n + 1) * (univ.length + 1)) (Array.replicate n univ)

def failsOf (t : FnTags) (items : List Item) : List (Kind × Nat × Int × Tag) :=
  match fails [t] items with
  | .ok fs => fs.map fun f => (f.kind, f.addr, f.slot, f.tag)
  | .error _ => [(.seqStart, 0, 0, .stack)]

-- the must analysis: before the body's first instruction only the prologue's slot; after the
-- branch the fall-through's write is still to come; at the join and the `ret` only the
-- prologue's again
#guard (defIn (joinTags .heap) (joinItems [])).toList == [[-8], [-8], [-8], [-8]]
-- the join's map lists -16 (live on the branch path), at the body's entry and at the join
#guard failsOf (joinTags .heap) (joinItems []) == [(.blockEntry, 1, -16, .heap), (.blockEntry, 3, -16, .heap)]
#guard (DefAssign.check [joinTags .heap] (joinItems [])).toOption.isNone
-- stack-tagged: listed by `fails`, not refused by `check`
#guard failsOf (joinTags .stack) (joinItems []) == [(.blockEntry, 1, -16, .stack), (.blockEntry, 3, -16, .stack)]
#guard (DefAssign.check [joinTags .stack] (joinItems [])).toOption.isSome
#guard (checkAll [joinTags .stack] (joinItems [])).toOption.isNone
-- written in the prologue: nothing fails
#guard failsOf (joinTags .heap) (joinItems [-16]) == []
#guard (DefAssign.check [joinTags .heap] (joinItems [-16])).toOption.isSome

/-- `g`: a loop whose body writes `-8` after a call that keeps `-8` live (`scc_stackmap` entry
at the return address 3); `w` decides whether the slot is written before the loop. -/
def callItems (w : Bool) : List Item :=
  [.label 0 "g", .ins 0 1 { writes := if w then [-8] else [] },
   .label 1 "g.b0", .ins 1 1 {}, .ins 2 1 { flow := .call "h" },
   .ins 3 1 { reads := [-8] }, .ins 4 1 { writes := [-8], flow := .jmp "g.b0" },
   .label 5 "g.end"]

def callTags : FnTags :=
  { paramPts := ["g"], bodyStart := "g.b0", bodyEnd := some "g.end", params := [], result := [],
    slots := [(-8, .heap)], callRes := [[]], stackmap := [(3, [], [-8])] }

-- not written before the loop: the body's entry, the call's map and the return address's entry
-- all list -8 unwritten on the first iteration
#guard failsOf callTags (callItems false) ==
  [(.blockEntry, 1, -8, .heap), (.call, 3, -8, .heap), (.blockEntry, 3, -8, .heap)]
#guard failsOf callTags (callItems true) == []

/-- `k`: a grow stub at `k.stk` saving `-24` (if `s`) before its call of the trampoline: its
call map is reported (unverified) either way. -/
def growItems (s : Bool) : List Item :=
  [.label 0 "k", .ins 0 1 { flow := .jcc "k.stk" },
   .label 1 "k.b0", .ins 1 1 { flow := .ret },
   .label 2 "k.stk", .ins 2 1 { writes := if s then [-24] else [] },
   .ins 3 1 { flow := .call "scc_rt_morestack" }, .ins 4 1 { flow := .jmp "k" }]

def growTags : FnTags :=
  { paramPts := ["k"], bodyStart := "k.b0", bodyEnd := some "k.stk", params := [(.reg 7, .heap)],
    result := [], slots := [], growStub := some "k.stk", stackmap := [(4, [], [-24])],
    argSaves := [(7, -24), (6, -32)] }

#guard failsOf growTags (growItems true) == [(.call, 4, -24, .heap)]
#guard (match fails [growTags] (growItems true) with | .ok fs => fs.all (·.grow) | .error _ => false)
#guard (DefAssign.check [growTags] (growItems false)).toOption.isSome
-- with the stub's saves known: a saved word passes, an unsaved one fails, a stack parameter in
-- the caller's outgoing area (offset 16 or more) passes
#guard (match fails [{ growTags with
      params := [(.reg 7, .heap), (.reg 6, .heap), (.slot 16, .heap)]
      stackmap := [(4, [], [-24, -32, 16])] }] (growItems true)
    (fun l => if l == "k.stk" then some [-24] else none) with
  | .ok fs => fs.map (fun f => (f.slot, f.grow)) == [(-32, false)]
  | .error _ => false)
-- the maps at the prologue's block entries (`paramPts`, here the symbol `k`): a stack parameter
-- in place (offset 16 or more) passes, a slot below 16 there fails
#guard (match fails [{ growTags with
      params := [(.reg 7, .heap), (.slot 16, .heap)], stackmap := [(4, [], [-24, 16])] }]
    (growItems true) (fun l => if l == "k.stk" then some [-24] else none) with
  | .ok fs => fs.isEmpty
  | .error _ => false)
#guard (match fails [{ growTags with
      params := [(.reg 7, .heap), (.slot 8, .heap)], stackmap := [(4, [], [-24, 8])] }]
    (growItems true) (fun l => if l == "k.stk" then some [-24] else none) with
  | .ok fs => fs.map (fun f => (f.kind, f.addr, f.slot)) == [(.blockEntry, 0, 8), (.call, 4, 8)]
  | .error _ => false)

-- `defIn` agrees with the reference iteration on every case above
#guard [joinItems [], joinItems [-16]].all fun is =>
  [joinTags .heap, joinTags .stack].all fun t => defIn t is == defInRef t is
#guard [callItems false, callItems true].all fun is => defIn callTags is == defInRef callTags is
#guard [growItems false, growItems true].all fun is => defIn growTags is == defInRef growTags is


/-! ### Torn-read windows: the sequence-start map at `R` checked as a block entry -/

/-- `w`: the entry writes `-8` on one arm only (`pre` adds prologue writes); the join falls into
the window `0` (`R` at 5, `S` at 6, `C` at 9, `F` at 11), whose success path reads `-8`. -/
def winItems (pre : List Int) : List Item :=
  [.label 0 "w", .ins 0 1 { writes := pre },
   .label 1 "w.b0", .ins 1 1 { flow := .jcc "w.b3" }, .ins 2 1 { writes := [-8] },
   .label 3 "w.b3", .ins 3 1 {}, .ins 4 1 {},
   .label 5 (twName "R" "0"), .ins 5 1 {}, .label 6 (twName "S" "0"), .ins 6 1 {}, .ins 7 1 {},
   .ins 8 1 { flow := .jcc (twName "F" "0") },
   .label 9 (twName "C" "0"), .ins 9 1 { reads := [-8] }, .ins 10 1 { flow := .ret },
   .label 11 (twName "F" "0"), .ins 11 1 { flow := .call "yield" }, .ins 12 1 { flow := .jmp "w.b3" },
   .label 13 "w.end"]

def winTags : FnTags :=
  { paramPts := ["w"], bodyStart := "w.b0", bodyEnd := some "w.end", params := [], result := [],
    slots := [(-8, .heap)], callRes := [[]], stackmap := [(12, [], [-8])] }

def winMk : WinMarks := [("0", [(.reg 3, .heap)])]

-- defassign_seqstart: `-8` is listed at `R` (5) but written on one arm only: the sequence-start
-- map's failure is reported (with the block entry's at the join), and the check refuses it
#guard (match fails [winTags] (winItems []) (mk := winMk) with
  | .ok fs => fs.any fun f => f.kind == .seqStart && f.addr == 5 && f.slot == -8
  | .error _ => false)
#guard (DefAssign.check [winTags] (winItems []) (mk := winMk)).toOption.isNone
-- written in the prologue, it passes, the sequence-start map included
#guard (DefAssign.check [winTags] (winItems [-8]) (mk := winMk)).toOption.isSome
#guard (match fails [winTags] (winItems [-8]) (mk := winMk) with
  | .ok fs => fs.isEmpty | .error _ => false)
-- without markers, the window's labels have no marker: the maps do not compute
#guard (DefAssign.check [winTags] (winItems [-8])).toOption.isNone

end Scc.Cert.DefAssignTest
