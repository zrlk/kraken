import Scc.Lower.LvbProgram
import Scc.Test.MapTest

/-!
# The loaded-value barrier's lowering (`scc --gc lvb`, temporary IR form)

Checks on the IR `Scc.Lower.lowerCheckedLvb` gives (`Scc.Lower.Lvb`):

* with the barrier off, the lowering is `lowerChecked`'s, the same program;
* in the code blocks and thread trampolines, every load of a trace word is
  followed by a barrier on it (a call of the heal routine with that register
  as its value and result), and no scalar word gets one;
* the heal routine's base is a trace word (or 0, the trampolines' argument
  words), its displacement an immediate or a scalar;
* no register holding an address derived from a base (`cellAddrs`' `tb`/`sb`)
  is live at a barrier's join block or across the heal call, and every
  register live across a safepoint has a kind (`Scc.Test.Maps.mapIssues`);
* the displacements for a `Ptr` cell, a `Loc` cell, a product of two trace
  words, and a locative with a register offset word;
* a restricted function's barrier reads the mask from the TCB, as other code's
  does, and the lowering adds no data word for the mask;
* `force` adds the mask stores and nothing else to the barriers;
* a `cas` on a trace-word cell calls the check routine before the compare-and-swap, and
  heals a failed CAS's word and retries (a heal call on the CAS's result, then a branch
  back to the CAS's block); on an `Int` cell it has neither.
-/

namespace Scc.Test.Lvb
open Scc.IR Scc.Lower

/-- Frontend and lowering with barrier mode `m` (the default configuration). -/
def lowerL (m : Lvb.Mode) (src : String) : Except String Program := do
  let c ← match Frontend.run src with
    | .ok c => pure c
    | .error ds => throw (String.intercalate "\n" (ds.map (·.render "input")))
  (·.ir) <$> lowerCheckedLvb m {} c

/-- `lowerChecked`'s IR, for comparison. -/
def lowerC (src : String) : Except String Program := do
  let c ← match Frontend.run src with
    | .ok c => pure c
    | .error ds => throw (String.intercalate "\n" (ds.map (·.render "input")))
  (·.ir) <$> lowerChecked {} c

/-- The functions the barrier is emitted in: code blocks and thread trampolines. -/
def barred (f : Func) : Bool :=
  f.name.startsWith "wc_" || f.name.startsWith "scc_rt_thr_"

/-- The heal calls of `f`: `(result, base, disp, value)`. -/
def heals (f : Func) : List (List Reg × Operand × Operand × Operand) :=
  f.blocks.flatMap fun b => b.insts.filterMap fun
    | .call ds g [b, d, v] => if g == Lvb.healSym then some (ds, b, d, v) else none
    | _ => none

/-- The registers `f`'s compare-and-swap instructions write (scalars: only compared). -/
def casDsts (f : Func) : List Reg :=
  f.blocks.flatMap fun b => b.insts.filterMap fun | .cas d .. => some d | _ => none

/-- A register holding an address derived from a base (`cellAddrs`). -/
def derived (r : Reg) : Bool := r.startsWith "tb%" || r.startsWith "sb%"

/-- The violations of the barrier rules in `f` (see the module docstring). -/
def issues (f : Func) : List String :=
  if !barred f then [] else
  let hs := heals f
  let traceLoads := f.blocks.flatMap fun b => b.insts.filterMap fun
    | .load _ .w64 d _ => if f.heapRegs.contains d then some d else none
    | _ => none
  let missing := traceLoads.filter (fun d => !hs.any fun (ds, _, _, v) => ds == [d] && v == .reg d)
    |>.map (s!"{f.name}: trace load into {·} has no barrier")
  let shape := hs.filterMap fun (ds, b, d, v) =>
    -- a load's barrier heals the loaded register in place; a `cas` heals the word the CAS
    -- read (a scalar) into a fresh trace register (`casCell`)
    let okV := match ds, v with
      | [r], .reg r' => f.heapRegs.contains r && (r == r' || (casDsts f).contains r')
      | _, _ => false
    let okB := match b with | .reg r => f.heapRegs.contains r | .imm w => w == 0
    let okD := match d with | .reg r => f.scalarRegs.contains r | .imm _ => true
    if okV && okB && okD then none else some s!"{f.name}: heal call of bad shape {repr (ds, b, d, v)}"
  let ins := StackMap.liveIns f
  let joins := f.blocks.filterMap fun b =>
    if b.label.startsWith "lvb_ok" then
      let live := ((ins.find? (·.1 == b.label)).map (·.2)).getD []
      if live.any derived then some s!"{f.name}: a derived address is live at {b.label}" else none
    else none
  let across := ((StackMap.callLives f).flatten.filterMap id).filter (·.any derived) |>.map
    fun _ => s!"{f.name}: a derived address is live across a call"
  missing ++ shape ++ joins ++ across ++ Maps.mapIssues f

/-- The violations in a program, and its number of barriers. -/
def report (p : Except String Program) : String :=
  match p with
  | .error e => s!"error: {e}"
  | .ok p =>
    let is := p.funcs.flatMap issues
    let n := p.funcs.foldl (fun n f => n + (heals f).length) 0
    if is.isEmpty then s!"ok: {n} barriers" else String.intercalate "\n" is

/-- The heal displacements of function `g`, in order. -/
def disps (g : Sym) (p : Except String Program) : List Operand :=
  match p with
  | .ok p => ((p.funcs.find? (·.name == g)).map fun f => (heals f).map (·.2.2.1)).getD []
  | .error _ => []

/-- Whether the barrier off gives `lowerChecked`'s program. -/
def offSame (src : String) : Bool :=
  match lowerL .off src, lowerC src with
  | .ok a, .ok b => a == b
  | _, _ => false

/-! ## Small programs -/

/-- A `Ptr` cell: one trace word at `traceBias` below the base. -/
def srcPtr : String := "
def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let p = publish c0
  let c1 = new[Ptr pub Int] p
  let q = publish c1
  let pp = load q
  let v = load pp
  ret v
"

/-- A product of two trace words: two barriers, 8 bytes apart. -/
def srcPair : String := "
def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let p = publish c0
  let pq = (p, p)
  let c1 = new[Ptr pub Int * Ptr pub Int] pq
  let q = publish c1
  let ab = load q
  let (a, b) = ab
  let v = load a
  let w = load b
  let s = v + w
  ret s
"

/-- A locative with a register offset word (`h`'s parameter): the displacement
is computed from it; and a buffer of `Loc` elements (base trace, offset
scalar): one barrier per element load, on the base. Exit status 19. -/
def srcLoc : String := "
def h(l : Loc pub (Ptr pub Int)) : Int =
  let p = load l
  let v = load p
  ret v

def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 7
  let p = publish c0
  let v7 = load p
  let x = v7 + 5
  let q = (x, p)
  let c1 = new[Int * Ptr pub Int] q
  let c = publish c1
  let l1 = fld 1 c
  let w = h(l1)
  let r = (x, x)
  let c2 = new[Int * Int] r
  let c2p = publish c2
  let m1 = fld 1 c2p
  let k = 2
  let n = nameI k
  let lb = newBuf[Loc pub Int] n
  let lb1 = bufInit lb 0 m1
  let lb2 = bufInit lb1 1 m1
  let ll = load lb2[1]
  let lv = load ll
  let t = w + lv
  ret t
"

/-- A restricted function that loads a trace word. Exit status 42. -/
def srcRst : String := "
restricted[fuel 16, stack 8] def rd(p : Ptr pub (Ptr pub Int)) : Int =
  let q = load p
  let v = load q
  ret v

def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 42
  let p = publish c0
  let c1 = new[Ptr pub Int] p
  let q = publish c1
  let v = rd(q)
  ret v
"

/-- info: ok: 1 barriers -/
#guard_msgs in #eval IO.println (report (lowerL .on srcPtr))

/-- info: ok: 2 barriers -/
#guard_msgs in #eval IO.println (report (lowerL .on srcPair))

/-- info: ok: 2 barriers -/
#guard_msgs in #eval IO.println (report (lowerL .on srcLoc))

/-- info: ok: 1 barriers -/
#guard_msgs in #eval IO.println (report (lowerL .on srcRst))

-- The displacements: a `Ptr` cell's trace word at 16 (`traceBias`) below the base; the two
-- words of a product at 16 and 24; slot 1 of a buffer of `Loc` elements (stride one trace
-- word) at 24; through a locative with a register offset word, a register.
#guard disps "wc_main" (lowerL .on srcPtr) == [.imm 16]
#guard disps "wc_main" (lowerL .on srcPair) == [.imm 16, .imm 24]
#guard disps "wc_main" (lowerL .on srcLoc) == [.imm 24]
#guard match disps "wc_h" (lowerL .on srcLoc) with | [.reg _] => true | _ => false
#guard disps "wc_rd" (lowerL .on srcRst) == [.imm 16]

-- The register displacement is `hi(off) + 16`, built in the slow block only.
#guard match lowerL .on srcLoc with
  | .ok p => match p.funcs.find? (·.name == "wc_h") with
    | some f => f.blocks.any fun b => b.label.startsWith "lvb_slow" &&
        b.insts.any (fun | .bin .lshr _ (.reg "l.1") (.imm 32) => true | _ => false) &&
        b.insts.any (fun | .bin .add _ (.reg _) (.imm 16) => true | _ => false)
    | none => false
  | .error _ => false

-- A restricted function's barrier reads the mask from the TCB (`getTp`, then the load of
-- `Tcb.badMask`), as a code block's does, and takes no address of a data symbol.
#guard match lowerL .on srcRst, lowerL .on srcPtr with
  | .ok p, .ok q => match p.funcs.find? (·.name == "wc_rd"), q.funcs.find? (·.name == "wc_main") with
    | some r, some m =>
      let has (f : Func) (q : Inst → Bool) := f.blocks.any fun b => b.insts.any q
      let readsTcb (f : Func) := has f (· matches .getTp _) &&
        has f (fun | .load _ _ _ ⟨_, 48⟩ => true | _ => false)
      readsTcb r && readsTcb m && !has r (· matches .la ..) && Tcb.badMask == 48
    | _, _ => false
  | _, _ => false

-- No data symbol for the mask: under `on` and `force` the data are the barrier-free lowering's.
#guard match lowerL .on srcRst, lowerL .force srcRst, lowerC srcRst with
  | .ok a, .ok b, .ok c =>
    a.data.map (·.name) == c.data.map (·.name) && b.data.map (·.name) == c.data.map (·.name)
  | _, _, _ => false

-- The checks bite: without the barrier, every trace load is reported.
/--
info: wc_main: trace load into pp%2 has no barrier
-/
#guard_msgs in #eval IO.println (report (lowerL .off srcPtr))

-- The fixtures (the spawning ones include the trampolines' argument barriers).
/-- info: ok: 3 barriers -/
#guard_msgs in #eval IO.println (report (lowerL .on (w_src% "Scc/Test/hello.w")))

/-- info: ok: 3 barriers -/
#guard_msgs in #eval IO.println (report (lowerL .on (w_src% "Scc/Test/layout.w")))

/-- info: ok: 3 barriers -/
#guard_msgs in #eval IO.println (report (lowerL .on (w_src% "Scc/Test/handoff.w")))

/-- info: ok: 2 barriers -/
#guard_msgs in #eval IO.println (report (lowerL .on (w_src% "Scc/Test/iflt2.w")))

-- `force` changes only the trampolines (the mask store) and adds the same barriers.
#guard match lowerL .on (w_src% "Scc/Test/hello.w"), lowerL .force (w_src% "Scc/Test/hello.w") with
  | .ok a, .ok b =>
    let same := (a.funcs.zip b.funcs).filter fun (f, g) => f != g
    a.funcs.length == b.funcs.length &&
    same.all (fun (f, _) => f.name == "scc_rt_main" || f.name.startsWith "scc_rt_thr_") &&
    (same.map (·.1.name)).contains "scc_rt_main" &&
    a.data.length == b.data.length
  | _, _ => false

/-- `lowerWithMarksLvb` with the barrier off is `lowerWithMarks` (the copy has not drifted). -/
def copySame (src : String) : Bool :=
  match Frontend.run src with
  | .ok c => match lowerWithMarksLvb .off {} c, lowerWithMarks {} c with
    | .ok a, .ok b => a.1 == b.1 && a.2.map (·.1) == b.2.map (·.1)
    | _, _ => false
  | .error _ => false

#guard copySame (w_src% "Scc/Test/hello.w") && copySame (w_src% "Scc/Test/layout.w") &&
  copySame (w_src% "Scc/Test/handoff.w") && copySame (w_src% "Scc/Test/iflt2.w") &&
  copySame (w_src% "Scc/Test/spawni.w") && copySame srcRst

/-! ## `cas` -/

/-- `cas` on a trace-word cell and on an `Int` cell. Exit status 3. -/
def srcCas : String := "
def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let p = publish c0
  let n = null : Ptr? pub Int
  let c1 = new[Ptr? pub Int] n
  let q = publish c1
  cas q n -> p as t then
    cas p 0 -> 1 as t2 then
      ret 3
    else
      ret 2
  else
    ret 1
"

/-- In `f`, in block order: the blocks holding a check call, a `cas`, a heal call on a
`cas` result, and a branch from the heal back to a block with a `cas`. -/
def casShape (f : Func) : List Nat × List Nat × List Nat × Bool :=
  let idx (q : Block → Bool) := (f.blocks.zipIdx.filter (q ·.1)).map (·.2)
  let chk := idx fun b => b.insts.any fun | .call _ g _ => g == Lvb.checkCasSym | _ => false
  let cas := idx fun b => b.insts.any (· matches .cas ..)
  let heal := idx fun b => b.insts.any fun
    | .call _ g [_, _, .reg v] => g == Lvb.healSym && (casDsts f).contains v | _ => false
  let casLabels := (f.blocks.filter fun b => b.insts.any (· matches .cas ..)).map (·.label)
  let back := heal.all fun i => match f.blocks[i]? with
    | some b => match b.term with | .br .eq _ _ t _ => casLabels.contains t | _ => false
    | none => false
  (chk, cas, heal, back)

-- Under `on`: one check call, before the trace-word CAS (in an earlier block); two CASes
-- (the trace-word one in its retry block, the `Int` one plain); one heal on the trace-word
-- CAS's result, branching back to its block; and no barrier issue.
#guard match lowerL .on srcCas with
  | .ok p => match p.funcs.find? (·.name == "wc_main") with
    | some f => match casShape f with
      | ([c], [a, _], [h], true) => c < a && a < h
      | _ => false
    | none => false
  | .error _ => false

/-- info: ok: 1 barriers -/
#guard_msgs in #eval IO.println (report (lowerL .on srcCas))

-- The check routine is in the program only when a trace-word `cas` calls it.
#guard match lowerL .on srcCas, lowerL .on srcPtr with
  | .ok a, .ok b => (a.funcs.any (·.name == Lvb.checkCasSym)) && !(b.funcs.any (·.name == Lvb.checkCasSym))
  | _, _ => false

-- Without the barrier: plain CASes, no check, no heal.
#guard match lowerL .off srcCas with
  | .ok p => match p.funcs.find? (·.name == "wc_main") with
    | some f => match casShape f with
      | ([], [_, _], [], true) => true
      | _ => false
    | none => false
  | .error _ => false

-- The barrier off: exactly `lowerChecked`'s program, on every fixture tested here.
#guard offSame (w_src% "Scc/Test/hello.w") && offSame (w_src% "Scc/Test/layout.w") &&
  offSame (w_src% "Scc/Test/handoff.w") && offSame (w_src% "Scc/Test/iflt2.w") &&
  offSame srcPtr && offSame srcPair && offSame srcLoc && offSame srcRst && offSame srcCas

-- Sums (`Scc.Lower.Sum`): the copies agree with the barrier off, and with it on every trace
-- load (a niche word, a wide sum's reference payload) gets its barrier.
#guard copySame (w_src% "Scc/Test/sum_niche.w") && copySame (w_src% "Scc/Test/sum_wide.w") &&
  copySame (w_src% "Scc/Test/sum_nested.w") &&
  offSame (w_src% "Scc/Test/sum_niche.w") && offSame (w_src% "Scc/Test/sum_wide.w") &&
  offSame (w_src% "Scc/Test/sum_nested.w")

#guard [w_src% "Scc/Test/sum_niche.w", w_src% "Scc/Test/sum_wide.w", w_src% "Scc/Test/sum_nested.w"].all
  fun src => (report (lowerL .on src)).startsWith "ok"

end Scc.Test.Lvb
