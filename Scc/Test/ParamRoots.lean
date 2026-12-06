import Scc.Cert.MapsCompute
import Scc.IR.StackMap
import Scc.Frontend
import Scc.Lower.Program

/-!
# Every tagged parameter at the prologue's safe points (untrusted)

The root maps at a function's prologue (its symbol, frameless, and the stack check `.L{f}.chk`
on x64; on AArch64 one address) and at its grow stub's call must name the same parameters, all
of them tagged, live on entry or not: the stub reloads every argument register after
`scc_rt_morestack`, so a parameter listed at one point and not the other is either reloaded
unmarked (a stale root) or never seen (a missing root). This test checks it on the IR's
signature, so it also sees parameters that are dead on entry, which no check on the text can
(the text never shows a dead parameter's tag).

For each test program, both ISAs (`argRegs` 6 and 8: `Scc.Test.ParamRootsX64`,
`Scc.Test.ParamRootsA64`, which cannot share a module), and each function `f` of the tables
(`MapsX64.fnTagsX64`, `MapsA64.fnTagsA64` and `Maps.compute`):

* (i) the map at each of `f`'s prologue block entries (`FnTags.paramPts`) lists exactly the
  tagged parameters by signature: parameter `i` in its argument register if `i < k`, else the
  slot `16 + 8(i - k)` in the caller's outgoing area;
* (ii) `StackMap.checkMap f` lists every tagged parameter, in the list of its tag;
* (iii) the map at the grow stub's return address lists exactly the save words of the same
  parameters (x64 `-8(i+1)`, AArch64 `8i - 64` for a register parameter, the slot in place for
  a stack parameter), with the same tags.

The counts per program show what was checked (functions, tagged parameters, tagged stack
parameters).
-/

namespace Scc.Test.ParamRoots
open Scc.Cert Scc.Cert.Maps

/-- What the checks need of an ISA. -/
structure Isa where
  arch : Arch
  /-- The number of argument registers. -/
  nArgs : Nat
  /-- The root location of argument register `i`. -/
  regLoc : Nat → Option Loc
  /-- The grow stub's save word of register parameter `i`. -/
  saveOff : Nat → Int
  /-- The text items and the functions' tags of an IR program. -/
  fnTags : IR.Program → Except String (List Item × List FnTags)

/-- The tag of register `v` of `f`, from the IR alone. -/
def tagOf (f : IR.Func) (v : IR.Reg) : Option Tag :=
  if f.heapRegs.contains v then some .heap else if f.stackRegs.contains v then some .stack else none

/-- The tagged parameters of `f` with their indices. -/
def tagged (f : IR.Func) : List (Nat × IR.Reg × Tag) :=
  f.params.zipIdx.filterMap fun (v, i) => (tagOf f v).map ((i, v, ·))

/-- Where parameter `i` is found at the prologue's block entries (`save = false`) and at the
grow stub's call (`save = true`): a register parameter in its register or its save word, a stack
parameter in place. -/
def locOf (isa : Isa) (save : Bool) (i : Nat) : Option Loc :=
  if i < isa.nArgs then (if save then some (.slot (isa.saveOff i)) else isa.regLoc i)
  else some (.slot (16 + 8 * ((i - isa.nArgs : Nat) : Int)))

/-- The roots that name the tagged parameters of `f`. -/
def expected (isa : Isa) (save : Bool) (f : IR.Func) : List (Loc × Tag) :=
  (tagged f).filterMap fun (i, _, g) => (locOf isa save i).map (·, g)

/-- Equal as sets, and of the same length (no duplicates on either side). -/
def sameSet (a b : List (Loc × Tag)) : Bool :=
  a.length == b.length && a.all b.contains && b.all a.contains

/-- The violations of (i)–(iii) in function `f` with tags `t`, on the text `items` with the
tables' maps `ms`. -/
def fnIssues (isa : Isa) (items : List Item) (ms : List RootMap) (f : IR.Func) (t : FnTags) :
    List String :=
  let check (what : String) (pt : Option SafePt) (want : List (Loc × Tag)) : List String :=
    match pt with
    | none => [s!"{f.name}: no {what}"]
    | some pt => match (ms.filter (·.pt == pt)).map (·.roots) with
      | [] => [s!"{f.name}: no map at {what}"]
      | rs => if rs.all (sameSet · want) then [] else
        [s!"{f.name}: {what} lists {repr rs}, the signature {repr want}"]
  let pre := t.paramPts.flatMap fun l =>
    check l ((labelAddr items l).map (⟨.blockEntry, ·⟩)) (expected isa false f)
  let e := IR.StackMap.checkMap f
  let cm := (tagged f).filterMap fun (_, v, g) =>
    let l := match g with | .heap => e.heap | .stack => e.stack
    if l.contains v then none else some s!"{f.name}: checkMap omits parameter {v}"
  let grow := match t.growStub with
    | none => []
    | some l => check s!"grow stub {l}"
        ((growCall items l).map fun (a, z, _) => ⟨.call, a + z⟩) (expected isa true f)
  pre ++ (if f.checkStack then cm else []) ++ grow

/-- The violations in the program from source `src` on `isa`, or the counts: functions,
tagged parameters, tagged stack parameters. -/
def report (isa : Isa) (src : String) : String :=
  let r : Except String String := do
    let c ← match Frontend.run src with
      | .ok c => pure c
      | .error _ => throw "frontend"
    let p ← Lower.lowerProgram { arch := isa.arch } c
    let (items, fns) ← isa.fnTags p
    let t ← compute fns items
    let issues := (p.funcs.zip fns).flatMap fun (f, ft) => fnIssues isa items t.maps f ft
    let params := p.funcs.foldl (fun n f => n + (tagged f).length) 0
    let stack := p.funcs.foldl (fun n f => n + ((tagged f).filter (·.1 ≥ isa.nArgs)).length) 0
    pure <| if issues.isEmpty then s!"ok: {p.funcs.length} functions, {params} params, {stack} stack"
      else "\n".intercalate issues
  match r with | .ok s => s | .error e => s!"error: {e}"

end Scc.Test.ParamRoots
