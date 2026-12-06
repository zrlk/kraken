import Scc.Lower.Raw
import Scc.Lower.RestrictedX64
import Scc.Lower.KabiX64
import Scc.Cert.MapsCheckX64
import Scc.Test.Src

/-!
# Tests of restricted functions, x86-64 (`Scc.Lower.Restricted`, `Scc.Lower.X64.Restricted`)

On `Scc/Test/restricted/restricted1.w` (`main` → `viaTail`, which tail-calls the restricted `twice`,
which calls the restricted `add3`) and `restricted2.w` (a plain recursion `down` that calls the
restricted `chain` at its bottom), Linux and raw hosts:

* the restricted functions have `checkStack = false` and no stack check in their items (no `%fs`
  read, no grow stub);
* the checked callers of restricted functions check for `need'` (`leaq -(K-8)(%rsp), %rax`, and the
  grow stub's `movl $(K-8), %edi`), with `need'` from the restricted functions' needs;
* every item re-parses, the GC tables check passes, and the listing is printed; with
  with the raw routine table too (`unitE`: the two item rewrites compose);
* a program without restricted functions gives `emitAll`'s items;
* the byte check refuses `reject_restricted_bytes.w` with its message.
-/

namespace Scc.Test.RestrictedX64

open Scc.IR Scc.Emit.X64

def r1Src : String := w_src% "Scc/Test/restricted/restricted1.w"
def r2Src : String := w_src% "Scc/Test/restricted/restricted2.w"
def rbSrc : String := w_src% "Scc/Test/restricted/reject_restricted_bytes.w"
def hello1Src : String := w_src% "Scc/Test/hello1.w"

/-- The lowering for `host`, through `Restricted.apply` as `scc` runs it. -/
def lowered (src : String) (host : Host := .linux) : Except String (Lower.Lowered × List (Sym × Nat)) := do
  let c ← match Frontend.run src with
    | .ok c => pure c
    | .error ds => throw s!"frontend: {ds.map (·.msg)}"
  Lower.Restricted.apply .x64 (← Lower.lowerIRHost { arch := .x64, host } c.prog)

/-- The emission as `scc-x64` makes it (`emitAllR`, then `unitE` with `kabi`). -/
def emitted (src : String) (host : Host := .linux) (kabi : Bool := false) : Except String Lower.X64.Emitted := do
  let (l, _) ← lowered src host
  let e ← Lower.X64.Restricted.emitAllR l
  if kabi then Lower.X64.KabiUnit.unitE e else pure e

/-- The printed lines of a function's items (from its label to its `.size` line). -/
def fnLines (its : List Item) (f : String) : List String :=
  let r := its.dropWhile fun it => it.line? != some s!"{f}:"
  (r.takeWhile fun it => it.line? != some s!"\t.size {f}, .-{f}").filterMap (·.line?)

/-- Whether an emission passes the tables check and prints. -/
def okE (host : Host) (e : Lower.X64.Emitted) : Bool :=
  e.items.all (·.roundTrips) &&
    (Scc.Cert.MapsX64.checkTables { arch := .x64, host } e.low.ir e.items e.safepoints).toOption.isSome &&
    e.listing.toOption.isSome

-- The restricted functions are unchecked; the checked callers get the boundary checks.
/-- info: ([("wc_add3", false), ("wc_twice", false), ("wc_viaTail", true), ("wc_main", true)], [("wc_viaTail", 72)]) -/
#guard_msgs in
#eval match lowered r1Src with
  | .ok (l, cs) => ((l.ir.funcs.filter fun (f : Func) => f.name.startsWith "wc_").map fun (f : Func) => (f.name, f.checkStack), cs)
  | .error e => ([(e, false)], [])
/-- info: [("wc_down", 328)] -/
#guard_msgs in
#eval match lowered r2Src with
  | .ok (_, cs) => cs
  | .error e => [(e, 0)]

-- The prologue and the grow stub of `viaTail` check 72 bytes below the entry stack pointer
-- (`leaq -64(%rsp)` after `push %rbp`); `twice` reads no TCB and has no grow stub.
/-- info: (true, true, true, false, false) -/
#guard_msgs in
#eval match emitted r1Src with
  | .ok e =>
    let v := fnLines e.items "wc_viaTail"
    let t := fnLines e.items "wc_twice"
    (v.contains "\tleaq -64(%rsp), %rax", v.contains "\tmovl $64, %edi", v.contains "\tsubq $16, %rsp",
     t.any (·.contains "%fs"), t.any (·.contains "scc_rt_morestack"))
  | .error _ => (false, false, false, true, true)

#guard [(r1Src, Host.linux), (r1Src, .raw), (r2Src, .linux), (r2Src, .raw)].all fun (s, h) =>
  (emitted s h).toOption.any (okE h)
#guard [r1Src, r2Src].all fun s => (emitted s .raw true).toOption.any (okE .raw)

-- Without restricted functions: the items are `emitAll`'s.
#guard match lowered hello1Src with
  | .ok (l, cs) =>
    cs.isEmpty && match Lower.X64.Restricted.emitAllR l,
        Lower.lowerIRHost { arch := .x64 } l.checked.prog >>= (Lower.X64.emitAll ·) with
      | .ok e, .ok e0 => e.items.map (·.line?) == e0.items.map (·.line?)
      | _, _ => false
  | .error _ => false

-- The byte check.
/-- info: "'chain': a restricted function needs 264 bytes of stack on x64, more than its stack budget of 3 cells allows (64 bytes per cell, 192 bytes); a budget of 5 cells fits" -/
#guard_msgs in
#eval match lowered rbSrc with
  | .ok _ => "accepted" | .error e => e

-- The check constant: up to 4095 as is, above in whole 4 KiB.
#guard Lower.Restricted.checkConst 4095 == 4095 && Lower.Restricted.checkConst 4096 == 4096 &&
  Lower.Restricted.checkConst 4097 == 8192 && Lower.Restricted.maxCheck == 16773120

end Scc.Test.RestrictedX64
