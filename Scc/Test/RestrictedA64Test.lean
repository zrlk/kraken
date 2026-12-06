import Scc.Lower.Raw
import Scc.Lower.RestrictedA64
import Scc.Lower.KabiA64
import Scc.Cert.MapsCheckA64
import Scc.Test.Src

/-!
# Tests of restricted functions, AArch64 (`Scc.Lower.Restricted`, `Scc.Lower.A64.Restricted`)

As `Scc.Test.RestrictedX64` on AArch64: the restricted functions read no TCB and have no grow stub;
a checked caller of a restricted function checks `sub x9, sp, #K` and allocates its frame with
`sub sp, sp, #F`, and its grow stub passes `K`; every item re-parses, the GC tables check passes
and the listing is printed (also with the raw routine table, `unitE`); a program without restricted functions gives
`emitAll`'s items; the byte check refuses `reject_restricted_bytes.w`. Also: a check constant above
4095 (a multiple of 4096) is one `sub x9, sp, #k, lsl #12`, which the tables check accepts.
-/

namespace Scc.Test.RestrictedA64

open Scc.IR Scc.Emit.A64

def r1Src : String := w_src% "Scc/Test/restricted/restricted1.w"
def r2Src : String := w_src% "Scc/Test/restricted/restricted2.w"
def rbSrc : String := w_src% "Scc/Test/restricted/reject_restricted_bytes.w"
def hello1Src : String := w_src% "Scc/Test/hello1.w"

/-- The lowering for `host`, through `Restricted.apply` as `scc` runs it. -/
def lowered (src : String) (host : Host := .linux) : Except String (Lower.Lowered × List (Sym × Nat)) := do
  let c ← match Frontend.run src with
    | .ok c => pure c
    | .error ds => throw s!"frontend: {ds.map (·.msg)}"
  Lower.Restricted.apply .arm (← Lower.lowerIRHost { arch := .arm, host } c.prog)

/-- The emission as `scc-arm` makes it (`emitAllR`, then `unitE` with `kabi`). -/
def emitted (src : String) (host : Host := .linux) (kabi : Bool := false) : Except String Lower.A64.Emitted := do
  let (l, _) ← lowered src host
  let e ← Lower.A64.Restricted.emitAllR l
  if kabi then Lower.A64.KabiUnit.unitE e else pure e

/-- The printed lines of a function's items (from its label to the next function). -/
def fnLines (its : List Item) (f : String) : List String :=
  let r := its.dropWhile fun it => it.render != s!"{f}:"
  ((r.take 1) ++ (r.drop 1).takeWhile fun it => !(it.render.startsWith "\t.p2align")).map (·.render)

/-- Whether an emission passes the tables check and prints. -/
def okE (host : Host) (e : Lower.A64.Emitted) : Bool :=
  roundTrips e.items &&
    (Scc.Cert.MapsA64.checkTables { arch := .arm, host } e.low.ir e.items e.safepoints).toOption.isSome &&
    e.listing.toOption.isSome

/-- info: ([("wc_add3", false), ("wc_twice", false), ("wc_viaTail", true), ("wc_main", true)], [("wc_viaTail", 80)]) -/
#guard_msgs in
#eval match lowered r1Src with
  | .ok (l, cs) => ((l.ir.funcs.filter fun (f : Func) => f.name.startsWith "wc_").map fun (f : Func) => (f.name, f.checkStack), cs)
  | .error e => ([(e, false)], [])

/-- info: (true, true, true, false, false, false) -/
#guard_msgs in
#eval match emitted r1Src with
  | .ok e =>
    let v := fnLines e.items "wc_viaTail"
    let t := fnLines e.items "wc_twice"
    (v.contains "\tsub x9, sp, #80", v.contains "\tsub sp, sp, #32", v.contains "\tmovz x0, #80",
     v.any (·.startsWith "\tadd sp, x9"), t.any (·.contains "tpidr_el0"), t.any (·.contains "scc_rt_morestack"))
  | .error _ => (false, false, false, true, true, true)

#guard [(r1Src, Host.linux), (r1Src, .raw), (r2Src, .linux), (r2Src, .raw)].all fun (s, h) =>
  (emitted s h).toOption.any (okE h)
#guard [r1Src, r2Src].all fun s => (emitted s .raw true).toOption.any (okE .raw)

-- A check constant above 4095: `need' = 5000` checks 8192, one shifted immediate.
#guard match lowered r1Src with
  | .ok (l, _) => match Lower.A64.emitAll l >>= (Lower.A64.Restricted.foldChecks · [("wc_viaTail", 5000)]) with
    | .ok e => okE .linux e && (fnLines e.items "wc_viaTail").contains "\tsub x9, sp, #2, lsl #12" &&
        (fnLines e.items "wc_viaTail").contains "\tmovz x0, #8192"
    | .error _ => false
  | .error _ => false

-- Without restricted functions: the items are `emitAll`'s.
#guard match lowered hello1Src with
  | .ok (l, cs) =>
    cs.isEmpty && match Lower.A64.Restricted.emitAllR l,
        Lower.lowerIRHost { arch := .arm } l.checked.prog >>= (Lower.A64.emitAll ·) with
      | .ok e, .ok e0 => e.items.map (·.render) == e0.items.map (·.render)
      | _, _ => false
  | .error _ => false

/-- info: "'chain': a restricted function needs 272 bytes of stack on arm, more than its stack budget of 3 cells allows (64 bytes per cell, 192 bytes); a budget of 5 cells fits" -/
#guard_msgs in
#eval match lowered rbSrc with
  | .ok _ => "accepted" | .error e => e

end Scc.Test.RestrictedA64
