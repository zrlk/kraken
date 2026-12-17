import Scc.Lower.Raw
import Scc.Be.DriverX64
import Scc.Test.Src

/-!
# Restricted functions through the IR passes, x86-64 (`Scc.Be.EmitX64.passesR`)

On the restricted test programs of `Scc/Test/restricted/` (Linux and raw hosts), at every
`--be-level` from 0 to 5:

* `scc-be-x64`'s emission (`Scc.Be.DriverX64.emit`: the boundary checks folded into the items,
  the GC tables check, the definite-assignment check, the listing) succeeds;
* the restricted functions keep `checkStack = false` in the emitted IR, and the boundary checks
  computed on that IR are within the functions' own budgets;
* the byte check still refuses `reject_restricted_bytes.w` with `Restricted.apply`'s message,
  before any pass (`passesR`);
* `Restricted.applyE` reports every restricted function over its budget, `apply` the first;
* with a pass that takes a restricted function over its budget, that function is emitted with its
  body from before the passes and the others with theirs after them.
-/

namespace Scc.Test.RestrictedPassesX64

open Scc.IR

def r1Src : String := w_src% "Scc/Test/restricted/restricted1.w"
def r2Src : String := w_src% "Scc/Test/restricted/restricted2.w"
def r3Src : String := w_src% "Scc/Test/restricted/restricted3.w"
def sumSrc : String := w_src% "Scc/Test/restricted/sum_restricted.w"
def rbSrc : String := w_src% "Scc/Test/restricted/reject_restricted_bytes.w"

/-- The lowering for `host`, before `Restricted.apply`. -/
def lowered (src : String) (host : Host := .linux) : Except String Lower.Lowered := do
  let c ← match Frontend.run src with
    | .ok c => pure c
    | .error ds => throw s!"frontend: {ds.map (·.msg)}"
  Lower.lowerIRHost { arch := .x64, host } c.prog

/-- `scc-be-x64`'s emission at `level`, as the driver makes it (after `Restricted.apply`, as
`scc` runs it). -/
def emitted (src : String) (host : Host) (level : Nat) : Except String Scc.Lower.Listing := do
  let (l, _) ← Lower.Restricted.apply .x64 (← lowered src host)
  Scc.Be.DriverX64.emit { level } false l

/-- The emitted IR at `level` and the boundary checks computed on it. -/
def emittedIR (src : String) (level : Nat) : Except String (Lower.Lowered × List (Sym × Nat)) := do
  let (l, _) ← Lower.Restricted.apply .x64 (← lowered src)
  let (e, _) ← Scc.Be.EmitX64.emitAll { level } false l
  Lower.Restricted.apply .x64 e.low

-- `scc-be-x64`'s emission succeeds at every level, Linux and raw hosts.
#guard [r1Src, r2Src, r3Src, sumSrc].all fun s =>
  [Host.linux, .raw].all fun h => (List.range 6).all fun n => (emitted s h n).toOption.isSome

-- The restricted functions stay unchecked in the emitted IR, and the boundary checks computed on
-- it are those of the lowering (`Scc.Test.RestrictedX64`), at every level.
/-- info: [true, true, true] -/
#guard_msgs in
#eval [(r1Src, [("wc_add3", false), ("wc_twice", false), ("wc_viaTail", true), ("wc_main", true)],
          [("wc_viaTail", 72)]),
       (r2Src, [("wc_chain", false), ("wc_down", true), ("wc_main", true)], [("wc_down", 328)]),
       (sumSrc, [("wc_tag3", false), ("wc_pick3", false), ("wc_wid", false), ("wc_main", true)],
          [("wc_main", 168)])].map fun (s, fs, cs) =>
  (List.range 6).all fun n => match emittedIR s n with
    | .ok (l, cs') =>
      ((l.ir.funcs.filter fun (f : Func) => f.name.startsWith "wc_").map fun (f : Func) =>
        (f.name, f.checkStack)) == fs && cs' == cs
    | .error _ => false

-- The byte check refuses before any pass, with `apply`'s message.
/-- info: "'chain': a restricted function needs 264 bytes of stack on x64, more than its stack budget of 3 cells allows (64 bytes per cell, 192 bytes); a budget of 5 cells fits" -/
#guard_msgs in
#eval match lowered rbSrc >>= Scc.Be.EmitX64.passesR 4 with
  | .ok _ => "accepted" | .error e => e

/-- `reject_restricted_bytes.w` with a second copy of its restricted function, both called. -/
def rb2Src : String :=
  let chainDef := (rbSrc.splitOn "def main").headD ""
  chainDef ++ chainDef.replace "def chain(" "def chain2(" ++
    "def main(u : Unit) : Int =\n  let z = 0\n  let r = chain(z)\n  let s = chain2(r)\n  ret s\n"

-- `applyE` reports both functions over their budgets; `apply` the first.
/-- info: (["wc_chain", "wc_chain2"], true) -/
#guard_msgs in
#eval match lowered rb2Src with
  | .ok l => match Lower.Restricted.applyE .x64 l, Lower.Restricted.apply .x64 l with
    | .error (.budget over), .error m => (over.map (fun (x : Sym × String) => x.1), over.head?.map (fun (x : Sym × String) => x.2) == some m)
    | _, _ => ([], false)
  | .error e => ([e], false)

/-! ### The fallback, end to end

The passes of the levels never take a restricted function over its budget (`Scc.Be.EmitX64.passesR`),
so the fallback is driven with a pass that does: level 4's passes, then `pad` gives `wc_add3` 40
more live-free scalar registers (320 bytes of frame, over its 4-cell budget of 256 bytes). The
emission succeeds, `wc_add3` is emitted with its body from before the passes, and every other
function keeps its body after them. -/

/-- `n` writes of fresh scalar registers at the start of function `g`. -/
def pad (g : Sym) (n : Nat) (p : IR.Program) : IR.Program :=
  { p with funcs := p.funcs.map fun f =>
    if f.name != g then f else
    match f.blocks with
    | b :: bs =>
      let rs := (List.range n).map fun i => s!"pad{i}"
      { f with blocks := { b with insts := rs.map (fun r => Inst.mov r (.imm 7)) ++ b.insts } :: bs,
               scalarRegs := f.scalarRegs ++ rs }
    | [] => f }

def padPass : IR.Program → IR.Program := pad "wc_add3" 40 ∘ Scc.Be.EmitX64.passes 4

-- Without the fallback the padded `wc_add3` is over its budget.
/-- info: "'add3': a restricted function needs 344 bytes of stack on x64, more than its stack budget of 4 cells allows (64 bytes per cell, 256 bytes); a budget of 6 cells fits" -/
#guard_msgs in
#eval match lowered r1Src >>= Lower.Restricted.apply .x64 with
  | .ok (l, _) => match Lower.Restricted.apply .x64 { l with ir := padPass l.ir } with
    | .ok _ => "accepted" | .error e => e
  | .error e => e

/-- The emitted IR with `padPass`, the lowering's IR (after `Restricted.apply`) and level 4's. -/
def fallback : Except String (IR.Program × IR.Program × IR.Program) := do
  let (l, _) ← Lower.Restricted.apply .x64 (← lowered r1Src)
  let (e, _) ← Scc.Be.DriverX64.emitAllR { level := 4 } false l padPass
  pure (e.low.ir, l.ir, Scc.Be.EmitX64.passes 4 l.ir)

-- `wc_add3` falls back to the lowering's body; the others are level 4's.
/-- info: (true, true) -/
#guard_msgs in
#eval match fallback with
  | .ok (e, l0, p) =>
    let get (q : IR.Program) (n : String) := q.funcs.find? (fun (g : Func) => g.name == n)
    (get e "wc_add3" == get l0 "wc_add3",
     ["wc_twice", "wc_viaTail", "wc_main"].all (fun n => get e n == get p n))
  | .error _ => (false, false)

-- The whole driver (`emit`: checks folded, tables, definite assignment, listing) succeeds with it.
#guard match lowered r1Src >>= Lower.Restricted.apply .x64 with
  | .ok (l, _) => (Scc.Be.DriverX64.emit { level := 4 } false l padPass).toOption.isSome
  | .error _ => false

-- Padding past the fallback (a function over its budget before the passes) is still refused.
#guard match lowered rbSrc with
  | .ok l => (Scc.Be.EmitX64.passesRWith (pad "wc_main" 4 ∘ Scc.Be.EmitX64.passes 4) l).toOption.isNone
  | .error _ => false

/-- A restricted `mid` with a budget of `sm` cells calling a restricted `leaf` (3 cells). -/
def chainSrc (sm : Nat) : String :=
  "restricted[fuel 16, stack 3] def leaf(x : Int) : Int =\n  let t = 3\n  let y = x + t\n  ret y\n\n" ++
  s!"restricted[fuel 128, stack {sm}] def mid(x0 : Int) : Int =\n  let k = cvt U64 2\n  let k2 = fop add k k\n  let one = 1\n" ++
  String.intercalate "\n" ((List.range 30).map fun i => s!"  let x{i + 1} = x{i} + one") ++
  "\n  let a = leaf(x30)\n  ret a\n\ndef main(u : Unit) : Int =\n  let z = 36\n  let r = mid(z)\n  ret r\n"

/-- On `chainSrc 6`, a pass that takes `mid` over its budget and grows `leaf` within its own:
giving `mid` its body back is not enough (with the grown `leaf` it is still over), so every
restricted function gets its body back. -/
def chainPass : IR.Program → IR.Program := pad "wc_mid" 60 ∘ pad "wc_leaf" 12 ∘ Scc.Be.EmitX64.passes 4

/-- info: ("budget [wc_mid]", "budget [wc_mid]", true) -/
#guard_msgs in
#eval match lowered (chainSrc 6) >>= Lower.Restricted.apply .x64 with
  | .ok (l, _) =>
    let shw (r : Except Lower.Restricted.Refusal (Lower.Lowered × List (Sym × Nat))) : String :=
      match r with
      | .ok _ => "ok"
      | .error (.budget o) => s!"budget {o.map (fun (x : Sym × String) => x.1)}"
      | .error (.other m) => m
    let p := chainPass l.ir
    let midBack := { p with funcs := p.funcs.map fun (f : Func) =>
      if f.name == "wc_mid" then (l.ir.funcs.find? (fun (g : Func) => g.name == "wc_mid")).getD f else f }
    (shw (Lower.Restricted.applyE .x64 { l with ir := p }),
     shw (Lower.Restricted.applyE .x64 { l with ir := midBack }),
     match Scc.Be.EmitX64.passesRWith chainPass l with
     | .ok (l0, l1) => ["wc_leaf", "wc_mid"].all fun n =>
         l1.ir.funcs.find? (fun (g : Func) => g.name == n) == l0.ir.funcs.find? (fun (g : Func) => g.name == n)
     | .error _ => false)
  | .error e => (e, "", false)

#guard match lowered (chainSrc 6) >>= Lower.Restricted.apply .x64 with
  | .ok (l, _) => (Scc.Be.DriverX64.emit { level := 4 } false l chainPass).toOption.isSome
  | .error _ => false

-- On `chainSrc 9`, where level 4 rewrites the restricted `mid` (its constant sum `k2` folded, dead):
-- a pass that takes only `leaf` over its budget gives `leaf` its body back and keeps `mid`'s
-- rewritten body, and the driver emits it.
def leafPass : IR.Program → IR.Program := pad "wc_leaf" 24 ∘ Scc.Be.EmitX64.passes 4

/-- info: (true, true, true, true) -/
#guard_msgs in
#eval match lowered (chainSrc 9) >>= Lower.Restricted.apply .x64 with
  | .ok (l, _) =>
    let get (q : IR.Program) (n : String) := q.funcs.find? (fun (g : Func) => g.name == n)
    let p := Scc.Be.EmitX64.passes 4 l.ir
    match Scc.Be.DriverX64.emitAllR { level := 4 } false l leafPass with
    | .ok (e, _) =>
      (get e.low.ir "wc_leaf" == get l.ir "wc_leaf", get e.low.ir "wc_mid" == get p "wc_mid",
       get p "wc_mid" != get l.ir "wc_mid",
       (Lower.Restricted.apply .x64 { l with ir := leafPass l.ir }).toOption.isNone)
    | .error _ => (false, false, false, false)
  | .error _ => (false, false, false, false)

#guard match lowered (chainSrc 9) >>= Lower.Restricted.apply .x64 with
  | .ok (l, _) => (Scc.Be.DriverX64.emit { level := 4 } false l leafPass).toOption.isSome
  | .error _ => false

end Scc.Test.RestrictedPassesX64
