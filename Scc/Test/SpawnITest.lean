import Scc.Frontend
import Scc.Lower.Program

/-!
# Tests of `spawnI` in the frontend and the lowering

* A `spawnI` lowers as a `spawn`: `handoff.w` with its `spawn{worker}(arg)` written as
  `spawnI worker(arg) : T` lowers to the same IR program.
* The index-parameter form (`Scc/Test/spawni.w`, run by `Scc/Test/run.sh`) is accepted.
* The layout check (`Frontend.spawnILayoutBad`): WeakCore's checker already makes the
  argument's type a subtype of the callee's instantiated one, and on the fragment's types
  subsumption keeps the runtime layout, so a checked program does not reach the check; it is
  tested on the operation directly.
-/

namespace Scc.Test.SpawnI
open CoreLang CoreTerm Scc.Frontend

/-- `handoff.w`'s blocks, with `main`'s spawn line `spawnLine`. -/
def handoffWith (spawnLine : String) : String := s!"
def worker(a : (Ptr pub Int * Ptr pub Int) * ThreadId) : Unit =
  let (cells, me) = a
  let (d, f) = cells
  let s1 = store d 42
  let s2 = store rel f 1
  let w = unpark me
  ret ()

def wait(a : Ptr pub Int * Ptr pub Int) : Int =
  let (d, f) = a
  let x = load acq f
  if x = 1 then
    let v = load d
    ret v
  else
    let p = park ()
    tail wait(a)

def main(me : ThreadId) : Int =
  let z = zero[Int]
  let d0 = new[Int] z
  let d = publish d0
  let f0 = new[Int] z
  let f = publish f0
  let cells = (d, f)
  let arg = (cells, me)
  {spawnLine}
  tail wait(cells)
"

/-- The lowered program of a source text, or the error. -/
def lowerSrc (src : String) : Except String Scc.IR.Program :=
  match run src with
  | .ok c => Lower.lowerProgram {} c
  | .error ds => .error ("; ".intercalate (ds.map (·.render "t.w")))

-- `spawnI` and `spawn` of the same block on the same argument lower to the same IR.
#guard match lowerSrc (handoffWith "let t = spawn{worker}(arg)"),
    lowerSrc (handoffWith "let t = spawnI worker(arg) : (Ptr pub Int * Ptr pub Int) * ThreadId") with
  | .ok p, .ok q => p == q
  | _, _ => false

/-- The frontend's verdict on a source text: accepted, or the diagnostics. -/
def verdict (src : String) : String :=
  match run src with
  | .ok _ => "accepted"
  | .error ds => "; ".intercalate (ds.map (·.render "t.w"))

/-- info: "accepted" -/
#guard_msgs in #eval verdict "
def worker{n}(a : Int[n] * ThreadId) : Unit =
  let (v, me) = a
  let w = unpark me
  ret ()

def main(me : ThreadId) : Int =
  let k = 42
  let n = nameI k
  let arg = (n, me)
  let t = spawnI worker{n}(arg) : Int[n] * ThreadId
  ret 0
"

/-- A block `worker` taking an index-coupled pair (no runtime layout: `Obj.coupledPair`). -/
def coupledWorker : Prog :=
  [{ name := "worker", tparams := [], idx := ["n"], arg := "a",
     argTy := .iex (.prod (.intS (.var 0)) (.intS (.var 0))), retTy := .unit, body := .ret (.lit 0) }]

-- An argument laid out as two scalar words, for a callee whose argument has no layout: refused.
#guard (spawnILayoutBad coupledWorker
  (.tcall .spawnI "worker" ["n"] (.var "a") (.prod (.intS (.var 0)) (.intS (.var 0))))).isSome

-- The callee's own argument type: accepted (here both have no layout; the lowering refuses that).
#guard (spawnILayoutBad coupledWorker
  (.tcall .spawnI "worker" ["n"] (.var "a") (.iex (.prod (.intS (.var 0)) (.intS (.var 0)))))).isNone

-- A `spawn`, and a `spawnI` of an unknown block (WeakCore's checker refuses it), are not its concern.
#guard (spawnILayoutBad coupledWorker (.tcall .spawn "worker" [] (.var "a") .int)).isNone
#guard (spawnILayoutBad coupledWorker (.tcall .spawnI "nobody" [] (.var "a") .int)).isNone

end Scc.Test.SpawnI
