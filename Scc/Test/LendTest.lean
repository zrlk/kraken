import Scc.Test.DevMemTest

/-!
# Lending buffers to a device (`Scc.Lower.DevMem`, "Lending")

WeakCore's lending operations, lowered on `--host raw`, x86-64:

* the creation form `let x = lnNew[d, τ] h n else F` (WeakCore's parser writes `lnTry`, the test, and
  `lnNew`) calls slots 18 and 19, and the lowering stores the array header at `b − 8`;
* the lend form `let p = lend[d, τ] h b n else F` calls slots 21 and 20; the core `lend` slot 20;
* `takeBack` calls slot 22 and stores the header again; `devMapO` calls slot 23 and leaves the buffer
  the program's, so it can be lent afterwards (the reply built in a taken-back buffer, mapped
  read-only, and lent again later);
* refusals: `--host linux`, `--arch arm`, a narrow cell (WeakCore's parser), a lending operation in a
  restricted function (WeakCore's checker), a token of another device (WeakCore's checker), a record
  cell and a token in a memory cell (the front end).
-/

namespace Scc.Test.Lend

open Scc Scc.IR Scc.Test.DevMem

/-- lnNew → lend → takeBack → lend (WeakCore's `ringP`, with a `main`). -/
def ringSrc : String := "
def f{d, k}(a : Dev[d] * Int[k]) : Unit =
  let (h, n) = a
  let b = lnNew[d, U64] h n else ret ()
  let p = (h, b)
  let r = lend[d, U64, k] p
  let (t, w) = r
  let q = (t, n)
  let b2 = takeBack[d, U64, k] q
  let p2 = (h, b2)
  let r2 = lend[d, U64, k] p2
  ret ()

def main(u : Unit) : Int =
  ret 0
"

/-- The lend form with both of its paths (WeakCore's `lendF`, lanes cells). -/
def lendSrc : String := "
def f{d, k}(a : Dev[d] * Int[k]) : Unit =
  let (h, n) = a
  let b = lnNew[d, LanesU8] h n else ret ()
  let p = lend[d, LanesU8] h b n else let q = (h, b); let r = lend[d, LanesU8, k] q; ret ()
  let (t, w) = p
  ret ()

def main(u : Unit) : Int =
  ret 0
"

/-- Take back, map read-only, lend again (the reply is built in the taken-back receive buffer). -/
def romSrc : String := "
def f{d, k}(a : Dev[d] * Int[k]) : Unit =
  let (h, n) = a
  let b = lnNew[d, U64] h n else ret ()
  let p = (h, b)
  let r = lend[d, U64, k] p
  let (t, w) = r
  let q = (t, n)
  let b2 = takeBack[d, U64, k] q
  let (h2, b3, w2) = devMapO[d, U64, k] h b2
  let p2 = (h2, b3)
  let r2 = lend[d, U64, k] p2
  ret ()

def main(u : Unit) : Int =
  ret 0
"

/-- Whether the listing of `src` calls each routine of `gs`. -/
def callsAll (src : String) (gs : List String) : Bool :=
  match listing src with
  | .ok t => gs.all fun g => t.contains s!"call {g}"
  | .error _ => false

#guard callsAll ringSrc ["scc_rt_ln_try", "scc_rt_ln_new", "scc_rt_lend", "scc_rt_take_back"]
#guard callsAll lendSrc ["scc_rt_ln_try", "scc_rt_ln_new", "scc_rt_lend_try", "scc_rt_lend"]
#guard callsAll romSrc ["scc_rt_take_back", "scc_rt_devmap_o", "scc_rt_lend"]
-- a unit without lending calls none of them
#guard (listing u32Src).toOption.any fun t => !t.contains "call scc_rt_ln" && !t.contains "call scc_rt_lend"

/-- The 64-bit stores at displacement −8 in `f` (the headers of lendable buffers). -/
def headerStores (f : Func) : Nat :=
  ((Lower.Device.insts f).filter fun
    | .store _ .w64 a _ => a.disp == -8
    | _ => false).length

-- one header after the creation, one after the take-back
#guard ((lowerSrc rawCfg ringSrc).toOption.bind (irFn · (Lower.Names.user "f"))).any (headerStores · == 2)

-- the front end accepts the three programs
#guard (Frontend.run ringSrc).toOption.isSome
#guard (Frontend.run lendSrc).toOption.isSome
#guard (Frontend.run romSrc).toOption.isSome

/-- The first diagnostic of the front end on `src`, or `"ok"`. -/
def frontErr (src : String) : String :=
  match Frontend.run src with
  | .ok _ => "ok"
  | .error ds => (ds.head?.map (·.msg)).getD "no diagnostic"

/-- Whether `s` contains `pat`. -/
def has (s pat : String) : Bool := (s.splitOn pat).length > 1

/-! ## Refusals -/

-- the hosts and the ISA
#guard errOf (lowerSrc rawCfg ringSrc) == "ok"
#guard has (errOf (lowerSrc {} ringSrc)) "--host raw"
#guard has (errOf (lowerSrc { host := .raw, arch := .arm } ringSrc)) "x86-64"

-- a narrow cell: WeakCore's parser refuses the creation form
#guard has (frontErr "
def f{d, k}(a : Dev[d] * Int[k]) : Unit =
  let (h, n) = a
  let b = lnNew[d, U8] h n else ret ()
  ret ()

def main(u : Unit) : Int =
  ret 0
") "lendable"

-- a record cell: the front end (scc lays out arrays of one-word elements only)
#guard has (frontErr "
def f{d, k}(a : Dev[d] * Int[k]) : Unit =
  let (h, n) = a
  let b = lnNew[d, U64 * U64] h n else ret ()
  ret ()

def main(u : Unit) : Int =
  ret 0
") "record cell"

-- a lending operation in a restricted function: WeakCore's checker
#guard has (frontErr "
restricted[fuel 20, stack 4] def g{d}(a : Dev[d] * Int) : Unit =
  let (h, n) = a
  let b = lnNew[d, U64] h n else ret ()
  ret ()

def main(u : Unit) : Int =
  ret 0
") "lend or take back a buffer"

-- a token of another device: WeakCore's checker
#guard has (frontErr "
def f{d, e, k}(a : Dev[d] * (Lent[e, U64, k] * Int[k])) : Unit =
  let (h, r) = a
  let b = takeBack[d, U64, k] r
  ret ()

def main(u : Unit) : Int =
  ret 0
") "the argument does not have the extern's type"

-- a token in a memory cell: the front end
#guard has (frontErr "
def f{d, k}(a : Ptr pub Lent[d, U64, k]) : Unit =
  ret ()

def main(u : Unit) : Int =
  ret 0
") "memory cell"

end Scc.Test.Lend
