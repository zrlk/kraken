-- A restricted function that loads a trace word (`rd`): under `--gc lvb` its barrier reads the
-- mask from the TCB, as in any other function (`Scc.Lower.Lvb`). Exit status 42.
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
