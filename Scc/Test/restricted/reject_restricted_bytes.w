-- A restricted function over its byte budget (`Scc.Lower.Restricted`): WeakCore counts at most
-- two live words at any node (stack 3 cells), but scc gives every temporary its own frame slot,
-- so the function needs more than 64 bytes per cell and scc refuses it.
restricted[fuel 64, stack 3] def chain(x : Int) : Int =
  let one = 1
  let x1 = x + one
  let x2 = x1 + one
  let x3 = x2 + one
  let x4 = x3 + one
  let x5 = x4 + one
  let x6 = x5 + one
  let x7 = x6 + one
  let x8 = x7 + one
  let x9 = x8 + one
  let x10 = x9 + one
  let x11 = x10 + one
  let x12 = x11 + one
  let x13 = x12 + one
  let x14 = x13 + one
  let x15 = x14 + one
  let x16 = x15 + one
  let x17 = x16 + one
  let x18 = x17 + one
  let x19 = x18 + one
  let x20 = x19 + one
  let x21 = x20 + one
  let x22 = x21 + one
  let x23 = x22 + one
  let x24 = x23 + one
  let x25 = x24 + one
  let x26 = x25 + one
  let x27 = x26 + one
  let x28 = x27 + one
  let x29 = x28 + one
  let x30 = x29 + one
  ret x30

def main(u : Unit) : Int =
  let z = 0
  let r = chain(z)
  ret r
