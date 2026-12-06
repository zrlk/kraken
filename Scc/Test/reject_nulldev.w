-- Rejected: a device handle in a memory cell, bound inside an `ifnull` branch (the binding
-- check follows both branches of an `ifnull`).
def keep{d}(a : Ptr? pub Int * Reg[d, 32, ro]) : Int =
  let (o, r) = a
  ifnull o then
    ret 0
  else y =>
    let p = new[Reg[d, 32, ro]] r
    ret 0

def main(u : Unit) : Int =
  ret 0
