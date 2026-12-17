-- Rejected: a scalar wide sum at an odd scalar index of an object (`Int * (Int + Unit)`).  It is
-- a 16-byte pair, which the layout places at an even index (`Obj.place`), while the lowering
-- accesses cells word by word without the gap.
def main(u : Unit) : Int =
  let z = zero[Int]
  let k = z + 3
  let a = inl[Unit] k
  let pr = (k, a)
  let c = new[Int * (Int + Unit)] pr
  ret 0
