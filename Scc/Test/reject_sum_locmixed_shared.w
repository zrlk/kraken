-- Rejected: a niche sum with a mixed locative arm (trace word and two offset words) inline in a
-- shared cell: a mixed unit, which a racing access could tear.
def main(u : Unit) : Int =
  let z = zero[Int]
  let c1 = new[Int] z
  let p = publish c1
  let k = 1
  let m = nameI k
  let b = newBuf[Int * Ptr pub Int] m
  let r0 = (z, p)
  let b1 = bufInit b 0 r0
  let bp = publish b1
  let l = bp[0]
  let s = inl[Unit] l
  let c = new[Loc pub (Int * Ptr pub Int) + Unit] s
  let q = publish c
  ret 0
