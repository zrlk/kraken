-- Rejected: a niche sum with a `Loc` arm inline in a shared cell: its word and the locative's
-- offset word live in different regions (a mixed unit) and a racing access could tear them.
def main(u : Unit) : Int =
  let z = zero[Int]
  let pr = (z, z)
  let cc = new[Int * Int] pr
  let ccp = publish cc
  let l1 = fld 1 ccp
  let s = inl[Unit] l1
  let c = new[Loc pub Int + Unit] s
  let p = publish c
  ret 0
