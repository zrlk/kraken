-- Rejected (for now): a boxed sum in a binding's type that no signature or operation names.
-- `inl[Unit] pr` with a two-word `pr` binds `(Int * Int) + Unit`, a boxed sum (an arm of more
-- than one word); the front end's binding-type walk refuses it with the binding's line.
def main(u : Unit) : Int =
  let z = zero[Int]
  let pr = (z, z)
  let s = inl[Unit] pr
  ret 0
