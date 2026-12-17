-- Rejected: a zero value of an inline array of a niche sum whose zero word is not 0
-- (`Ptr pub Int + Unit`: its zero arm is `Unit`, arm 1).  WeakCore's checker refuses an array
-- held by value first; scc's `zeroBad` would refuse the element type behind it.
def main(u : Unit) : Int =
  let z = zero[Array[2] (Ptr pub Int + Unit)]
  ret 0
