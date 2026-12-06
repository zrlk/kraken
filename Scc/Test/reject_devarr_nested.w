-- Rejected (WeakCore's checker): device memory has no arrays of arrays.
def f{d}(a : Dev[d] * Int) : Int =
  let (h, t) = a
  let n = nameI t
  let q = devNew[Array[4] U32] h n
  ret 0

def main(u : Unit) : Int =
  ret 0
