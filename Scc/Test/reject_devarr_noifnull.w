-- Rejected (WeakCore's checker): a device array's creation result is indexed without the null test.
def f{d}(a : Dev[d] * (Int * Int)) : Int =
  let (h, p) = a
  let (s, t) = p
  let n = nameI s
  let q = devNew[U32] h n
  let m = nameI t
  iflt m < n as i then
    let c = q[i]
    ret 0
  else
    ret 1

def main(u : Unit) : Int =
  ret 0
