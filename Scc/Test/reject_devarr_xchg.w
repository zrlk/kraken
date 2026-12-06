-- Rejected (WeakCore's checker): `xchg b[i] v` on a device buffer.
def f{d}(a : Dev[d] * (Int * Int)) : Int =
  let (h, p) = a
  let (s, t) = p
  let n = nameI s
  let q = devNew[U32] h n
  ifnull q then
    ret 2
  else b =>
    let m = nameI t
    iflt m < n as i then
      let v = cvt U32 1
      let x = xchg b[i] v
      ret 0
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
