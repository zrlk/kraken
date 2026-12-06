-- Rejected: `cas` on a slot of a device buffer (WeakCore refuses it on device memory; the
-- fragment refuses `cas` everywhere).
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
      let c = b[i]
      let v = cvt U32 1
      cas c v -> v as r then ret 0 else ret 1
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
