-- Boxed sums with a mixed arm under the collector: each box holds a published cell and a scalar;
-- the case loads the cell's reference (a trace word, behind the loaded-value barrier) and the
-- scalar, and checks the cell's value. Exit 0 when all 100000 boxes read back; on the first bad
-- one, exit k + 1.
def mk(k : U64) : (Ptr pub U64 * U64) + Unit =
  let c = new[U64] k
  let q = publish c
  let p = (q, k)
  let s = inl[Unit] p
  ret s

def chk(a : ((Ptr pub U64 * U64) + Unit) * U64) : U64 =
  let (s, k) = a
  let one = cvt U64 1
  let z = cvt U64 0
  case s of
  | inl p =>
    let (q, n) = p
    let v = load q
    let c1 = fcmp eq v k
    let c2 = fcmp eq n k
    if c1 = 1 then
      if c2 = 1 then
        ret one
      else
        ret z
    else
      ret z
  | inr u =>
    ret z

def loop(k : U64) : Int =
  let lim = cvt U64 100000
  let d = fcmp eq k lim
  if d = 1 then
    let z = zero[Int]
    ret z
  else
    let s = mk(k)
    let a = (s, k)
    let r = chk(a)
    let one = cvt U64 1
    let ok = fcmp eq r one
    if ok = 1 then
      let k1 = fop add k one
      tail loop(k1)
    else
      let kv = toInt k
      let z = zero[Int]
      let i1 = toInt one
      let f = kv + i1
      ret f

def main(u : Unit) : Int =
  let z = cvt U64 0
  tail loop(z)
