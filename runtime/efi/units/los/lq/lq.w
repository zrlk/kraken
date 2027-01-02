-- lq: 40 rounds, each a 4 MiB object of Ints (a large object: two 2 MiB pages), its last element exchanged with
-- the round number r (the old value, 0 in a zeroed object, added in) and loaded back; the object is dropped on
-- return. Exit: 40 + 39 + ... + 1 = 820 = 0x334 when every object read zero before its write.
def loop(a : U64 * Int) : Int =
  let (r, acc) = a
  let z0 = cvt U64 0
  let c = fcmp eq r z0
  if c = 1 then
    ret acc
  else
    let b = newBuf[Int] 524287
    let rv = toInt r
    let o = xchg b[524286] rv
    let x = load b[524286]
    let acc0 = acc + x
    let acc1 = acc0 + o
    let one = cvt U64 1
    let r1 = fop sub r one
    let a1 = (r1, acc1)
    tail loop(a1)

def main(u : Unit) : Int =
  let n = cvt U64 40
  let z = zero[Int]
  let a = (n, z)
  tail loop(a)
