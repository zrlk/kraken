-- E2 / B2r-6b probe unit, 2k-round variant for GC_VERIFY: a allocating loop whose loads cross flips.  Each round
-- allocates an Int cell holding k's value and a holder cell referring to it, then loads through
-- the PREVIOUS round's holder (a reference load: a heal stub under --gc lvb), so every round
-- reads an object allocated before the latest flip.  Exit status: the sum of the loaded values (the kernel
-- reports all 64 bits; Linux truncates it to 8).
def round(a : U64 * (Int * Ptr pub (Ptr pub Int))) : Int =
  let (k, r) = a
  let (acc, prev) = r
  let z0 = cvt U64 0
  let c = fcmp eq k z0
  if c = 1 then
    ret acc
  else
    let z = zero[Int]
    let c0 = new[Int] z
    let kv = toInt k
    let s0 = store c0 kv
    let p = publish c0
    let h0 = new[Ptr pub Int] p
    let h = publish h0
    let q = load prev
    let v = load q
    let acc1 = acc + v
    let one = cvt U64 1
    let k1 = fop sub k one
    let r1 = (acc1, h)
    let a1 = (k1, r1)
    tail round(a1)

def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let p = publish c0
  let h0 = new[Ptr pub Int] p
  let h = publish h0
  let n = cvt U64 2000
  let r = (z, h)
  let a = (n, r)
  tail round(a)
