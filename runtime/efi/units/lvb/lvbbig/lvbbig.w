-- lvbloop's 400000-round allocating loop (its loads cross flips) with one object just below 4 GiB (big4g's:
-- 178956970 three-word scalar elements, 4 GiB of the heap budget) allocated first and live across the whole
-- loop: main loads its last element after the loop. Exit status: lvbloop's sum plus that element (zero).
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
  let b = newBuf[(Int * Int) * Int] 178956970
  let z = zero[Int]
  let c0 = new[Int] z
  let p = publish c0
  let h0 = new[Ptr pub Int] p
  let h = publish h0
  let n = cvt U64 400000
  let r = (z, h)
  let a = (n, r)
  let s = round(a)
  let y = load b[178956969]
  let (ya, yr) = y
  let (yp, yq) = ya
  let t = s + yr
  ret t
