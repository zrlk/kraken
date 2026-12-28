-- lvbloop's 400000-round allocating loop with one pointer-bearing object just below 4 GiB of trace region
-- (268435455 elements of two nullable pointers: 16 x 268435455 = 4294967280 bytes, with 268435455 below the
-- 2^28 length cap; 4 GiB of the heap budget, its 16-rounded size) allocated first and live across the whole
-- loop. Both fields of its first and last elements point at four Int cells (7, 11, 13, 17),
-- held only through it; main loads all four after the loop.
-- Exit status: lvbloop's sum + 48 (a lost pointer gives 1 to 4, a wrong one changes the sum).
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
  let e0 = new[Int] z
  let t0 = store e0 7
  let f0 = publish e0
  let e1 = new[Int] z
  let t1 = store e1 11
  let f1 = publish e1
  let e2 = new[Int] z
  let t2 = store e2 13
  let f2 = publish e2
  let e3 = new[Int] z
  let t3 = store e3 17
  let f3 = publish e3
  let b = newBuf[Ptr? pub Int * Ptr? pub Int] 268435455
  let w0 = (f0, f1)
  let o0 = xchg b[0] w0
  let w1 = (f2, f3)
  let o1 = xchg b[268435454] w1
  let c0 = new[Int] z
  let p = publish c0
  let h0 = new[Ptr pub Int] p
  let h = publish h0
  let n = cvt U64 400000
  let r = (z, h)
  let a = (n, r)
  let s = round(a)
  let g0 = load b[0]
  let (x0, x1) = g0
  let g1 = load b[268435454]
  let (x2, x3) = g1
  ifnull x0 then
    ret 1
  else y0 =>
    ifnull x1 then
      ret 2
    else y1 =>
      ifnull x2 then
        ret 3
      else y2 =>
        ifnull x3 then
          ret 4
        else y3 =>
          let v0 = load y0
          let v1 = load y1
          let v2 = load y2
          let v3 = load y3
          let s1 = s + v0
          let s2 = s1 + v1
          let s3 = s2 + v2
          let s4 = s3 + v3
          ret s4
