-- lqbc: lqb's control. The same 4 MiB Int buffer (820 at element 0) and the same reference buffer (class 1, element
-- 0 at 2 MiB into its slot) of 262143 elements of the same header, the same churn; but the reference buffer's
-- element 0 holds a published one-Int buffer (820) instead of the 4 MiB one, which nothing holds after its element 0
-- is read before the churn. The small buffer is also read through its own reference after the churn, so main's frame
-- keeps it live. So the 4 MiB buffer is released legitimately, and a lost push of the reference buffer leaves no
-- object reachable only through an unscanned word. Exit: the small buffer's 820 read through the reference buffer +
-- (its 820 read through its own reference - 820) + (the 4 MiB buffer's 820 - 820) + 65536 x (the churn buffers' old
-- last elements), so 0x334 when the small buffer was kept and every buffer read zero.
def churn(a : U64 * Int) : Int =
  let (r, acc) = a
  let z0 = cvt U64 0
  let c = fcmp eq r z0
  if c = 1 then
    ret acc
  else
    let g = newBuf[Int] 1023
    let o = xchg g[1022] 1
    let acc0 = acc + o
    let one = cvt U64 1
    let r1 = fop sub r one
    let a1 = (r1, acc0)
    tail churn(a1)

def main(u : Unit) : Int =
  let z = zero[Int]
  let ki = 524287
  let mi = nameI ki
  let g = newBuf[Int] mi
  let o0 = xchg g[0] 820
  let gv = load g[0]
  let one = 1
  let m1 = nameI one
  let c = newBuf[Int] m1
  let c0 = xchg c[0] 820
  let sc = publish c
  let k = 262143
  let m = nameI k
  let b = newBuf[{Loc pub Array[m1] Int | ini >= m1}] m
  let b1 = bufInit b 0 sc
  let n = cvt U64 50000
  let a = (n, z)
  let w = churn(a)
  let e = load b1[0]
  let i0 = nameI 0
  let l = e[i0]
  let v = load l
  let l2 = sc[i0]
  let v2 = load l2
  let v2u = cvt U64 v2
  let c820 = cvt U64 820
  let d2u = fop sub v2u c820
  let d2 = toInt d2u
  let gu = cvt U64 gv
  let b820 = cvt U64 820
  let du = fop sub gu b820
  let d = toInt du
  let wu = cvt U64 w
  let k16 = cvt U64 65536
  let wk = fop mul wu k16
  let w16 = toInt wk
  let t00 = v + d
  let t0 = t00 + d2
  let t = t0 + w16
  ret t
