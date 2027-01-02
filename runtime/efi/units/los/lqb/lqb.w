-- lqb: lr's large reference buffer holding the only reference to a large object instead of a small cell. A 4 MiB
-- buffer of 524287 Ints (two 2 MiB pages of L: class 1) gets 820 at element 0 and is published; then a buffer of
-- 262143 references (4 MiB with its trace words and header: two pages of L, class 1, element 0 at 2 MiB into its
-- slot) gets it at element 0, its only reference; then lr's churn (50000 small buffers of 1023 Ints, 8 KiB each,
-- about 400 MiB of S garbage, each dropped at once) while the reference buffer is live in main's frame; then element
-- 0 is loaded and the large object's element 0 read. The unit's only L objects are these two, both of class 1, and
-- it takes no L slot after them. Exit: the large object's 820 + 65536 x (the sum of each churn buffer's old last
-- element, 0 in a zeroed buffer), so 0x334 when the large object was kept and every buffer read zero. Low 16 bits
-- other than 0x334: the large object was lost; low 16 bits 0x334 with bits above set: a buffer was handed out dirty.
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
  let s = publish g
  let k = 262143
  let m = nameI k
  let b = newBuf[{Loc pub Array[mi] Int | ini >= mi}] m
  let b1 = bufInit b 0 s
  let n = cvt U64 50000
  let a = (n, z)
  let w = churn(a)
  let e = load b1[0]
  let i0 = nameI 0
  let l = e[i0]
  let v = load l
  let wu = cvt U64 w
  let k16 = cvt U64 65536
  let wk = fop mul wu k16
  let w16 = toInt wk
  let t = v + w16
  ret t
