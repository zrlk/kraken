-- mqar: one reference array of 2^20 elements (one nullable pointer each: 2^20 trace words, 8 MiB) allocated first
-- and live across lvbloop's 400000-round allocating loop, so the marker scans it in every cycle. Its first, middle
-- and last elements point at three Int cells (7, 11, 13) held only through it; main loads all three after the loop.
-- The marker queues the array as slice tasks of 512 trace words (qemu_smoke --markq ar --markq-slices 2047).
-- Exit status: lvbloop's sum + 31 (1 to 3: that element's pointer was lost; a wrong one changes the sum).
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
  let b = newBuf[Ptr? pub Int] 1048576
  let o0 = xchg b[0] f0
  let o1 = xchg b[524288] f1
  let o2 = xchg b[1048575] f2
  let c0 = new[Int] z
  let p = publish c0
  let h0 = new[Ptr pub Int] p
  let h = publish h0
  let n = cvt U64 400000
  let r = (z, h)
  let a = (n, r)
  let s = round(a)
  let g0 = load b[0]
  let g1 = load b[524288]
  let g2 = load b[1048575]
  ifnull g0 then
    ret 1
  else y0 =>
    ifnull g1 then
      ret 2
    else y1 =>
      ifnull g2 then
        ret 3
      else y2 =>
        let v0 = load y0
        let v1 = load y1
        let v2 = load y2
        let s1 = s + v0
        let s2 = s1 + v1
        let s3 = s2 + v2
        ret s3
