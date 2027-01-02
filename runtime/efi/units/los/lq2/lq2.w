-- lq2: lq with small garbage. 40 rounds, each a 4 MiB object of Ints (a large object: two 2 MiB pages), its last
-- element exchanged with the round number r and loaded back, dropped on return; then 1250 small buffers of 1023
-- Ints (8 KiB each), each dropped at once (about 400 MiB of S garbage over the 40 rounds), so the collector
-- releases S groups as well as large objects. Exit: 820 = 0x334 (40 + ... + 1, when every large object read zero
-- before its write) + 65536 x (the sum of each small buffer's old last element, 0 in a zeroed buffer). Low 16 bits
-- other than 0x334: a large object handed out dirty; bits above set: a small buffer handed out dirty.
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
    let n = cvt U64 1250
    let z = zero[Int]
    let ca = (n, z)
    let w = churn(ca)
    let wu = cvt U64 w
    let k16 = cvt U64 65536
    let wk = fop mul wu k16
    let w16 = toInt wk
    let acc2 = acc1 + w16
    let one = cvt U64 1
    let r1 = fop sub r one
    let a1 = (r1, acc2)
    tail loop(a1)

def main(u : Unit) : Int =
  let n = cvt U64 40
  let z = zero[Int]
  let a = (n, z)
  tail loop(a)
