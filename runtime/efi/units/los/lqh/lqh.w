-- lqh: lq2's rounds, then 15 large objects held live at once, then 2 more. 40 rounds in all, each a 4 MiB object
-- of Ints (a large object: two 2 MiB pages) whose last element is exchanged with the round number r and loaded
-- back. Rounds 40..18 are lq2's: the object dropped on return, then 1250 small buffers of 1023 Ints (8 KiB each)
-- dropped at once, so the collector releases S groups as well as large objects. Rounds 17..3 nest: each holds its
-- object across the next round's call, so 15 objects (30 of L's 32 frames at HEAP_MB 64) are live together, and
-- all die together when the nest returns. Rounds 2 and 1 are lq's: with the budget nearly spent by the 15 dead
-- objects, the collector releases them, and a take that runs while their frames are still held, dirty or being
-- zeroed finds L's ready frames short and waits. Exit: 820 = 0x334 (40 + ... + 1, when every large object read
-- zero before its write) + 65536 x (the sum of each small buffer's old last element, 0 in a zeroed buffer). Low 16
-- bits other than 0x334: a large object handed out dirty; bits above set: a small buffer handed out dirty.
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

def rounds(a : U64 * Int) : Int =
  let (r, acc) = a
  let z17 = cvt U64 17
  let c = fcmp eq r z17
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
    tail rounds(a1)

def nest(a : U64 * Int) : Int =
  let (r, acc) = a
  let z2 = cvt U64 2
  let c = fcmp eq r z2
  if c = 1 then
    ret acc
  else
    let b = newBuf[Int] 524287
    let rv = toInt r
    let o = xchg b[524286] rv
    let one = cvt U64 1
    let r1 = fop sub r one
    let a1 = (r1, acc)
    let w = nest(a1)
    let x = load b[524286]
    let acc0 = w + x
    let acc1 = acc0 + o
    ret acc1

def tailrounds(a : U64 * Int) : Int =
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
    tail tailrounds(a1)

def main(u : Unit) : Int =
  let n = cvt U64 40
  let z = zero[Int]
  let a = (n, z)
  let w = rounds(a)
  let m = cvt U64 17
  let b = (m, w)
  let h = nest(b)
  let t = cvt U64 2
  let c = (t, h)
  tail tailrounds(c)
