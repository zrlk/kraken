-- lqr: lr's live large object and lq's dropped ones in one unit. A 2 MiB buffer of 262143 references (one 2 MiB
-- page of L) gets a small published cell (820) at element 0, its only reference; then 40 rounds, each a 4 MiB
-- object of Ints (two pages of L) whose last element is exchanged with the round number r and loaded back, dropped
-- on return, while the buffer stays live in main's frame; then element 0 is loaded and the cell read. So a
-- collection during the rounds sees a live large object and dead ones. Exit: the cell's 820 + 65536 x (the rounds'
-- sum less 820: 0 when every dropped object read zero before its write), so 0x334 when the cell was kept and each
-- object read zero. Low 16 bits other than 0x334: the cell was lost; bits above set: an object handed out dirty.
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
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 820
  let p = publish c0
  let k = 262143
  let m = nameI k
  let b = newBuf[Ptr pub Int] m
  let b1 = bufInit b 0 p
  let n = cvt U64 40
  let a = (n, z)
  let w = loop(a)
  let e = load b1[0]
  let v = load e
  let wu = cvt U64 w
  let base = cvt U64 820
  let d = fop sub wu base
  let k16 = cvt U64 65536
  let dk = fop mul d k16
  let d16 = toInt dk
  let t = v + d16
  ret t
