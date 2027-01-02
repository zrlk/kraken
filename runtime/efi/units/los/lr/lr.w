-- lr: one large object of references holding the only reference to a small cell, kept across the collector's
-- flips while small garbage churns. A 2 MiB buffer of 262143 references (2 MiB with its header: one 2 MiB page of
-- L) gets the cell (820) at element 0; churn then allocates 50000 small buffers of 1023 Ints (8 KiB each, about
-- 400 MiB in all), each dropped at once, so S's groups are collected, released and taken again while the buffer is
-- live in main's frame. Exit: element 0's cell + 65536 x (the sum of each churn buffer's old last element, 0 in a
-- zeroed buffer), so 820 = 0x334 when the cell was kept and every buffer read zero. Low 16 bits other than 0x334:
-- the cell was lost, whatever the bits above hold (a lost cell's word mixes into them); low 16 bits 0x334 with bits
-- above set: a buffer was handed out dirty (a reused group not zeroed).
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
  let c0 = new[Int] z
  let s0 = store c0 820
  let p = publish c0
  let k = 262143
  let m = nameI k
  let b = newBuf[Ptr pub Int] m
  let b1 = bufInit b 0 p
  let n = cvt U64 50000
  let a = (n, z)
  let w = churn(a)
  let e = load b1[0]
  let v = load e
  let wu = cvt U64 w
  let k16 = cvt U64 65536
  let wk = fop mul wu k16
  let w16 = toInt wk
  let t = v + w16
  ret t
