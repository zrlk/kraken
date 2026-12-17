-- Mixed locatives: a locative to a pointee with both scalar and trace words is three words,
-- (base, sOff, tOff), one 64-bit byte offset per region.  A buffer of `Int * Ptr pub Int`
-- records: slots filled with bufInit, a slot's locative (`b[i]`) passed to blocks that load the
-- whole record, store through it, and narrow it with fld to the scalar field (`Loc pub Int`,
-- the packed form with sOff) and to the trace field (`Loc pub (Ptr pub Int)`, the packed form
-- with tOff in the high half); loadAt and xchgAt on the buffer; a mixed field of a published
-- cell reached by fld from a `Ptr` (its constant offset split into the two words).
-- Exit status: g1 2 + 30, x1 2, t1 30, ev 7, xo 0 + 7, g2 5 + 7, gf 4 + 30, sf 4, tf 30,
-- after the store g1' 9 + 7: 32 + 2 + 30 + 7 + 7 + 12 + 34 + 4 + 30 + 16 = 174.
def get(l : Loc pub (Int * Ptr pub Int)) : Int =
  let r = load l
  let (x, p) = r
  let v = load p
  let s = x + v
  ret s

def scal(l : Loc pub (Int * Ptr pub Int)) : Int =
  let lx = fld 0 l
  let x = load lx
  ret x

def trc(l : Loc pub (Int * Ptr pub Int)) : Int =
  let lp = fld 1 l
  let p = load lp
  let v = load p
  ret v

def put(a : Loc pub (Int * Ptr pub Int) * Ptr pub Int) : Int =
  let (l, p) = a
  let z = zero[Int]
  let nine = z + 9
  let r = (nine, p)
  let s = store l r
  ret 0

def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 7
  let p7 = publish c0
  let c1 = new[Int] z
  let s1 = store c1 30
  let p30 = publish c1
  let k = 3
  let m = nameI k
  let b = newBuf[Int * Ptr pub Int] m
  let one = z + 1
  let two = z + 2
  let five = z + 5
  let r0 = (one, p7)
  let r1 = (two, p30)
  let r2 = (z, p7)
  let b1 = bufInit b 0 r0
  let b2 = bufInit b1 1 r1
  let b3 = bufInit b2 2 r2
  let r5 = (five, p7)
  let xo = xchg b3[2] r5
  let (xo0, xop) = xo
  let xov = load xop
  let bp = publish b3
  let l1 = bp[1]
  let g1 = get(l1)
  let x1 = scal(l1)
  let t1 = trc(l1)
  let l0 = bp[0]
  let e = load l0
  let (e0, ep) = e
  let ev = load ep
  let l2 = bp[2]
  let g2 = get(l2)
  let four = z + 4
  let q = (four, p30)
  let qq = (q, z)
  let cq = new[(Int * Ptr pub Int) * Int] qq
  let cqp = publish cq
  let lf = fld 0 cqp
  let gf = get(lf)
  let sf = scal(lf)
  let tf = trc(lf)
  let pa = (l1, p7)
  let w = put(pa)
  let g1b = get(l1)
  let a1 = g1 + x1
  let a2 = a1 + t1
  let a3 = a2 + ev
  let a4 = a3 + xo0
  let a5 = a4 + xov
  let a6 = a5 + g2
  let a7 = a6 + gf
  let a8 = a7 + sf
  let a9 = a8 + tf
  let a10 = a9 + g1b
  let a11 = a10 + w
  ret a11
