-- retain (the S4h NEG10/NEG11 unit): lvbloop's allocating loop plus a retained chain, built once in main and never
-- written again: keep -> g -> e (keep and g are pointer cells, e an Int cell holding 7). The chain is held only through
-- the loop's argument (a root), so the pointer fields in keep and g keep the colour they were stored with unless the
-- marker recolours them (MarkHealField). The loop loads through the previous round's holder, as lvbloop does (a heal
-- stub). The chain is loaded only once, after the last round. Exit status: lvbloop's sum plus 7.
def round(a : U64 * ((Int * Ptr pub (Ptr pub Int)) * Ptr pub (Ptr pub (Ptr pub Int)))) : Int =
  let (k, rr) = a
  let (r, keep) = rr
  let (acc, prev) = r
  let z0 = cvt U64 0
  let c = fcmp eq k z0
  if c = 1 then
    let x2 = load keep
    let x1 = load x2
    let x0 = load x1
    let t = acc + x0
    ret t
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
    let rr1 = (r1, keep)
    let a1 = (k1, rr1)
    tail round(a1)

def main(u : Unit) : Int =
  let z = zero[Int]
  let s = 7
  let e0 = new[Int] z
  let es = store e0 s
  let e = publish e0
  let g1 = new[Ptr pub Int] e
  let g = publish g1
  let k2 = new[Ptr pub (Ptr pub Int)] g
  let keep = publish k2
  let c0 = new[Int] z
  let p = publish c0
  let h0 = new[Ptr pub Int] p
  let h = publish h0
  let n = cvt U64 400000
  let r = (z, h)
  let rr = (r, keep)
  let a = (n, rr)
  tail round(a)
