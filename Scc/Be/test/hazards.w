-- Hazards of the quality back end (scc-be-x64), checked against scc's binary by
-- tools/be_diff.sh:
-- (1) the six result registers of a call stay live after its return label until
--     moved: `six` returns six words, which `mix` uses in a weighted sum while
--     three values live across the call stay in callee-saved registers;
-- (2) a callee writes its caller's outgoing area (the frame bottom) when it
--     tail-calls with stack arguments: `mix` calls `wl`, whose chain tail-calls
--     `ww` (nine words, three on the stack); the values `mix` keeps across that
--     call, and its saved callee-saved registers, must survive.
-- Exit status: the sum mod 256 (scc's binary gives the reference).
def six(a : Int) : ((Int * Int) * (Int * Int)) * (Int * Int) =
  let b = a + 1
  let c = a + 2
  let d = a + 3
  let e = a + 4
  let f = a + 5
  let p = (a, b)
  let q = (c, d)
  let r = (e, f)
  let pq = (p, q)
  let s = (pq, r)
  ret s

def wl(a : (Loc pub Int * U64) * Int) : Int =
  let (x, acc) = a
  let (l, n) = x
  let nil = cvt U64 0
  let c = fcmp eq n nil
  if c = 1 then
    ret acc
  else
    let v = load l
    let acc1 = acc + v
    let one = cvt U64 1
    let n1 = fop sub n one
    let x1 = (l, n1)
    let y1 = (l, n1)
    let xy1 = (x1, y1)
    let z1 = (l, acc1)
    let q = (xy1, z1)
    tail ww(q)

def ww(a : ((Loc pub Int * U64) * (Loc pub Int * U64)) * (Loc pub Int * Int)) : Int =
  let (xy, z) = a
  let (x, y) = xy
  let (l0, n) = x
  let (l1, k) = y
  let (l2, acc) = z
  let x1 = (l0, n)
  let q = (x1, acc)
  tail wl(q)

def mix(kl : Int * Loc pub Int) : Int =
  let (k, l) = kl
  let v1 = k + 10
  let v2 = k + 20
  let v3 = k + 30
  let t = six(k)
  let (pq, r) = t
  let (p, q) = pq
  let (a, b) = p
  let (c, d) = q
  let (e, f) = r
  let b2 = b + b
  let c2 = c + c
  let c3 = c2 + c
  let d2 = d + d
  let d4 = d2 + d2
  let e2 = e + e
  let e4 = e2 + e2
  let e5 = e4 + e
  let f2 = f + f
  let f4 = f2 + f2
  let f6 = f4 + f2
  let s1 = a + b2
  let s2 = s1 + c3
  let s3 = s2 + d4
  let s4 = s3 + e5
  let s5 = s4 + f6
  let n = cvt U64 5
  let x = (l, n)
  let y = (x, s5)
  let w = wl(y)
  let w1 = w + v1
  let w2 = w1 + v2
  let w3 = w2 + v3
  let w4 = w3 + v1
  ret w4

def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 7
  let p0 = publish c0
  let v7 = load p0
  let v9 = v7 + 2
  let q0 = (v7, v9)
  let c1 = new[Int * Int] q0
  let c = publish c1
  let p = fld 0 c
  let k = 3
  let kp = (k, p)
  let m1 = mix(kp)
  let j = 11
  let jp = (j, p)
  let m2 = mix(jp)
  let r = m1 + m2
  ret r
