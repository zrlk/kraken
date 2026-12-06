-- Index `mod` and `&`: the checker bounds `y mod n` below `n` and `y & m` by `m`.
-- 23 mod 7 = 2 and 23 & 5 = 5, so main returns 7.

def g{n, m}(a : Int[n+1] * Int[m] * Int) : Int =
  let (nv, r) = a
  let (mv, y) = r
  let k = y mod nv
  let j = y & mv
  let s = k + j
  ret s

def main(u : Unit) : Int =
  let six = 6
  let a = nameI six
  let seven = a + 1
  let five = 5
  let b = nameI five
  let y = 23
  let q2 = (b, y)
  let q1 = (seven, q2)
  tail g{a, b}(q1)
