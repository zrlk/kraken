-- `cas` on a plain `pub` Int cell (always acquire-release, 64-bit; outside the
-- proved fragment: certify.sh gives "not certifiable").  `take` swaps 0 for 1:
-- the first call succeeds (1), the second fails (0).  Then a cell holding
-- 2^64 - 1 (a 64-bit immediate as the expected value): `cas` to 5 succeeds (2),
-- and the cell then holds 5 (4).  Exit status: 1 + 0 + 2 + 4 = 7.
def take(c : Ptr pub Int) : Int =
  cas c 0 -> 1 as t then
    ret 1
  else
    ret 0

def big(c : Ptr pub Int) : Int =
  cas acq rel c 18446744073709551615 -> 5 as t then
    let v = load c
    if v = 5 then
      ret 6
    else
      ret 2
  else
    ret 0

def main(u : Unit) : Int =
  let z = zero[Int]
  let o = new[Int] z
  let c = publish o
  let r1 = take(c)
  let r2 = take(c)
  let o2 = new[Int] z
  let s = store o2 18446744073709551615
  let c2 = publish o2
  let r3 = big(c2)
  let a = r1 + r2
  let b = a + r3
  ret b
