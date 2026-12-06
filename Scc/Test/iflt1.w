-- The comparison form `iflt a < b as i then e1 else e2`: an unsigned comparison of two
-- integers (WeakCore's numbers are naturals), with `i` bound to `a`'s value in both
-- branches.  `pick` returns its third component when `a < b` and its fourth otherwise;
-- `same` returns `i` itself in the `lt` branch and `i + 64` in the other.  Operands at or
-- above 2^63 are compared unsigned: 2^63 < 5 is false and 5 < 2^64 - 1 is true.
-- Exit status: 1 + 2 + 4 + 8 + (2^63 + 16) + (40 + 64) = 2^63 + 135, so 135.
def pick{n}(a : Int * Int[n] * Int * Int) : Int =
  let (s, r1) = a
  let (k, r2) = r1
  let (t, e) = r2
  let m = nameI s
  iflt m < k as i then
    ret t
  else
    ret e

def same{n}(a : Int * Int[n]) : Int =
  let (s, k) = a
  let m = nameI s
  iflt m < k as i then
    ret i
  else
    let j = i + 64
    ret j

def main(u : Unit) : Int =
  let nil0 = 0
  let a1 = 3
  let b1 = 10
  let n1 = nameI b1
  let c1 = 1
  let p1 = (c1, nil0)
  let q1 = (n1, p1)
  let w1 = (a1, q1)
  let r1 = pick{n1}(w1)
  let a2 = 10
  let b2 = 3
  let n2 = nameI b2
  let c2 = 2
  let p2 = (nil0, c2)
  let q2 = (n2, p2)
  let w2 = (a2, q2)
  let r2 = pick{n2}(w2)
  let a3 = 9223372036854775808
  let b3 = 5
  let n3 = nameI b3
  let c3 = 4
  let p3 = (nil0, c3)
  let q3 = (n3, p3)
  let w3 = (a3, q3)
  let r3 = pick{n3}(w3)
  let a4 = 5
  let b4 = 18446744073709551615
  let n4 = nameI b4
  let c4 = 8
  let p4 = (c4, nil0)
  let q4 = (n4, p4)
  let w4 = (a4, q4)
  let r4 = pick{n4}(w4)
  let a5 = 9223372036854775824
  let b5 = 9223372036854775825
  let n5 = nameI b5
  let w5 = (a5, n5)
  let r5 = same{n5}(w5)
  let a6 = 40
  let b6 = 8
  let n6 = nameI b6
  let w6 = (a6, n6)
  let r6 = same{n6}(w6)
  let s1 = r1 + r2
  let s2 = s1 + r3
  let s3 = s2 + r4
  let s4 = s3 + r6
  let s5 = s4 + r5
  ret s5
