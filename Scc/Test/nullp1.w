-- Nullable references (`Ptr? μ τ`, `null`, `ifnull`) in own and pub modes: one word, 0 for
-- `null`; `ifnull` compares it with 0 and binds the non-null word at `Ptr μ τ`.  A `Ptr` is
-- passed where a `Ptr?` is expected (WeakCore's subsumption `Ptr μ τ ≤ Ptr? μ τ`).
-- `getP` returns 16 on `null`, `getO` 32; the non-null cells hold 1, 2 and 4.
-- Cases: a pub `null` (16), a published cell (1), an own `null` (32), an own cell (2), a
-- `Ptr?` field born `null` (16) then set (4), `zero[Ptr? pub Int]` (16).
-- Exit status: 16 + 1 + 32 + 2 + 16 + 4 + 16 = 87.
def getP(a : Ptr? pub Int) : Int =
  ifnull a then
    ret 16
  else y =>
    let v = load y
    ret v

def getO(a : Ptr? own Int) : Int =
  ifnull a then
    ret 32
  else y =>
    let v = load y
    ret v

def main(u : Unit) : Int =
  let z = zero[Int]
  let n0 = null : Ptr? pub Int
  let r0 = getP(n0)
  let c1 = new[Int] z
  let s1 = store c1 1
  let p1 = publish c1
  let r1 = getP(p1)
  let n2 = null : Ptr? own Int
  let r2 = getO(n2)
  let c3 = new[Int] z
  let s3 = store c3 2
  let r3 = getO(c3)
  let nc = null : Ptr? pub Int
  let pr = (z, nc)
  let c4 = new[Int * Ptr? pub Int] pr
  let c4p = publish c4
  let f4 = fld 1 c4p
  let e4 = load f4
  let r4 = getP(e4)
  let c5 = new[Int] z
  let s5 = store c5 4
  let p5 = publish c5
  let st = store f4 p5
  let e5 = load f4
  let r5 = getP(e5)
  let zp = zero[Ptr? pub Int]
  let r6 = getP(zp)
  let t1 = r0 + r1
  let t2 = t1 + r2
  let t3 = t2 + r3
  let t4 = t3 + r4
  let t5 = t4 + r5
  let t6 = t5 + r6
  ret t6
