-- Sums with a mixed locative arm (two offset words): a niche sum `Loc pub (Int * Ptr pub Int) +
-- Unit` is the trace word and two offset words (n = 2); a wide sum `Loc pub (Int * Ptr pub Int)
-- + Int` is the tag, the trace word and two scalar words (n = 3), the `Int` arm leaving the
-- second 0.  Inject, case, the null arm, through arguments and results (an own cell holding
-- such a sum is not lowered yet).
-- Exit status: nl 3 + 30 and 100, wl 3 + 30 and 11: 177.
def nl(s : Loc pub (Int * Ptr pub Int) + Unit) : Int =
  case s of
  | inl l =>
    let r = load l
    let (x, p) = r
    let v = load p
    let t = x + v
    ret t
  | inr u =>
    ret 100

def wl(s : Loc pub (Int * Ptr pub Int) + Int) : Int =
  case s of
  | inl l =>
    let r = load l
    let (x, p) = r
    let v = load p
    let t = x + v
    ret t
  | inr x =>
    ret x

def mk(l : Loc pub (Int * Ptr pub Int)) : Loc pub (Int * Ptr pub Int) + Unit =
  let s = inl[Unit] l
  ret s

def main(u : Unit) : Int =
  let z = zero[Int]
  let c1 = new[Int] z
  let s1 = store c1 30
  let p30 = publish c1
  let k = 2
  let m = nameI k
  let b = newBuf[Int * Ptr pub Int] m
  let three = z + 3
  let r0 = (three, p30)
  let b1 = bufInit b 0 r0
  let b2 = bufInit b1 1 r0
  let bp = publish b2
  let l1 = bp[1]
  let a = mk(l1)
  let n1 = nl(a)
  let a0 = inr[Loc pub (Int * Ptr pub Int)] u
  let n2 = nl(a0)
  let w = inl[Int] l1
  let w1 = wl(w)
  let eleven = z + 11
  let w0 = inr[Loc pub (Int * Ptr pub Int)] eleven
  let w2 = wl(w0)
  let t1 = n1 + n2
  let t2 = t1 + w1
  let t3 = t2 + w2
  ret t3
