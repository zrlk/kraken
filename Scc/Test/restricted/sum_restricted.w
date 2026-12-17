-- Niche and wide sums in restricted functions: `inl`, `inr` and `case` allocate nothing, so
-- WeakCore's checker admits them there (a boxed `inl` allocates and is refused).  `tag3` builds
-- a niche sum of three arms from a pointer and dispatches on it; `wid` a wide one.
-- Exit status: tag3 5 + 1 + 2, wid 4 + 9: 21.
restricted[fuel 128, stack 16] def tag3(a : Int * Ptr pub Int) : Int =
  let (f, p) = a
  let u = zero[Unit]
  if f = 0 then
    let s0 = inl[Unit + Unit] p
    tail pick3(s0)
  else
    if f = 1 then
      let e1 = inl[Unit] u
      let s1 = inr[Ptr pub Int] e1
      tail pick3(s1)
    else
      let e2 = inr[Unit] u
      let s2 = inr[Ptr pub Int] e2
      tail pick3(s2)

restricted[fuel 64, stack 8] def pick3(s : Ptr pub Int + (Unit + Unit)) : Int =
  case s of
  | inl p =>
    let v = load p
    ret v
  | inr e =>
    case e of
    | inl x =>
      ret 1
    | inr y =>
      ret 2

restricted[fuel 64, stack 8] def wid(x : Int) : Int =
  let s = inl[Ptr pub Int] x
  case s of
  | inl i =>
    ret i
  | inr p =>
    ret 0

def main(u : Unit) : Int =
  let z = zero[Int]
  let c = new[Int] z
  let s = store c 5
  let p = publish c
  let a0 = (z, p)
  let one = z + 1
  let a1 = (one, p)
  let two = z + 2
  let a2 = (two, p)
  let r0 = tag3(a0)
  let r1 = tag3(a1)
  let r2 = tag3(a2)
  let four = z + 4
  let r3 = wid(four)
  let nine = z + 9
  let r4 = wid(nine)
  let t1 = r0 + r1
  let t2 = t1 + r2
  let t3 = t2 + r3
  let t4 = t3 + r4
  ret t4
