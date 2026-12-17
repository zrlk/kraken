-- Wide sums: (tag, payload), two model words.  `Int + Unit` is two scalar words;
-- `Int + Ptr pub Int` three (tag, reference, scalar); `Loc pub Int + Int` three, the locative's
-- offset and the `Int` payload sharing the scalar word.  Through registers, arguments, results
-- and own cells (a scalar wide sum is a 16-byte pair at an even scalar index).
-- Exit status: iu 3 + 1, ip 4 + 5, the cells 3 + 5, li 9 + 11, mkip 5 + 6, the pair cell 3 + 1:
-- 56.
def iu(s : Int + Unit) : Int =
  case s of
  | inl x =>
    ret x
  | inr u =>
    ret 1

def ip(s : Int + Ptr pub Int) : Int =
  case s of
  | inl x =>
    ret x
  | inr p =>
    let v = load p
    ret v

def li(s : Loc pub Int + Int) : Int =
  case s of
  | inl l =>
    let v = load l
    ret v
  | inr x =>
    ret x

def mkip(a : Int * Ptr pub Int) : Int + Ptr pub Int =
  let (f, p) = a
  if f = 0 then
    let s = inr[Int] p
    ret s
  else
    let s = inl[Ptr pub Int] f
    ret s

def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 5
  let p = publish c0
  let three = z + 3
  let a = inl[Unit] three
  let b = inr[Int] u
  let r0 = iu(a)
  let r1 = iu(b)
  let four = z + 4
  let c = inl[Ptr pub Int] four
  let d = inr[Int] p
  let r2 = ip(c)
  let r3 = ip(d)
  let ca = new[Int + Unit] a
  let va = load ca
  let r4 = iu(va)
  let cd = new[Int + Ptr pub Int] d
  let vd = load cd
  let r5 = ip(vd)
  let pr = (z, z)
  let cc = new[Int * Int] pr
  let ccp = publish cc
  let l1 = fld 1 ccp
  let st = store l1 9
  let e = inl[Int] l1
  let r6 = li(e)
  let eleven = z + 11
  let f = inr[Loc pub Int] eleven
  let r7 = li(f)
  let pz = (z, p)
  let six = z + 6
  let ps = (six, p)
  let m0 = mkip(pz)
  let m1 = mkip(ps)
  let r8 = ip(m0)
  let r9 = ip(m1)
  let ab = (a, b)
  let cab = new[(Int + Unit) * (Int + Unit)] ab
  let g = load cab
  let (g0, g1) = g
  let r10 = iu(g0)
  let r11 = iu(g1)
  let w1 = r0 + r1
  let w2 = w1 + r2
  let w3 = w2 + r3
  let w4 = w3 + r4
  let w5 = w4 + r5
  let w6 = w5 + r6
  let w7 = w6 + r7
  let w8 = w7 + r8
  let w9 = w8 + r9
  let w10 = w9 + r10
  let w11 = w10 + r11
  ret w11
