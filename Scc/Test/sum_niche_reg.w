-- Niche sums with every argument in registers (at most six words: x86-64's six argument
-- registers, AArch64's eight), so that the certificate's placement check covers every function
-- on both ISAs (sum_niche.w's `six` passes words on the stack, outside the certified prologue
-- shape).  An enumeration, `Ptr pub Int + Unit`, a three-pointer sum, `Loc pub Int + Unit` (two
-- words), three of those in one argument, a pointer and a locative in one sum, and a sum result.
-- Exit status: enumv 1 + 2 + 3, optv 5 + 100, ptr3 7 + 17 + 27, locv 9 + 50, three 9 + 50 + 9,
-- pl 5 + 39 + 60, pick 100 + 7: 500 = 244 mod 256.
def enumv(s : Unit + Unit + Unit) : Int =
  case s of
  | inl a =>
    ret 1
  | inr b =>
    case b of
    | inl c =>
      ret 2
    | inr d =>
      ret 3

def optv(s : Ptr pub Int + Unit) : Int =
  case s of
  | inl p =>
    let v = load p
    ret v
  | inr u =>
    ret 100

def ptr3(s : Ptr pub Int + Ptr pub Int + Ptr pub Int) : Int =
  case s of
  | inl p =>
    let v = load p
    ret v
  | inr r =>
    case r of
    | inl q =>
      let v = load q
      let w = v + 10
      ret w
    | inr t =>
      let v = load t
      let w = v + 20
      ret w

def locv(s : Loc pub Int + Unit) : Int =
  case s of
  | inl l =>
    let v = load l
    ret v
  | inr u =>
    ret 50

-- three two-word sums: six argument words, all in registers on both ISAs
def three(a : (Loc pub Int + Unit) * (Loc pub Int + Unit) * (Loc pub Int + Unit)) : Int =
  let (s1, r1) = a
  let (s2, s3) = r1
  let v1 = locv(s1)
  let v2 = locv(s2)
  let v3 = locv(s3)
  let t1 = v1 + v2
  let t2 = t1 + v3
  ret t2

-- a pointer (slot 0) and a locative (slot 1) in one niche sum, with the locative's offset word
def pl(s : Ptr pub Int + (Loc pub Int + Unit)) : Int =
  case s of
  | inl p =>
    let v = load p
    ret v
  | inr r =>
    case r of
    | inl l =>
      let v = load l
      let w = v + 30
      ret w
    | inr u =>
      ret 60

-- the arm of a niche sum built from a flag: a result
def pick(a : Int * Ptr pub Int) : Ptr pub Int + Unit =
  let (f, p) = a
  let u = zero[Unit]
  if f = 0 then
    let s = inr[Ptr pub Int] u
    ret s
  else
    let s = inl[Unit] p
    ret s

def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 5
  let p = publish c0
  let c1 = new[Int] z
  let s1 = store c1 7
  let q = publish c1
  let e0 = inl[Unit + Unit] u
  let e1a = inl[Unit] u
  let e1 = inr[Unit] e1a
  let e2a = inr[Unit] u
  let e2 = inr[Unit] e2a
  let r0 = enumv(e0)
  let r1 = enumv(e1)
  let r2 = enumv(e2)
  let o1 = inl[Unit] p
  let o2 = inr[Ptr pub Int] u
  let r3 = optv(o1)
  let r4 = optv(o2)
  let t0 = inl[Ptr pub Int + Ptr pub Int] q
  let t1a = inl[Ptr pub Int] q
  let t1 = inr[Ptr pub Int] t1a
  let t2a = inr[Ptr pub Int] q
  let t2 = inr[Ptr pub Int] t2a
  let r5 = ptr3(t0)
  let r6 = ptr3(t1)
  let r7 = ptr3(t2)
  let pr = (z, z)
  let cc = new[Int * Int] pr
  let ccp = publish cc
  let l1 = fld 1 ccp
  let st = store l1 9
  let lo = inl[Unit] l1
  let r8 = locv(lo)
  let lo2 = inr[Loc pub Int] u
  let r9 = locv(lo2)
  let a2 = (lo2, lo)
  let a1 = (lo, a2)
  let r10 = three(a1)
  let pl0 = inl[Loc pub Int + Unit] p
  let lo5 = inl[Unit] l1
  let pl1 = inr[Ptr pub Int] lo5
  let lo6 = inr[Loc pub Int] u
  let pl2 = inr[Ptr pub Int] lo6
  let q0 = pl(pl0)
  let q1 = pl(pl1)
  let q2 = pl(pl2)
  let pz = (z, q)
  let one = 1
  let po = (one, q)
  let n0 = pick(pz)
  let n1 = pick(po)
  let rn0 = optv(n0)
  let rn1 = optv(n1)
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
  let w11 = w10 + q0
  let w12 = w11 + q1
  let w13 = w12 + q2
  let w14 = w13 + rn0
  let w15 = w14 + rn1
  ret w15
