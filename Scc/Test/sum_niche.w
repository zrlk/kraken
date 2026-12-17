-- Niche sums: one model word.  An enumeration (`Unit + Unit + Unit`) is one scalar word, its
-- arm index.  `Ptr pub Int + Unit`, `Unit + Ptr pub Int` and the three-pointer sum are one trace
-- word: a reference tagged with its slot (0, 1, 2), or a payload-free arm's index.
-- `Loc pub Int + Unit` adds the locative's offset word.  Values pass through registers,
-- arguments (six two-word sums: 12 argument words, some on the stack), results, an own cell, a
-- pub cell and a buffer (`Unit + Ptr pub Int`: its zero word is 0, so its slots are born arm 0).
-- Exit status: enumv 1 + 2 + 3, optv 5 + 100, ptr3 7 + 17 + 27, locv 9 + 50, the cells 5 + 5, the
-- buffer 7 + 1 + 1, six 9 + 9 + 50 + 9 + 50 + 9, pick 100 + 7, pl 5 + 39 + 60: 587 = 75 mod
-- 256.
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

def uptr(s : Unit + Ptr pub Int) : Int =
  case s of
  | inl u =>
    ret 1
  | inr p =>
    let v = load p
    ret v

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

def six(a : (Loc pub Int + Unit) * (Loc pub Int + Unit) * (Loc pub Int + Unit) * (Loc pub Int + Unit) * (Loc pub Int + Unit) * (Loc pub Int + Unit)) : Int =
  let (s1, r1) = a
  let (s2, r2) = r1
  let (s3, r3) = r2
  let (s4, r4) = r3
  let (s5, s6) = r4
  let v1 = locv(s1)
  let v2 = locv(s2)
  let v3 = locv(s3)
  let v4 = locv(s4)
  let v5 = locv(s5)
  let v6 = locv(s6)
  let t1 = v1 + v2
  let t2 = t1 + v3
  let t3 = t2 + v4
  let t4 = t3 + v5
  let t5 = t4 + v6
  ret t5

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
  let oc = new[Ptr pub Int + Unit] o1
  let ov = load oc
  let r10 = optv(ov)
  let ocp = publish oc
  let ov2 = load ocp
  let r11 = optv(ov2)
  let k = 3
  let m = nameI k
  let b = newBuf[Unit + Ptr pub Int] m
  let up = inr[Unit] q
  let bp = publish b
  let l1b = bp[1]
  let st1 = store l1b up
  let x1 = load l1b
  let l0b = bp[0]
  let x0 = load l0b
  let l2b = bp[2]
  let x2 = load l2b
  let ra = uptr(x1)
  let rb = uptr(x0)
  let rc = uptr(x2)
  let r12a = ra + rb
  let r12b = r12a + rc
  let pz = (z, q)
  let one = 1
  let po = (one, q)
  let n0 = pick(pz)
  let n1 = pick(po)
  let rn0 = optv(n0)
  let rn1 = optv(n1)
  let lo3 = inl[Unit] l1
  let lo4 = inr[Loc pub Int] u
  let a5 = (lo4, lo3)
  let a4 = (lo3, a5)
  let a3 = (lo4, a4)
  let a2 = (lo3, a3)
  let a1 = (lo3, a2)
  let r13 = six(a1)
  let pl0 = inl[Loc pub Int + Unit] p
  let lo5 = inl[Unit] l1
  let pl1 = inr[Ptr pub Int] lo5
  let lo6 = inr[Loc pub Int] u
  let pl2 = inr[Ptr pub Int] lo6
  let q0 = pl(pl0)
  let q1 = pl(pl1)
  let q2 = pl(pl2)
  let q3 = q0 + q1
  let q4 = q3 + q2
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
  let w12 = w11 + r12b
  let w13 = w12 + r13
  let w14 = w13 + rn0
  let w15 = w14 + rn1
  let w16 = w15 + q4
  ret w16
