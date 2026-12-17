-- Nested sums are flattened (`TermRun.armsOf`).  `inl` of a niche sum into a niche sum keeps
-- its word; `inr` of one shifts its arm indices and slots; `case` re-injects an arm into the
-- branch's sum (a reference's slot changes, `Ptr + (Ptr + Unit)`); tier changes niche -> wide
-- (`(Ptr + Unit) + Int`) and back in `case`; an enumeration injected into a sum with a pointer
-- arm; a wide sum injected into a wider one.
-- Exit status: a1 5 + 100 + 30, a2 5 + 100 + 12, a3 5 + 100 + 8, a4 5 + 8, a5 2 + 1 + 9,
-- a6 5 + 7 + 100: 502 = 246 mod 256.
def optv(s : Ptr pub Int + Unit) : Int =
  case s of
  | inl p =>
    let v = load p
    ret v
  | inr u =>
    ret 100

-- (Ptr + Unit) + Ptr: arms Ptr (slot 0), Unit, Ptr (slot 1)
def a1(s : (Ptr pub Int + Unit) + Ptr pub Int) : Int =
  case s of
  | inl x =>
    let v = optv(x)
    ret v
  | inr q =>
    let v = load q
    let w = v + 23
    ret w

-- Unit + (Ptr + Unit): arms Unit, Ptr (slot 0), Unit
def a2(s : Unit + (Ptr pub Int + Unit)) : Int =
  case s of
  | inl u =>
    ret 12
  | inr x =>
    let v = optv(x)
    ret v

-- (Ptr + Unit) + Int: wide
def a3(s : (Ptr pub Int + Unit) + Int) : Int =
  case s of
  | inl x =>
    let v = optv(x)
    ret v
  | inr i =>
    ret i

-- Ptr + (Ptr + Unit): the second pointer has slot 1 here, slot 0 in the branch
def a4(s : Ptr pub Int + (Ptr pub Int + Unit)) : Int =
  case s of
  | inl p =>
    let v = load p
    let w = v + 1
    ret w
  | inr x =>
    let v = optv(x)
    ret v

-- Ptr + (Unit + Unit): an enumeration injected next to a pointer
def a5(s : Ptr pub Int + (Unit + Unit)) : Int =
  case s of
  | inl p =>
    ret 9
  | inr e =>
    case e of
    | inl u =>
      ret 2
    | inr w =>
      ret 1

-- (Int + Unit) + Unit: wide in wide
def a6(s : (Int + Unit) + Unit) : Int =
  case s of
  | inl x =>
    case x of
    | inl i =>
      ret i
    | inr u =>
      ret 7
  | inr w =>
    ret 100

def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 5
  let p = publish c0
  let c1 = new[Int] z
  let s1 = store c1 7
  let q = publish c1
  let sp = inl[Unit] p
  let su = inr[Ptr pub Int] u
  let t1 = inl[Ptr pub Int] sp
  let t2 = inl[Ptr pub Int] su
  let t3 = inr[Ptr pub Int + Unit] q
  let r1 = a1(t1)
  let r2 = a1(t2)
  let r3 = a1(t3)
  let v1 = inr[Unit] sp
  let v2 = inr[Unit] su
  let v3 = inl[Ptr pub Int + Unit] u
  let r4 = a2(v1)
  let r5 = a2(v2)
  let r6 = a2(v3)
  let w1 = inl[Int] sp
  let w2 = inl[Int] su
  let eight = 8
  let w3 = inr[Ptr pub Int + Unit] eight
  let r7 = a3(w1)
  let r8 = a3(w2)
  let r9 = a3(w3)
  let x1 = inr[Ptr pub Int] sp
  let x2 = inl[Ptr pub Int + Unit] q
  let r10 = a4(x1)
  let r11 = a4(x2)
  let e0 = inl[Unit] u
  let e1 = inr[Unit] u
  let y0 = inr[Ptr pub Int] e0
  let y1 = inr[Ptr pub Int] e1
  let y2 = inl[Unit + Unit] p
  let r12 = a5(y0)
  let r13 = a5(y1)
  let r14 = a5(y2)
  let five = 5
  let i5 = inl[Unit] five
  let iu = inr[Int] u
  let z1 = inl[Unit] i5
  let z2 = inl[Unit] iu
  let z3 = inr[Int + Unit] u
  let r15 = a6(z1)
  let r16 = a6(z2)
  let r17 = a6(z3)
  let k1 = r1 + r2
  let k2 = k1 + r3
  let k3 = k2 + r4
  let k4 = k3 + r5
  let k5 = k4 + r6
  let k6 = k5 + r7
  let k7 = k6 + r8
  let k8 = k7 + r9
  let k9 = k8 + r10
  let k10 = k9 + r11
  let k11 = k10 + r12
  let k12 = k11 + r13
  let k13 = k12 + r14
  let k14 = k13 + r15
  let k15 = k14 + r16
  let k16 = k15 + r17
  ret k16
