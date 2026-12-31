-- casflip: a compare-and-swap whose expected reference was loaded before flips, and held across them, succeeds.
-- `main` publishes two cells c1 and c2 of type `Ptr? pub Int`, sets each (a cas from null) to its own Int cell, and
-- loads each back through the barrier: e1 and e2, held in main's frame across lvbloop's 400 000 allocating rounds
-- (the thread reaches safe points while the phase flips, and each flip's checkpoint recolours main's references).
-- After the rounds: e1, once `load c1` has reloaded (and so healed) the cell, `cas c1 e1 -> q` must succeed (+1);
-- e2, with c2 not reloaded first, `cas c2 e2 -> q` must succeed (+2): a cmpxchg that meets a stale slot fails, the
-- barrier's re-load heals the slot, and the retry succeeds. A worker is spawned before the rounds and another after
-- them (a TID_TEST kernel prints the phase generation at each spawn's TCB, so a flip between them is shown).
-- Exit status: 1 + 2 = 3; 0 if a set-up cas failed.
def worker(u : Int) : Unit =
  ret ()

def setTo(a : Ptr pub (Ptr? pub Int) * Ptr pub Int) : Int =
  let (c, p) = a
  let n = null : Ptr? pub Int
  cas c n -> p as t then
    ret 1
  else
    ret 0

def casIt(a : (Ptr pub (Ptr? pub Int) * Ptr? pub Int) * (Ptr pub Int * Int)) : Int =
  let (ce, qf) = a
  let (c, e) = ce
  let (q, f) = qf
  cas c e -> q as t then
    ret f
  else
    ret 0

def reloadThenCas(a : (Ptr pub (Ptr? pub Int) * Ptr? pub Int) * (Ptr pub Int * Int)) : Int =
  let (ce, qf) = a
  let (c, e) = ce
  let r = load c
  ifnull r then
    ret 0
  else y =>
    tail casIt(a)

def round(a : U64 * (Int * Ptr pub (Ptr pub Int))) : Int =
  let (k, r) = a
  let (acc, prev) = r
  let z0 = cvt U64 0
  let c = fcmp eq k z0
  if c = 1 then
    ret acc
  else
    let z = zero[Int]
    let c0 = new[Int] z
    let kv = toInt k
    let s0 = store c0 kv
    let p = publish c0
    let h0 = new[Ptr pub Int] p
    let h = publish h0
    let q = load prev
    let v = load q
    let acc1 = acc + v
    let one = cvt U64 1
    let k1 = fop sub k one
    let r1 = (acc1, h)
    let a1 = (k1, r1)
    tail round(a1)

def main(u : Unit) : Int =
  let z = zero[Int]
  let n = null : Ptr? pub Int
  let o1 = new[Ptr? pub Int] n
  let c1 = publish o1
  let o2 = new[Ptr? pub Int] n
  let c2 = publish o2
  let p1o = new[Int] z
  let s1 = store p1o 11
  let p1 = publish p1o
  let p2o = new[Int] z
  let s2 = store p2o 13
  let p2 = publish p2o
  let qo = new[Int] z
  let q = publish qo
  let a1 = (c1, p1)
  let k1 = setTo(a1)
  let a2 = (c2, p2)
  let k2 = setTo(a2)
  let k = k1 + k2
  if k = 2 then
    let e1 = load c1
    let e2 = load c2
    let w0 = 0
    let t1 = spawn{worker}(w0)
    let c0 = new[Int] z
    let pc = publish c0
    let h0 = new[Ptr pub Int] pc
    let h = publish h0
    let nr = cvt U64 400000
    let r = (z, h)
    let ra = (nr, r)
    let sum = round(ra)
    let w1 = 0
    let t2 = spawn{worker}(w1)
    let one = 1
    let two = 2
    let ce1 = (c1, e1)
    let qf1 = (q, one)
    let b1 = (ce1, qf1)
    let x1 = reloadThenCas(b1)
    let ce2 = (c2, e2)
    let qf2 = (q, two)
    let b2 = (ce2, qf2)
    let x2 = casIt(b2)
    let x = x1 + x2
    ret x
  else
    ret 0
