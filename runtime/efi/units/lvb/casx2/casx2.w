-- A strong `cas` on a reference cell whose value never changes, across flips on several CPUs.
-- One object X, published as p; two cells s and c, both holding p; nothing ever stores into s or c
-- anything but a copy of p. Three workers each run 200 000 rounds of: load s, store that copy into c,
-- store the round count into w, allocate one short-lived 64-word buffer (so the driver flips). main
-- loads e0 from s once, then runs 200 000 rounds of: allocate one such buffer, `cas c e0 -> e0`
-- (held: e0 lives in main's frame across flips), load e from s, `cas c e -> e` (reload). By the
-- source semantics c always holds p's value, so every cas takes its `ok` branch; a failed held cas
-- clears flag 1 for good, a failed reload cas clears flag 2. Flag 4: a worker ran (w > 0 at the end).
-- Exit status: 1 + 2 + 4 = 7 when no cas failed; 4, 5 or 6 when some cas failed; below 4 when no
-- worker ran. main does not join the workers; they are cut off at the exit.
def casBit(a : (Ptr pub (Ptr pub Int) * Ptr pub Int) * Int) : Int =
  let (ce, f) = a
  let (c, e) = ce
  cas c e -> e as t then
    ret f
  else
    ret 0

def wround(a : U64 * (Ptr pub (Ptr pub Int) * (Ptr pub (Ptr pub Int) * Ptr pub Int))) : Unit =
  let (k, r) = a
  let (s, cw) = r
  let (c, w) = cw
  let z0 = cvt U64 0
  let d = fcmp eq k z0
  if d = 1 then
    ret ()
  else
    let kb = 64
    let b = newBuf[Int] kb
    let v = load s
    let st = store c v
    let kv = toInt k
    let sw = store w kv
    let one = cvt U64 1
    let k1 = fop sub k one
    let cw1 = (c, w)
    let r1 = (s, cw1)
    let a1 = (k1, r1)
    tail wround(a1)

def worker(a : Ptr pub (Ptr pub Int) * (Ptr pub (Ptr pub Int) * Ptr pub Int)) : Unit =
  let n = cvt U64 200000
  let a1 = (n, a)
  tail wround(a1)

def mround(a : U64 * ((Int * Int) * (Ptr pub (Ptr pub Int) * (Ptr pub (Ptr pub Int) * Ptr pub Int)))) : Int =
  let (k, r) = a
  let (flags, rest) = r
  let (f1, f2) = flags
  let (s, ce) = rest
  let (c, e0) = ce
  let z0 = cvt U64 0
  let d = fcmp eq k z0
  if d = 1 then
    let t = f1 + f2
    ret t
  else
    let kb = 64
    let b = newBuf[Int] kb
    let h = (c, e0)
    let ha = (h, f1)
    let f1n = casBit(ha)
    let e = load s
    let q = (c, e)
    let qa = (q, f2)
    let f2n = casBit(qa)
    let one = cvt U64 1
    let k1 = fop sub k one
    let flags1 = (f1n, f2n)
    let ce1 = (c, e0)
    let rest1 = (s, ce1)
    let r1 = (flags1, rest1)
    let a1 = (k1, r1)
    tail mround(a1)

def main(u : Unit) : Int =
  let z = zero[Int]
  let x0 = new[Int] z
  let p = publish x0
  let s0 = new[Ptr pub Int] p
  let s = publish s0
  let c0 = new[Ptr pub Int] p
  let c = publish c0
  let w0 = new[Int] z
  let w = publish w0
  let cw = (c, w)
  let wa = (s, cw)
  let t1 = spawn{worker}(wa)
  let t2 = spawn{worker}(wa)
  let t3 = spawn{worker}(wa)
  let e0 = load s
  let n = cvt U64 200000
  let one = 1
  let two = 2
  let flags = (one, two)
  let ce = (c, e0)
  let rest = (s, ce)
  let r = (flags, rest)
  let a = (n, r)
  let f = mround(a)
  let wv = load w
  let none = 0
  if wv = none then
    ret f
  else
    let f4 = f + 4
    ret f4
