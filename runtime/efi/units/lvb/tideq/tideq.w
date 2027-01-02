-- ThreadId equality across flips: an id carries its holder's good colour; ids compare without it.
-- `main` stores its own `ThreadId` in a published cell, then runs 200 000 allocating rounds
-- (lvbloop's shape plus one short-lived 64-word buffer, so that the driver flips and the thread
-- reaches safe points while the phase flips) carrying the cell. Each round reloads the cell and
-- compares it with `me` (`=`, without colour), and `cas`es the cell from `me` to `me`; a round
-- in which the reload differs, or the cas fails, clears that check's flag for good. `main`
-- spawns a worker before the rounds and another after them (a TID_TEST kernel prints the phase
-- generation at each spawn's TCB); neither worker's `ThreadId` may equal `me` (the control).
-- Exit status: 1 (every reload equal) + 2 (every cas succeeded) + 4 (the control), 7.
def worker(u : Int) : Unit =
  ret ()

def eqBit(a : (ThreadId * ThreadId) * Int) : Int =
  let (ids, f) = a
  let (l, me) = ids
  if l = me then
    ret f
  else
    ret 0

def casBit(a : (Ptr pub ThreadId * ThreadId) * Int) : Int =
  let (bm, f) = a
  let (box, me) = bm
  cas box me -> me as t then
    ret f
  else
    ret 0

def round(a : U64 * ((Int * Int) * (Ptr pub ThreadId * (ThreadId * Ptr pub (Ptr pub Int))))) : Int =
  let (k, r) = a
  let (flags, rest) = r
  let (eqb, casb) = flags
  let (box, mh) = rest
  let (me, prev) = mh
  let z0 = cvt U64 0
  let c = fcmp eq k z0
  if c = 1 then
    let s = eqb + casb
    ret s
  else
    let kb = 64
    let b = newBuf[Int] kb
    let z = zero[Int]
    let c0 = new[Int] z
    let kv = toInt k
    let s0 = store c0 kv
    let p = publish c0
    let h0 = new[Ptr pub Int] p
    let h = publish h0
    let q = load prev
    let v = load q
    let l = load box
    let ids = (l, me)
    let ea = (ids, eqb)
    let e1 = eqBit(ea)
    let bm = (box, me)
    let ca = (bm, casb)
    let e2 = casBit(ca)
    let one = cvt U64 1
    let k1 = fop sub k one
    let flags1 = (e1, e2)
    let mh1 = (me, h)
    let rest1 = (box, mh1)
    let r1 = (flags1, rest1)
    let a1 = (k1, r1)
    tail round(a1)

def main(me : ThreadId) : Int =
  let b0 = new[ThreadId] me
  let box = publish b0
  let z1 = 0
  let t1 = spawn{worker}(z1)
  let z = zero[Int]
  let c0 = new[Int] z
  let p = publish c0
  let h0 = new[Ptr pub Int] p
  let h = publish h0
  let n = cvt U64 200000
  let one = 1
  let two = 2
  let flags = (one, two)
  let mh = (me, h)
  let rest = (box, mh)
  let r = (flags, rest)
  let a = (n, r)
  let s = round(a)
  let z2 = 0
  let t2 = spawn{worker}(z2)
  if t1 = me then
    ret s
  else
    if t2 = me then
      ret s
    else
      let s4 = s + 4
      ret s4
