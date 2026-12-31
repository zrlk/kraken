-- spawnalloc's loop with three spawned workers: main takes Unit and spawns
-- three workers whose argument is an Int round count four times main's, so
-- each worker is still allocating when main ends; the worker allocates an Int
-- cell and a holder per round and loads through the previous holder, as
-- lvbloop does. main does not join, so the workers are cut off at the exit.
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

def start(n : U64) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let p = publish c0
  let h0 = new[Ptr pub Int] p
  let h = publish h0
  let r = (z, h)
  let a = (n, r)
  tail round(a)

def worker(n : U64) : Unit =
  let s = start(n)
  ret ()

def main(u : Unit) : Int =
  let n = cvt U64 400000
  let m = cvt U64 1600000
  let t1 = spawn worker m : U64
  let t2 = spawn worker m : U64
  let t3 = spawn worker m : U64
  tail start(n)
