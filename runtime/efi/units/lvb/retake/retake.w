-- A released group retaken by another CPU in one generation: main runs
-- lvbloop's loop for 100 000 rounds on its CPU (about 3 MiB of cells and
-- holders, dropped as it goes, so its blocks retire), then spawns a launcher
-- and counts down without allocating. The launcher only spawns one worker and
-- returns; main is in its CPU's run queue then (switched out mid-countdown),
-- so the worker goes to an idle CPU (SpawnTarget keeps a spawn on its own CPU
-- only when that CPU's queue holds no other thread). The worker, on the other
-- CPU, allocates lvbloop's way at the budget of a small heap: the flips its
-- allocation drives release main's retired groups, and the worker's block
-- takes get them. main does not join, so the worker is cut off at the exit.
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

def spin(k : U64) : U64 =
  let z0 = cvt U64 0
  let c = fcmp eq k z0
  if c = 1 then
    ret k
  else
    let one = cvt U64 1
    let k1 = fop sub k one
    tail spin(k1)

def launch(m : U64) : Unit =
  let t = spawn worker m : U64
  ret ()

def main(u : Unit) : Int =
  let n = cvt U64 100000
  let s = start(n)
  let m = cvt U64 16000000
  let t = spawn launch m : U64
  let w = cvt U64 400000000
  let d = spin(w)
  ret s
