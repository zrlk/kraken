-- A spawn and a buffer inside a branch of the comparison form `iflt`: in the `lt` branch
-- (2 < 5), `go` sizes a buffer by the bound, writes slot `i` twice (the second `xchg`
-- returns the first value, 7), spawns `worker`, which sets a flag with a release store
-- and unparks main, and waits for the flag.  Exit status: 7 + 1 (the flag) + 2 (`i`) = 10.
def worker(a : Ptr pub Int * ThreadId) : Unit =
  let (f, me) = a
  let s = store rel f 1
  let w = unpark me
  ret ()

def wait(f : Ptr pub Int) : Int =
  let x = load acq f
  if x = 1 then
    ret x
  else
    let p = park ()
    tail wait(f)

def go{n}(a : (Int * Int[n]) * (Ptr pub Int * ThreadId)) : Int =
  let (q, fm) = a
  let (s, k) = q
  let (f, me) = fm
  let m = nameI s
  iflt m < k as i then
    let b = newBuf[Int] k
    let o1 = xchg b[i] 7
    let o2 = xchg b[i] 9
    let t = spawn{worker}(fm)
    let v = wait(f)
    let r1 = o2 + v
    let r2 = r1 + i
    ret r2
  else
    ret 100

def main(me : ThreadId) : Int =
  let z = zero[Int]
  let f0 = new[Int] z
  let f = publish f0
  let s = 2
  let k = 5
  let n = nameI k
  let q = (s, n)
  let fm = (f, me)
  let a = (q, fm)
  let r = go{n}(a)
  ret r
