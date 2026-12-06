-- Two threads count to 10000 with `cas`: `main` and a spawned `worker` each do
-- 5000 increments of the shared cell (a plain load, `+ 1`, then `cas` from the
-- value read; a failed `cas` retries).  The worker then wakes `main` as in
-- `wake.w` (a release store of the flag, `unpark`); `main` waits for the flag
-- and returns 0 if the cell holds 10000, else 1.
def incr(a : Ptr pub Int * Int) : Unit =
  let (c, k) = a
  if k = 5000 then
    ret ()
  else
    let v = load c
    let w = v + 1
    cas c v -> w as t then
      let k2 = k + 1
      let a2 = (c, k2)
      tail incr(a2)
    else
      let a3 = (c, k)
      tail incr(a3)

def worker(a : (Ptr pub Int * Ptr pub Int) * ThreadId) : Unit =
  let (cf, j) = a
  let (c, f) = cf
  let b = (c, 0)
  let u = incr(b)
  let d = store rel f 1
  let w = unpark j
  ret ()

def waitLoop(f : Ptr pub Int) : Unit =
  let d = load acq f
  if d = 1 then
    ret ()
  else
    let p = park ()
    tail waitLoop(f)

def main(me : ThreadId) : Int =
  let z = zero[Int]
  let o = new[Int] z
  let c = publish o
  let fo = new[Int] z
  let f = publish fo
  let cf = (c, f)
  let p = (cf, me)
  let t = spawn{worker}(p)
  let b = (c, 0)
  let u = incr(b)
  let x = waitLoop(f)
  let n = load c
  if n = 10000 then
    ret 0
  else
    ret 1
