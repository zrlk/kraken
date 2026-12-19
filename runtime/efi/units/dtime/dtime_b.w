-- dtime: the load of the DRIVE_TIMING images (the drive at a preemption; a driver's wake-up). Untrusted test unit.
-- main is the driver: it spawns the compute threads, then parks in a loop (waitAll), doing a short
-- straight-line block after every wake, until every compute thread has set its flag. Its wakes come
-- from the compute threads (an unpark after every round) and, in a PARK_TEST_TICKS image, from the
-- tick (the timer- or line-sourced wake of DRIVE_TIMING). The compute threads alternate:
--   warm: rounds of warmIn, a loop over one straight-line block of 64 adds (mid-block preemptions);
--   cold: rounds of coldSum, a non-tail recursion coldDepth() deep, which walks a stack of several MiB
--         (more than a 2 MiB second-level cache) on every round.
-- The constants (threads(), rounds(), warmIters(), coldDepth()) are the only lines that differ
-- between the QEMU text and the board text (README). Exit status 15.
def threads(u : Unit) : U64 =
  let n = cvt U64 8
  ret n

def rounds(u : Unit) : U64 =
  let n = cvt U64 40000
  ret n

def warmIters(u : Unit) : U64 =
  let n = cvt U64 20000
  ret n

def coldDepth(u : Unit) : U64 =
  let n = cvt U64 60000
  ret n

def warmIn(a : U64 * U64) : U64 =
  let (i, x) = a
  let z = cvt U64 0
  let c = fcmp eq i z
  if c = 1 then
    ret x
  else
    let one = cvt U64 1
    let w0 = fop add x one
    let w1 = fop add w0 one
    let w2 = fop add w1 one
    let w3 = fop add w2 one
    let w4 = fop add w3 one
    let w5 = fop add w4 one
    let w6 = fop add w5 one
    let w7 = fop add w6 one
    let w8 = fop add w7 one
    let w9 = fop add w8 one
    let w10 = fop add w9 one
    let w11 = fop add w10 one
    let w12 = fop add w11 one
    let w13 = fop add w12 one
    let w14 = fop add w13 one
    let w15 = fop add w14 one
    let w16 = fop add w15 one
    let w17 = fop add w16 one
    let w18 = fop add w17 one
    let w19 = fop add w18 one
    let w20 = fop add w19 one
    let w21 = fop add w20 one
    let w22 = fop add w21 one
    let w23 = fop add w22 one
    let w24 = fop add w23 one
    let w25 = fop add w24 one
    let w26 = fop add w25 one
    let w27 = fop add w26 one
    let w28 = fop add w27 one
    let w29 = fop add w28 one
    let w30 = fop add w29 one
    let w31 = fop add w30 one
    let w32 = fop add w31 one
    let w33 = fop add w32 one
    let w34 = fop add w33 one
    let w35 = fop add w34 one
    let w36 = fop add w35 one
    let w37 = fop add w36 one
    let w38 = fop add w37 one
    let w39 = fop add w38 one
    let w40 = fop add w39 one
    let w41 = fop add w40 one
    let w42 = fop add w41 one
    let w43 = fop add w42 one
    let w44 = fop add w43 one
    let w45 = fop add w44 one
    let w46 = fop add w45 one
    let w47 = fop add w46 one
    let w48 = fop add w47 one
    let w49 = fop add w48 one
    let w50 = fop add w49 one
    let w51 = fop add w50 one
    let w52 = fop add w51 one
    let w53 = fop add w52 one
    let w54 = fop add w53 one
    let w55 = fop add w54 one
    let w56 = fop add w55 one
    let w57 = fop add w56 one
    let w58 = fop add w57 one
    let w59 = fop add w58 one
    let w60 = fop add w59 one
    let w61 = fop add w60 one
    let w62 = fop add w61 one
    let w63 = fop add w62 one
    let i1 = fop sub i one
    let q = (i1, w63)
    tail warmIn(q)

def coldSum(n : U64) : U64 =
  let z = cvt U64 0
  let c = fcmp eq n z
  if c = 1 then
    ret n
  else
    let one = cvt U64 1
    let m = fop sub n one
    let r = coldSum(m)
    let s = fop add r one
    ret s

def work(a : (U64 * U64) * ThreadId) : Unit =
  let (kr, me) = a
  let (k, r) = kr
  let z = cvt U64 0
  let c = fcmp eq r z
  if c = 1 then
    ret ()
  else
    let cold = fcmp eq k z
    if cold = 1 then
      let d = coldDepth(())
      let s = coldSum(d)
      let w = unpark me
      let one = cvt U64 1
      let r1 = fop sub r one
      let kr1 = (k, r1)
      let q = (kr1, me)
      tail work(q)
    else
      let n = warmIters(())
      let p = (n, z)
      let s = warmIn(p)
      let w = unpark me
      let one = cvt U64 1
      let r1 = fop sub r one
      let kr1 = (k, r1)
      let q = (kr1, me)
      tail work(q)

def worker(a : (Ptr pub Int * U64) * ThreadId) : Unit =
  let (fk, me) = a
  let (f, k) = fk
  let r = rounds(())
  let kr = (k, r)
  let q = (kr, me)
  let u = work(q)
  let s = store rel f 1
  let w = unpark me
  ret ()

def waitOne(d : Ptr pub Int) : Int =
  let x = load acq d
  if x = 0 then
    let p = park ()
    let one = cvt U64 1
    let z = cvt U64 0
    let v0 = fop add z one
    let v1 = fop add v0 one
    let v2 = fop add v1 one
    let v3 = fop add v2 one
    let v4 = fop add v3 one
    let v5 = fop add v4 one
    let v6 = fop add v5 one
    let v7 = fop add v6 one
    let v8 = fop add v7 one
    let v9 = fop add v8 one
    let v10 = fop add v9 one
    let v11 = fop add v10 one
    let v12 = fop add v11 one
    let v13 = fop add v12 one
    let v14 = fop add v13 one
    let v15 = fop add v14 one
    tail waitOne(d)
  else
    ret x

def spawnAll(a : (U64 * U64) * ThreadId) : Int =
  let (kt, me) = a
  let (k, t) = kt
  let z = cvt U64 0
  let c = fcmp eq k z
  if c = 1 then
    ret 0
  else
    let zi = zero[Int]
    let d0 = new[Int] zi
    let d = publish d0
    let dk = (d, t)
    let arg = (dk, me)
    let th = spawn{worker}(arg)
    let one = cvt U64 1
    let k1 = fop sub k one
    let t1 = fop sub one t
    let kt1 = (k1, t1)
    let b = (kt1, me)
    let r = spawnAll(b)
    let v = waitOne(d)
    let s = r + v
    ret s

def main(me : ThreadId) : Int =
  let n = threads(())
  let one = cvt U64 1
  let kt = (n, one)
  let a = (kt, me)
  let r = spawnAll(a)
  ret 15
