-- phscale: the load of the PHASE_SCALE images (untrusted test unit): N threads that stay runnable
-- while the phase self-test's flipper flips, so that the run queues hold many threads at the flips.
-- main spawns N workers as a binary tree (spawnTree, post-order, depth log2 N): each worker is given
-- its two children's ThreadIds (main's where a child is absent) and parks until the go cell is set,
-- so the spawns run at full speed. main sets go and unparks the root; each worker, once it sees go,
-- unparks its two children (the release takes log2 N steps), then runs rounds() rounds of warmIn
-- (a loop over one straight-line block of 16 adds), adds 1 to the done cell (cas) and unparks main,
-- which parks until done holds N. The constants (threads(), rounds(), warmIters()) are the only
-- lines that differ between the texts (README). Exit status 15.
def threads(u : Unit) : U64 =
  let n = cvt U64 10000
  ret n

def rounds(u : Unit) : U64 =
  let n = cvt U64 600
  ret n

def warmIters(u : Unit) : U64 =
  let n = cvt U64 2000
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
    let i1 = fop sub i one
    let q = (i1, w15)
    tail warmIn(q)

def work(r : U64) : Unit =
  let z = cvt U64 0
  let c = fcmp eq r z
  if c = 1 then
    ret ()
  else
    let n = warmIters(())
    let p = (n, z)
    let s = warmIn(p)
    let one = cvt U64 1
    let r1 = fop sub r one
    tail work(r1)

def bump(c : Ptr pub Int) : Unit =
  let v = load c
  let w = v + 1
  cas c v -> w as t then
    ret ()
  else
    tail bump(c)

def waitGo(g : Ptr pub Int) : Unit =
  let x = load acq g
  if x = 0 then
    let p = park ()
    tail waitGo(g)
  else
    ret ()

def worker(a : ((Ptr pub Int * Ptr pub Int) * (ThreadId * ThreadId)) * ThreadId) : Unit =
  let (gk, me) = a
  let (gd, kids) = gk
  let (g, d) = gd
  let (l, r) = kids
  let u0 = waitGo(g)
  let w0 = unpark l
  let w1 = unpark r
  let n = rounds(())
  let u = work(n)
  let b = bump(d)
  let w = unpark me
  ret ()

def spawnTree(a : U64 * ((Ptr pub Int * Ptr pub Int) * ThreadId)) : ThreadId =
  let (k, gdm) = a
  let (gd, me) = gdm
  let z = cvt U64 0
  let c = fcmp eq k z
  if c = 1 then
    ret me
  else
    let one = cvt U64 1
    let two = cvt U64 2
    let k1 = fop sub k one
    let kl = fop div k1 two
    let kr = fop sub k1 kl
    let al = (kl, gdm)
    let tl = spawnTree(al)
    let ar = (kr, gdm)
    let tr = spawnTree(ar)
    let kids = (tl, tr)
    let gk = (gd, kids)
    let arg = (gk, me)
    let t = spawn{worker}(arg)
    ret t

def waitDone(a : Ptr pub Int * Int) : Unit =
  let (d, n) = a
  let x = load acq d
  if x = n then
    ret ()
  else
    let p = park ()
    tail waitDone(a)

def main(me : ThreadId) : Int =
  let n = threads(())
  let zi = zero[Int]
  let g0 = new[Int] zi
  let g = publish g0
  let d0 = new[Int] zi
  let d = publish d0
  let gd = (g, d)
  let gdm = (gd, me)
  let a = (n, gdm)
  let root = spawnTree(a)
  let s = store rel g 1
  let w = unpark root
  let ni = toInt n
  let wa = (d, ni)
  let u = waitDone(wa)
  ret 15
