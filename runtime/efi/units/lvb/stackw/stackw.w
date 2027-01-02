-- stackw (stack window rows SW-POS, SW-NEG, SW-NEG', SW-tab; untrusted test input): T = 8256 threads hold a tier-2
-- stack reservation each, all at once. main spawns T workers by a recursion that keeps each worker's ThreadId and
-- its cell in main's frame. A worker recurses 2000 frames deep (96 bytes a frame under scc-x64 27e30b7a: about 188 KiB,
-- past tier 1's 128 KiB, so its stack moves to tier 2, one reservation with 256 KiB committed); at the bottom it adds 1 to the shared counter (a cas loop) and
-- unparks main if it made it T, then parks until its cell is 1, waits (a spin) until its cell is 2, and returns up.
-- main waits (a park loop) until the counter is T, prints "stackw: grown 2040", then on the way back up its
-- recursion sets each worker's cell to 1, unparks it and sets the cell to 2: a worker returns only after main's
-- unpark of it, so no unpark reaches a thread that has exited. Each worker then adds 1 to the done counter, the
-- one that makes it T unparking main; main waits for that and returns 0. No worker returns before all T have
-- grown, so T reservations are live at once.

def print{m}(a : ({Loc own Array[m] LanesU8 | ini >= m} * Int[m]) * Int) : Unit =
  ret ()

def rodata(u : Unit) : exists q. ({Loc own Array[q] LanesU8 | ini >= q} * Int[q]) * Int =
  let three = 3
  let m = nameI three
  let b = newBuf[LanesU8] m
  let w0 = asLanes U8 2322299860975449203
  let o0 = xchg b[0] w0
  let w1 = asLanes U8 3472873921478357607
  let o1 = xchg b[1] w1
  let w2 = asLanes U8 667700
  let o2 = xchg b[2] w2
  let n = 19
  let sm = (b, m)
  let sl0 = (sm, n)
  let sl = pack sl0 at m : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
  ret sl

-- n + 1 to the cell at c; the new value.
def incr(c : Ptr pub Int) : Int =
  let x = load acq c
  let x1 = x + 1
  cas c x -> x1 as t then
    ret x1
  else
    tail incr(c)

-- Until the cell at c is k (counters here never pass k): park, and look again.
def parkUntil(a : Ptr pub Int * Int) : Unit =
  let (c, k) = a
  let x = load acq c
  if x = k then
    ret ()
  else
    let p = park ()
    tail parkUntil(a)

-- Until the cell at c is not 0 (main set it to 1, or already to 2): park, and look again.
def parkNonzero(c : Ptr pub Int) : Unit =
  let x = load acq c
  if x = 0 then
    let p = park ()
    tail parkNonzero(c)
  else
    ret ()

-- Until the cell at c is 2 (main's unpark of this thread is done).
def spinUntil2(c : Ptr pub Int) : Unit =
  let x = load acq c
  if x = 2 then
    ret ()
  else
    tail spinUntil2(c)

-- The bottom of a worker's recursion: counted, then held until main lets it go.
def bottom(a : (Ptr pub Int * ThreadId) * Ptr pub Int) : Int =
  let (shared, mine) = a
  let (cnt, me) = shared
  let k = incr(cnt)
  let t = 8256
  if k = t then
    let w = unpark me
    let u = parkNonzero(mine)
    let v = spinUntil2(mine)
    ret 0
  else
    let u = parkNonzero(mine)
    let v = spinUntil2(mine)
    ret 0

-- n frames deep (not a tail call), then bottom.
def deep(a : U64 * ((Ptr pub Int * ThreadId) * Ptr pub Int)) : Int =
  let (n, r) = a
  let z = cvt U64 0
  let c = fcmp eq n z
  if c = 1 then
    let s = bottom(r)
    ret s
  else
    let one = cvt U64 1
    let m = fop sub n one
    let a1 = (m, r)
    let s = deep(a1)
    let iv = toInt n
    let s1 = s + iv
    ret s1

def worker(a : ((Ptr pub Int * ThreadId) * Ptr pub Int) * Ptr pub Int) : Unit =
  let (r, done) = a
  let (shared, mine) = r
  let (cnt, me) = shared
  let n = cvt U64 2000
  let a1 = (n, r)
  let s = deep(a1)
  let d = incr(done)
  let t = 8256
  if d = t then
    let w = unpark me
    ret ()
  else
    ret ()

-- k more workers spawned; at the bottom, the wait for all T and the line; on the way up each worker let go.
def spawnAll(a : (U64 * (exists q. ({Loc own Array[q] LanesU8 | ini >= q} * Int[q]) * Int)) * ((Ptr pub Int * ThreadId) * Ptr pub Int)) : Unit =
  let (ks, ctx) = a
  let (k, sl0) = ks
  let (shared, done) = ctx
  let (cnt, me) = shared
  let z = cvt U64 0
  let c = fcmp eq k z
  if c = 1 then
    let t = 8256
    let b = (cnt, t)
    let u = parkUntil(b)
    let <q, sl> = unpack sl0
    let p = print{q}(sl)
    ret ()
  else
    let zi = zero[Int]
    let m0 = new[Int] zi
    let mine = publish m0
    let r = (shared, mine)
    let wa = (r, done)
    let th = spawn{worker}(wa)
    let one = cvt U64 1
    let k1 = fop sub k one
    let ks1 = (k1, sl0)
    let a1 = (ks1, ctx)
    let s = spawnAll(a1)
    let o1 = 1
    let s1 = store rel mine o1
    let w = unpark th
    let o2 = 2
    let s2 = store rel mine o2
    ret ()

def main(a : (exists q. ({Loc own Array[q] LanesU8 | ini >= q} * Int[q]) * Int) * ThreadId) : Int =
  let (sl0, me) = a
  let zi = zero[Int]
  let c0 = new[Int] zi
  let cnt = publish c0
  let zj = zero[Int]
  let d0 = new[Int] zj
  let done = publish d0
  let shared = (cnt, me)
  let ctx = (shared, done)
  let k = cvt U64 8256
  let ks = (k, sl0)
  let a1 = (ks, ctx)
  let s = spawnAll(a1)
  let t = 8256
  let b = (done, t)
  let u = parkUntil(b)
  ret 0
