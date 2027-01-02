-- units/lvb/hello: the default image's program, a collection diagnostic. It prints `Hello, world`
-- first (the setup block `rodata`'s heap bytes, as Scc/Test/hello1.w), then holds a live set of known values
-- across collections and checks every value at the end, printing fixed lines:
--   Hello, world
--   hello: checking                  (after main's churn, before its check)
--   hello: live set ok | hello: live set FAILED
--   hello: workers joined 2          (after both workers are joined)
-- Exit 0 iff every value in all three threads read back as written; else 3.
-- Live set: main and 2 workers each hold 4 buffers of 163712 Ints (a run of exactly 5 groups of 256 KiB),
-- allocated before any churn and held by `hold`'s frames to the check: 12 runs, 15 MiB. Element j of the buffer
-- at level i of the thread with base t holds t + i * 2^20 + j, never 0 (t = 1, 2^40 + 1, 2^41 + 1).
-- Churn: each thread then runs 96 rounds of a short-lived 4-group buffer (1 MiB, dropped on return) and 200
-- Int cells: 288 MiB in all, sized for >= 2 released lists at the default HEAP_MB 64. At a larger
-- HEAP_MB a run may release nothing, which is expected. Runs only in an image that releases (build.sh refuses
-- it elsewhere; a print-only recipe runs units/lvb/hellomin).
-- Join: each worker stores its result, then sets its flag with a release store and unparks main; main waits
-- with an acquire load, parking in between (park keeps a permit, so an unpark before the park is not lost).

def print{m}(a : ({Loc own Array[m] LanesU8 | ini >= m} * Int[m]) * Int) : Unit =
  ret ()

def rodata(u : Unit) : exists q. ({Loc own Array[q] LanesU8 | ini >= q} * Int[q]) * Int =
  let two = 2
  let m = nameI two
  let b = newBuf[LanesU8] m
  let w0 = asLanes U8 8583909746840200520
  let o0 = xchg b[0] w0
  let w1 = asLanes U8 44634501743
  let o1 = xchg b[1] w1
  let n = 13
  let sm = (b, m)
  let sl0 = (sm, n)
  let sl = pack sl0 at m : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
  ret sl

def sayChecking(x : Int) : Unit =
  let k = 2
  let m = nameI k
  let b = newBuf[LanesU8] m
  let w0 = asLanes U8 7142773259244430696
  let o0 = xchg b[0] w0
  let w1 = asLanes U8 749689262032774504
  let o1 = xchg b[1] w1
  let n = 16
  let sm = (b, m)
  let sl = (sm, n)
  let r = print{m}(sl)
  ret r
def sayOk(x : Int) : Unit =
  let k = 3
  let m = nameI k
  let b = newBuf[LanesU8] m
  let w0 = asLanes U8 7791291605585782120
  let o0 = xchg b[0] w0
  let w1 = asLanes U8 2338605651651294825
  let o1 = xchg b[1] w1
  let w2 = asLanes U8 682863
  let o2 = xchg b[2] w2
  let n = 19
  let sm = (b, m)
  let sl = (sm, n)
  let r = print{m}(sl)
  ret r
def sayFailed(x : Int) : Unit =
  let k = 3
  let m = nameI k
  let b = newBuf[LanesU8] m
  let w0 = asLanes U8 7791291605585782120
  let o0 = xchg b[0] w0
  let w1 = asLanes U8 2338605651651294825
  let o1 = xchg b[1] w1
  let w2 = asLanes U8 2889814190408006
  let o2 = xchg b[2] w2
  let n = 23
  let sm = (b, m)
  let sl = (sm, n)
  let r = print{m}(sl)
  ret r
def sayJoined(x : Int) : Unit =
  let k = 3
  let m = nameI k
  let b = newBuf[LanesU8] m
  let w0 = asLanes U8 8583925140002989416
  let o0 = xchg b[0] w0
  let w1 = asLanes U8 7647239102440108655
  let o1 = xchg b[1] w1
  let w2 = asLanes U8 734685304785365359
  let o2 = xchg b[2] w2
  let n = 24
  let sm = (b, m)
  let sl = (sm, n)
  let r = print{m}(sl)
  ret r
-- cells(k, acc): k small cells, each allocated, written with k, loaded back and dropped; acc + k + ... + 1
def cells(a : U64 * Int) : Int =
  let (k, acc) = a
  let z0 = cvt U64 0
  let c = fcmp eq k z0
  if c = 1 then
    ret acc
  else
    let z = zero[Int]
    let c0 = new[Int] z
    let kv = toInt k
    let s0 = store c0 kv
    let v = load c0
    let acc1 = acc + v
    let one = cvt U64 1
    let k1 = fop sub k one
    let a1 = (k1, acc1)
    tail cells(a1)

-- churn(r, acc): r rounds of a short-lived 4-group buffer and 200 cells
def churn(a : U64 * Int) : Int =
  let (r, acc) = a
  let z0 = cvt U64 0
  let c = fcmp eq r z0
  if c = 1 then
    ret acc
  else
    let b = newBuf[Int] 130944
    let x = load b[130943]
    let cn = cvt U64 200
    let ca = (cn, x)
    let s = cells(ca)
    let acc1 = acc + s
    let one = cvt U64 1
    let r1 = fop sub r one
    let a1 = (r1, acc1)
    tail churn(a1)

-- fill: element i .. i + d of b gets base + its index
def fill{i, d}(a : (({Loc own Array[i+1+d] Int | ini >= i+1+d} * Int[i]) * Int[d]) * Int) : {Loc own Array[i+1+d] Int | ini >= i+1+d} =
  let (w, base) = a
  let (bi, dv) = w
  let (b, iv) = bi
  let v = base + iv
  let o = xchg b[iv] v
  if dv = 0 then
    ret b
  else
    let d1 = dv - 1
    let un = nameI d1
    let i1 = iv + 1
    let jn = nameI i1
    let bi1 = (b, jn)
    let w1 = (bi1, un)
    let a1 = (w1, base)
    tail fill{jn, un}(a1)

-- check: 1 if element i .. i + d of b holds base + its index, else 0 (at the first that does not)
def check{i, d}(a : (({Loc own Array[i+1+d] Int | ini >= i+1+d} * Int[i]) * Int[d]) * Int) : Int =
  let (w, base) = a
  let (bi, dv) = w
  let (b, iv) = bi
  let x = load b[iv]
  let v = base + iv
  if x = v then
    if dv = 0 then
      ret 1
    else
      let d1 = dv - 1
      let un = nameI d1
      let i1 = iv + 1
      let jn = nameI i1
      let bi1 = (b, jn)
      let w1 = (bi1, un)
      let a1 = (w1, base)
      tail check{jn, un}(a1)
  else
    ret 0

-- hold((k, base), (r, who)): k held buffers, one per frame, each filled before the rest and checked after it;
-- under them, r rounds of churn (main, who 0, prints `hello: checking` after its churn). 1 iff every check passed.
def hold(a : (U64 * Int) * (U64 * Int)) : Int =
  let (kt, rw) = a
  let (k, tb) = kt
  let (r, who) = rw
  let z0 = cvt U64 0
  let c = fcmp eq k z0
  if c = 1 then
    let zi = zero[Int]
    let ra = (r, zi)
    let s = churn(ra)
    if who = 0 then
      let u = sayChecking(who)
      ret 1
    else
      ret 1
  else
    let kn = 163712
    let m = nameI kn
    let b = newBuf[Int] m
    let dk = 163711
    let dn = nameI dk
    let z = nameI 0
    let bi = (b, z)
    let w = (bi, dn)
    let fa = (w, tb)
    let b2 = fill{z, dn}(fa)
    let one = cvt U64 1
    let k1 = fop sub k one
    let tb1 = tb + 1048576
    let kt1 = (k1, tb1)
    let a1 = (kt1, rw)
    let rr = hold(a1)
    let bi2 = (b2, z)
    let w2 = (bi2, dn)
    let ca = (w2, tb)
    let ok = check{z, dn}(ca)
    if ok = 1 then
      ret rr
    else
      ret 0

def worker(a : ((Ptr pub Int * Ptr pub Int) * Int) * ThreadId) : Unit =
  let (x, j) = a
  let (fr, tb) = x
  let (f, r) = fr
  let k = cvt U64 4
  let rn = cvt U64 96
  let one = 1
  let kt = (k, tb)
  let rw = (rn, one)
  let ha = (kt, rw)
  let ok = hold(ha)
  let s1 = store r ok
  let s2 = store rel f 1
  let w = unpark j
  ret ()

def waitLoop(f : Ptr pub Int) : Int =
  let d = load acq f
  if d = 1 then
    ret 0
  else
    let p = park ()
    tail waitLoop(f)

-- finish(ok): the result line, then the join line; exit 0 or 3
def finish(ok : Int) : Int =
  if ok = 1 then
    let u = sayOk(ok)
    let v = sayJoined(ok)
    ret 0
  else
    let u = sayFailed(ok)
    let v = sayJoined(ok)
    ret 3

def main(a : (exists q. ({Loc own Array[q] LanesU8 | ini >= q} * Int[q]) * Int) * ThreadId) : Int =
  let (sl0, me) = a
  let <q, sl> = unpack sl0
  let u = print{q}(sl)
  let z = zero[Int]
  let f10 = new[Int] z
  let f1 = publish f10
  let r10 = new[Int] z
  let r1 = publish r10
  let f20 = new[Int] z
  let f2 = publish f20
  let r20 = new[Int] z
  let r2 = publish r20
  let fr1 = (f1, r1)
  let x1 = (fr1, 1099511627777)
  let a1 = (x1, me)
  let t1 = spawn{worker}(a1)
  let fr2 = (f2, r2)
  let x2 = (fr2, 2199023255553)
  let a2 = (x2, me)
  let t2 = spawn{worker}(a2)
  let k = cvt U64 4
  let rn = cvt U64 96
  let zero0 = 0
  let tb = 1
  let kt = (k, tb)
  let rw = (rn, zero0)
  let ha = (kt, rw)
  let okm = hold(ha)
  let j1 = waitLoop(f1)
  let j2 = waitLoop(f2)
  let v1 = load r1
  let v2 = load r2
  let o12 = v1 + v2
  let o = o12 + okm
  if o = 3 then
    let one = 1
    tail finish(one)
  else
    tail finish(zero0)
