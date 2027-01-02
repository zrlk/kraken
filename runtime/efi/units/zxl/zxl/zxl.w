-- zxl: the light load of the zeroers' cross-domain self-test (build.sh ZERO_XDOM_TEST=1|2,
-- stub/zero_xdom_selftest_x64.cc).
-- Product unit. main spawns three workers and is the fourth itself (QEMU --smp 4: one per CPU, which the kernel
-- reads, not sets). One shared buffer of nine cells: cell i (0 main, 1-3 the workers) is thread i's object count,
-- cell 4 + i its done flag, cell 8 the kernel's end flag. Each of the four, objs() times: park; one buffer of 2045
-- Ints (8 x (1 + 2045) = 16368 bytes), every word stored; its count, stored release. Then its done flag, stored
-- release; a worker unparks main. main waits (acquire loads, parking between) for the workers' flags and then the
-- kernel's end flag (set once the kernel has printed its line), and returns 0. No timing here: the kernel's heavy
-- threads unpark each parked thread when its 2 ms period comes, and read the counts; the kernel finds the buffer as
-- the word the spawns pass first (scc_rt_spawn's argument).
def objs(u : Unit) : U64 =
  let n = cvt U64 1500
  ret n

-- fill((buffer, k), v): stores v in cells k.. of an owned buffer; the buffer is dropped.
def fill(a : (exists a. ({Loc own Array[a] Int | ini >= a} * Int[a]) * Int) * Int) : Int =
  let (o, v) = a
  let <n, s> = unpack o
  let (bn, k) = s
  let (b, nv) = bn
  let wi = nameI k
  iflt wi < nv as i then
    let x = xchg b[i] v
    let k1 = k + 1
    let bn1 = (b, nv)
    let s1 = (bn1, k1)
    let o1 = pack s1 at n : exists a. ({Loc own Array[a] Int | ini >= a} * Int[a]) * Int
    let a1 = (o1, v)
    tail fill(a1)
  else
    ret k

-- obj(v): one object of 2045 Ints, every word v.
def obj(v : Int) : Int =
  let c = 2045
  let w = nameI c
  let b = newBuf[Int] w
  let bn = (b, w)
  let s = (bn, 0)
  let o = pack s at w : exists a. ({Loc own Array[a] Int | ini >= a} * Int[a]) * Int
  let a = (o, v)
  tail fill(a)

-- put(sh, (j, v)): stores v, release, in cell j of the shared buffer.
def put(a : (exists a. ({Loc pub Array[a] Int | ini >= a} * Int[a]) * Int) * (Int * Int)) : Int =
  let (sh, jv) = a
  let (j, v) = jv
  let <n, s> = unpack sh
  let (bn, len) = s
  let (b, nv) = bn
  let wj = nameI j
  iflt wj < nv as i then
    let l = b[i]
    let x = store rel l v
    ret 1
  else
    ret 0

-- get(sh, j): cell j of the shared buffer, an acquire load (0 if j is not a cell).
def get(a : (exists a. ({Loc pub Array[a] Int | ini >= a} * Int[a]) * Int) * Int) : Int =
  let (sh, j) = a
  let <n, s> = unpack sh
  let (bn, len) = s
  let (b, nv) = bn
  let wj = nameI j
  iflt wj < nv as i then
    let l = b[i]
    let x = load acq l
    ret x
  else
    ret 0

-- run(sh, (i, k)): thread i's objects from the k-th on.
def run(a : (exists a. ({Loc pub Array[a] Int | ini >= a} * Int[a]) * Int) * (Int * U64)) : Int =
  let (sh, ik) = a
  let (i, k) = ik
  let u = ()
  let n = objs(u)
  let c = fcmp eq k n
  if c = 1 then
    ret 0
  else
    let p = park ()
    let kv = toInt k
    let f = obj(kv)
    let one = cvt U64 1
    let k1 = fop add k one
    let kv1 = toInt k1
    let jv = (i, kv1)
    let pa = (sh, jv)
    let r = put(pa)
    let ik1 = (i, k1)
    let a1 = (sh, ik1)
    tail run(a1)

-- done(sh, i): thread i's flag.
def done(a : (exists a. ({Loc pub Array[a] Int | ini >= a} * Int[a]) * Int) * Int) : Int =
  let (sh, i) = a
  let j = i + 4
  let jv = (j, 1)
  let pa = (sh, jv)
  tail put(pa)

def worker(a : ((exists a. ({Loc pub Array[a] Int | ini >= a} * Int[a]) * Int) * Int) * ThreadId) : Unit =
  let (si, me) = a
  let (sh, i) = si
  let z = cvt U64 0
  let ik = (i, z)
  let ra = (sh, ik)
  let r = run(ra)
  let da = (sh, i)
  let d = done(da)
  let w = unpark me
  ret ()

-- join(sh, j): waits for cells j + 4 .. 8: the flags of threads j..3, then the kernel's end flag.
def join(a : (exists a. ({Loc pub Array[a] Int | ini >= a} * Int[a]) * Int) * U64) : Int =
  let (sh, j) = a
  let four = cvt U64 4
  let five = cvt U64 5
  let c = fcmp eq j five
  if c = 1 then
    ret 0
  else
    let f0 = fop add j four
    let f = toInt f0
    let ga = (sh, f)
    let x = get(ga)
    if x = 1 then
      let one = cvt U64 1
      let j1 = fop add j one
      let a1 = (sh, j1)
      tail join(a1)
    else
      let p = park ()
      let a1 = (sh, j)
      tail join(a1)

def main(me : ThreadId) : Int =
  let c = 9
  let w = nameI c
  let b0 = newBuf[Int] w
  let b = publish b0
  let bw = (b, w)
  let s = (bw, 9)
  let sh = pack s at w : exists a. ({Loc pub Array[a] Int | ini >= a} * Int[a]) * Int
  let s1 = (sh, 1)
  let a1 = (s1, me)
  let t1 = spawn worker a1 : ((exists a. ({Loc pub Array[a] Int | ini >= a} * Int[a]) * Int) * Int) * ThreadId
  let s2 = (sh, 2)
  let a2 = (s2, me)
  let t2 = spawn worker a2 : ((exists a. ({Loc pub Array[a] Int | ini >= a} * Int[a]) * Int) * Int) * ThreadId
  let s3 = (sh, 3)
  let a3 = (s3, me)
  let t3 = spawn worker a3 : ((exists a. ({Loc pub Array[a] Int | ini >= a} * Int[a]) * Int) * Int) * ThreadId
  let z = cvt U64 0
  let ik = (0, z)
  let ra = (sh, ik)
  let r = run(ra)
  let da = (sh, 0)
  let d = done(da)
  let j1 = cvt U64 1
  let ja = (sh, j1)
  let jn = join(ja)
  ret 0
