-- Device arrays and map/unmap under QEMU (untrusted test program, `scc --host raw` only): a device
-- start on the carved 9-word virtio-net package (runtime/efi/stub/start.h, start version 2), as
-- devmem_qemu.w. `main` passes a length to `arr` as a run-time value; `arr` creates a `U16` array
-- of that many slots of device memory (`devNew[U16] h n`, kernel routine slot 14 with 2n bytes),
-- writes 4096 + i to each slot i through `b[i]` (`fill`), reads every slot back with `load acq`
-- (`check`), maps the array for the device (`devMap`, slot 15), and unmaps the bus word
-- (`devUnmap`, slot 16), then prints "devarr ok". Run by Scc/Test/devmem/run_qemu.sh with
-- UNIT=devarr.
--
-- Result (the exit status): 0 after printing the line; 1 a value read back differs (run_qemu.sh
-- --negative compiles a copy that expects 4097 + i); 2 the creation returned null; 3 the map
-- returned 0.

-- The runtime's output extern (as hello1.w): the body is WeakCore's model, not compiled.
def print{m}(a : ({Loc own Array[m] LanesU8 | ini >= m} * Int[m]) * Int) : Unit =
  ret ()

-- Prints "devarr ok\n" (10 bytes in two lane words).
def say(u : Unit) : Unit =
  let e = asLanes U8 0
  let c0 = cvt U8 100
  let c1 = cvt U8 101
  let c2 = cvt U8 118
  let c3 = cvt U8 97
  let c4 = cvt U8 114
  let c5 = cvt U8 114
  let c6 = cvt U8 32
  let c7 = cvt U8 111
  let c8 = cvt U8 107
  let c9 = cvt U8 10
  let x0 = setLane e 0 c0
  let x1 = setLane x0 1 c1
  let x2 = setLane x1 2 c2
  let x3 = setLane x2 3 c3
  let x4 = setLane x3 4 c4
  let x5 = setLane x4 5 c5
  let x6 = setLane x5 6 c6
  let w0 = setLane x6 7 c7
  let y0 = setLane e 0 c8
  let w1 = setLane y0 1 c9
  let two = 2
  let q = nameI two
  let buf = newBuf[LanesU8] q
  let o0 = xchg buf[0] w0
  let o1 = xchg buf[1] w1
  let n = 10
  let sm = (buf, q)
  let sl0 = (sm, n)
  let sl = pack sl0 at q : exists r. ({Loc own Array[r] LanesU8 | ini >= r} * Int[r]) * Int
  let <r, sl1> = unpack sl
  let u2 = print{r}(sl1)
  ret ()

-- Slots s, s+1, ... of the array get 4096 + their index (a store through `b[i]`).
def fill{n}(a : ({Loc dev Array[n] U16 | ini >= n} * Int[n]) * Int) : Unit =
  let (bk, s) = a
  let (b, k) = bk
  let m = nameI s
  iflt m < k as i then
    let c = b[i]
    let v0 = i + 4096
    let v = cvt U16 v0
    let w = store c v
    let s1 = i + 1
    let bk1 = (b, k)
    let a1 = (bk1, s1)
    tail fill{n}(a1)
  else
    ret ()

-- 0 when slots s, s+1, ... hold 4096 + their index (an acquire load through `b[i]`), else 1.
def check{n}(a : ({Loc dev Array[n] U16 | ini >= n} * Int[n]) * Int) : Int =
  let (bk, s) = a
  let (b, k) = bk
  let m = nameI s
  iflt m < k as i then
    let c = b[i]
    let w = load acq c
    let x = toInt w
    let e = i + 4096
    if x = e then
      let s1 = i + 1
      let bk1 = (b, k)
      let a1 = (bk1, s1)
      tail check{n}(a1)
    else
      ret 1
  else
    ret 0

-- Map the array for the device and unmap its bus word: 0, or 3 when the map returns 0 (the
-- unmap of 0 then changes nothing; it comes before the test, since the test's `else` branch may
-- not name the index `d`).
def mapit{d, n}(a : Dev[d] * {Loc dev Array[n] U16 | ini >= n}) : Int =
  let (h, b) = a
  let hb = (h, b)
  let bw = devMap[d, U16, n] hb
  let hw = (h, bw)
  let v = devUnmap[d] hw
  let x = toInt bw
  if x = 0 then
    ret 3
  else
    ret 0

-- Create the array at the run-time length s, fill it, check it, map it, unmap it.
def arr{d}(a : Dev[d] * Int) : Int =
  let (h, s) = a
  let n = nameI s
  let q = devNew[U16] h n
  ifnull q then
    ret 2
  else b =>
    let z = 0
    let bk = (b, n)
    let f = (bk, z)
    let u = fill{n}(f)
    let bk2 = (b, n)
    let g = (bk2, z)
    let r = check{n}(g)
    let hb = (h, b)
    let mr = mapit{d, n}(hb)
    if r = 0 then
      if mr = 0 then
        let u2 = ()
        let y = say(u2)
        ret 0
      else
        ret mr
    else
      ret 1

device def nic(x : Int) : Unit =
  ret ()

def setup(a : exists d. Dev[d] * Blk[d, 4, 32, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 8, rw] * Blk[d, 5, 16, rw] * Blk[d, 6, 32, rw] * Reg[d, 8, ro] * Blk[d, 6, 8, ro] * Blk[d, 2, 16, wo, stride 4]) : (exists d. Dev[d]) * Int =
  let <d, p> = unpack a
  let (dv, p1) = p
  let ca = pack dv at d : exists e. Dev[e]
  let z = 0
  let r = (ca, z)
  ret r

def main(m : (exists d. Dev[d]) * ThreadId) : Int =
  let (ca, t) = m
  let <e, h> = unpack ca
  let s = 300
  let hs = (h, s)
  let r = arr{e}(hs)
  ret r
