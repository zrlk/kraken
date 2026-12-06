-- Device memory under QEMU (untrusted test program, `scc --host raw` only): a device start on the
-- carved 9-word virtio-net package (runtime/efi/stub/start.h, start version 2). `setup` keeps the
-- device handle; `main` creates one record cell {U8, U16, U32, U64} of device memory for it
-- (`devNew`, kernel routine slot 14, `scc_rt_devmem_create(h, 16, 8)`), writes the four fields at
-- their exact widths, reads them back, and prints "devmem ok" when every value is the one written.
-- Run by Scc/Test/devmem/run_qemu.sh.
--
-- Result (the exit status): 0 after printing the line; 1 a value read back differs (run_qemu.sh
-- --negative compiles a copy that expects 166 in the U8 field); 2 the creation returned null.

-- The runtime's output extern (as hello1.w): the body is WeakCore's model, not compiled.
def print{m}(a : ({Loc own Array[m] LanesU8 | ini >= m} * Int[m]) * Int) : Unit =
  ret ()

-- Prints "devmem ok\n" (10 bytes in two lane words).
def say(u : Unit) : Unit =
  let e = asLanes U8 0
  let c0 = cvt U8 100
  let c1 = cvt U8 101
  let c2 = cvt U8 118
  let c3 = cvt U8 109
  let c4 = cvt U8 101
  let c5 = cvt U8 109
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

-- Create the cell, write, read back, compare.
def cell{d}(h : Dev[d]) : Int =
  let q = devNew[U8 * (U16 * (U32 * U64))] h
  ifnull q then
    ret 2
  else p =>
    let f0 = fld 0 p
    let r1 = fld 1 p
    let f1 = fld 0 r1
    let r2 = fld 1 r1
    let f2 = fld 0 r2
    let f3 = fld 1 r2
    let v0 = cvt U8 165
    let v1 = cvt U16 48879
    let v2 = cvt U32 3735928559
    let v3 = cvt U64 81985529216486895
    let s0 = store f0 v0
    let s1 = store f1 v1
    let s2 = store rel f2 v2
    let s3 = store f3 v3
    let w0 = load f0
    let w1 = load f1
    let w2 = load acq f2
    let w3 = load f3
    let x0 = toInt w0
    let x1 = toInt w1
    let x2 = toInt w2
    let x3 = toInt w3
    if x0 = 165 then
      if x1 = 48879 then
        if x2 = 3735928559 then
          if x3 = 81985529216486895 then
            let u = ()
            let z = say(u)
            ret 0
          else
            ret 1
        else
          ret 1
      else
        ret 1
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
  let r = cell{e}(h)
  ret r
