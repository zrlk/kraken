-- A device start whose setup result is passed by reference, under QEMU (untrusted test program,
-- `scc --host raw --start rtl8168` only; Scc/Test/devpage/board.sh's header has the run).
-- `setup` returns 9 words, more than a call's 6 result registers, so it stores them into the
-- unit's .bss block scc_start_res and returns nothing; scc_rt_main loads the package's 8 words
-- from there, zeroes the block and calls `main` by value (Scc/Lower/Raw.lean, `lowerBoard`).
-- The package holds the five characters of "byref" as integers, a heap cell holding 33 ('!'),
-- and the start block's time-stamp counter rate; `main` prints the line those words spell,
-- "byref!", so the line is right only if the words came through scc_start_res.
--
-- Result (the exit status): 0 after printing the line; 1 the cell does not hold 33 (the
-- negative control compiles a copy that expects 34), no line; 2 the rate is 0.

-- The runtime's output extern (as hello1.w): the body is WeakCore's model, not compiled.
def print{m}(a : ({Loc own Array[m] LanesU8 | ini >= m} * Int[m]) * Int) : Unit =
  ret ()

device def nic(x : Int) : Unit =
  ret ()

def setup(a : exists d. Dev[d] * Blk[d, 6, 32, rw] * Blk[d, 2, 32, rw] * Blk[d, 2, 8, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, ro] * Blk[d, 2, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 16, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Int) : (exists e. Dev[e] * Int * Int * Int * Int * Int * Ptr own Int * Int) * Int =
  let <d, p> = unpack a
  let (dv, p1) = p
  let (macmar, p2) = p1
  let (txd, p3) = p2
  let (cc, p4) = p3
  let (intr, p5) = p4
  let (txrx, p6) = p5
  let (c9346, p7) = p6
  let (phy, p8) = p7
  let (eri, p9) = p8
  let (ephy, p10) = p9
  let (ocp, p11) = p10
  let (gphy, p12) = p11
  let (rxmax, p13) = p12
  let (cplus, p14) = p13
  let (rxd, p15) = p14
  let (maxtx, p16) = p15
  let (misc, tps) = p16
  let zi = zero[Int]
  let k = 33
  let bang = zi + k
  let cell = new[Int] bang
  let c0 = 98
  let c1 = 121
  let c2 = 114
  let c3 = 101
  let c4 = 102
  let t6 = (cell, tps)
  let t5 = (c4, t6)
  let t4 = (c3, t5)
  let t3 = (c2, t4)
  let t2 = (c1, t3)
  let t1 = (c0, t2)
  let ca0 = (dv, t1)
  let ca = pack ca0 at d : exists e. Dev[e] * Int * Int * Int * Int * Int * Ptr own Int * Int
  let z = 0
  let r = (ca, z)
  ret r

-- Prints the seven characters b0..b6 and a newline (one lane word).
def say(b : U8 * (U8 * (U8 * (U8 * (U8 * (U8 * U8)))))) : Unit =
  let (b0, r0) = b
  let (b1, r1) = r0
  let (b2, r2) = r1
  let (b3, r3) = r2
  let (b4, r4) = r3
  let (b5, b6) = r4
  let e = asLanes U8 0
  let x0 = setLane e 0 b0
  let x1 = setLane x0 1 b1
  let x2 = setLane x1 2 b2
  let x3 = setLane x2 3 b3
  let x4 = setLane x3 4 b4
  let x5 = setLane x4 5 b5
  let w0 = setLane x5 6 b6
  let one = 1
  let q = nameI one
  let buf = newBuf[LanesU8] q
  let o0 = xchg buf[0] w0
  let n = 7
  let sm = (buf, q)
  let sl0 = (sm, n)
  let sl = pack sl0 at q : exists r. ({Loc own Array[r] LanesU8 | ini >= r} * Int[r]) * Int
  let <r, sl1> = unpack sl
  let u2 = print{r}(sl1)
  ret ()

def main(m : (exists e. Dev[e] * Int * Int * Int * Int * Int * Ptr own Int * Int) * ThreadId) : Int =
  let (ca, d) = m
  let <e, q> = unpack ca
  let (dv, q1) = q
  let (i0, q2) = q1
  let (i1, q3) = q2
  let (i2, q4) = q3
  let (i3, q5) = q4
  let (i4, q6) = q5
  let (cell, tps) = q6
  let v = load cell
  if v = 33 then
    let b0 = cvt U8 i0
    let b1 = cvt U8 i1
    let b2 = cvt U8 i2
    let b3 = cvt U8 i3
    let b4 = cvt U8 i4
    let b5 = cvt U8 v
    let nl = 10
    let b6 = cvt U8 nl
    let s5 = (b5, b6)
    let s4 = (b4, s5)
    let s3 = (b3, s4)
    let s2 = (b2, s3)
    let s1 = (b1, s2)
    let s0 = (b0, s1)
    let u = say(s0)
    if tps = 0 then
      let two = 2
      ret two
    else
      let z = 0
      ret z
  else
    let one = 1
    ret one
