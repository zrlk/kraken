-- A device start whose setup result is passed by reference (scc --start rtl8168): `setup`
-- returns 8 words, more than a call's 6 result registers, so it stores them into the unit's
-- `.bss` block scc_start_res and returns nothing; scc_rt_main loads the package's 7 words from
-- there, zeroes the block and calls `main` by value (Scc/Lower/Raw.lean, `lowerBoard`;
-- Scc/Lower/Runtime.lean, `boardMainF`). The package holds a heap reference (a trace word):
-- `setup` allocates a cell holding 42 and `main` returns 0 if it reads 42 back through the
-- package and the rate is non-zero, else 1 or 2.
device def nic(x : Int) : Unit =
  ret ()

def setup(a : exists d. Dev[d] * Blk[d, 6, 32, rw] * Blk[d, 2, 32, rw] * Blk[d, 2, 8, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, ro] * Blk[d, 2, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 16, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Int) : (exists e. Dev[e] * Blk[e, 2, 8, rw] * Blk[e, 2, 16, rw] * Reg[e, 8, ro] * Reg[e, 32, rw] * Int * Ptr own Int) * Int =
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
  let k = 42
  let fortytwo = zi + k
  let cell = new[Int] fortytwo
  let t5 = (tps, cell)
  let t4 = (misc, t5)
  let t3 = (phy, t4)
  let t2 = (intr, t3)
  let t1 = (cc, t2)
  let ca0 = (dv, t1)
  let ca = pack ca0 at d : exists e. Dev[e] * Blk[e, 2, 8, rw] * Blk[e, 2, 16, rw] * Reg[e, 8, ro] * Reg[e, 32, rw] * Int * Ptr own Int
  let z = 0
  let r = (ca, z)
  ret r

def main(m : (exists e. Dev[e] * Blk[e, 2, 8, rw] * Blk[e, 2, 16, rw] * Reg[e, 8, ro] * Reg[e, 32, rw] * Int * Ptr own Int) * ThreadId) : Int =
  let (ca, d) = m
  let <e, q> = unpack ca
  let (dv, q1) = q
  let (cc, q2) = q1
  let (intr, q3) = q2
  let (phy, q4) = q3
  let (misc, q5) = q4
  let (tps, cell) = q5
  let v = load cell
  if v = 42 then
    if tps = 0 then
      let two = 2
      ret two
    else
      let z = 0
      ret z
  else
    let one = 1
    ret one
