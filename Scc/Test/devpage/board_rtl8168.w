-- A device start with the carved 18-word RTL8168 package (runtime/efi/stub/start.h, start version
-- 3; scc --start rtl8168): the device handle, 16 register handles and the time-stamp counter's
-- rate. `setup` keeps the device handle, ChipCmd/TxPoll, IntrMask/IntrStatus, PHYstatus and the
-- rate (5 words, with the 1-word device package: 6 result words, a call's limit) and drops the
-- rest; `main` splits its argument and does not use the device thread id `d`.
device def nic(x : Int) : Unit =
  ret ()

def setup(a : exists d. Dev[d] * Blk[d, 6, 32, rw] * Blk[d, 2, 32, rw] * Blk[d, 2, 8, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, ro] * Blk[d, 2, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 16, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Int) : (exists e. Dev[e] * Blk[e, 2, 8, rw] * Blk[e, 2, 16, rw] * Reg[e, 8, ro] * Int) * Int =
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
  let t3 = (phy, tps)
  let t2 = (intr, t3)
  let t1 = (cc, t2)
  let ca0 = (dv, t1)
  let ca = pack ca0 at d : exists e. Dev[e] * Blk[e, 2, 8, rw] * Blk[e, 2, 16, rw] * Reg[e, 8, ro] * Int
  let z = 0
  let r = (ca, z)
  ret r

def main(m : (exists e. Dev[e] * Blk[e, 2, 8, rw] * Blk[e, 2, 16, rw] * Reg[e, 8, ro] * Int) * ThreadId) : Int =
  let (ca, d) = m
  let z = 0
  ret z
