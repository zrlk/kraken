-- A binding start (handler binding, one interrupt line at budgets fuel 8, stack 4) on the carved
-- 18-word RTL8168 package (runtime/efi/stub/start.h, start version 4 with line slots; scc --start
-- rtl8168): `setup` as in board_rtl8168.w; `main` receives the package, the device thread id
-- (unused) and one line package (slot, line), and binds the restricted handler `h` to the line
-- with `rebind` (kernel routine slot 17).
device def nic(x : Int * ThreadId) : Unit =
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

restricted[fuel 8, stack 4] def h(e : Ptr pub Int) : Unit =
  ret ()

def main(m : (exists e. Dev[e] * Blk[e, 2, 8, rw] * Blk[e, 2, 16, rw] * Reg[e, 8, ro] * Int) * (ThreadId * (exists l. (exists r. Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E) * (Ptr pub ThreadId * Line[l])))) * Line[l]))) : Int =
  let (ca, dl) = m
  let (d, pk) = dl
  let <l, g> = unpack pk
  let (sp, ln) = g
  let <r, s> = unpack sp
  let z = zero[Int]
  let c0 = new[Int] z
  let e = publish c0
  let f = fnptr h
  let c = (f, e)
  let hp = pack c at [Int] : exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E
  let sg = (s, ln)
  let a2 = (sg, hp)
  let res = rebind{r, l}(a2)
  ret z
