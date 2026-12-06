-- A device start with the carved 9-word virtio-net package: the device
-- handle and eight handles (common configuration blocks, the ISR register, the MAC bytes, the
-- notify registers), 9 words, which the kernel passes in the start block (n_words = 9).
-- `setup` keeps what a poll loop needs (the device handle, the ISR register and the notify
-- registers: 3 words, under the 6 result words of a call) and drops the rest; `main` splits its
-- argument and does not use the device thread id `d` (scc lowers a device start for --host raw
-- only, and refuses a `main` that uses `d`: Scc/Lower/Raw.lean, `Raw.boardMainOK`).
device def nic(x : Int) : Unit =
  ret ()

def setup(a : exists d. Dev[d] * Blk[d, 4, 32, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 8, rw] * Blk[d, 5, 16, rw] * Blk[d, 6, 32, rw] * Reg[d, 8, ro] * Blk[d, 6, 8, ro] * Blk[d, 2, 16, wo, stride 4]) : (exists d. Dev[d] * Reg[d, 8, ro] * Blk[d, 2, 16, wo, stride 4]) * Int =
  let <d, p> = unpack a
  let (dv, p1) = p
  let (feat, p2) = p1
  let (b10, p3) = p2
  let (st, p4) = p3
  let (qr, p5) = p4
  let (qa, p6) = p5
  let (isr, p7) = p6
  let (mac, ntf) = p7
  let h = (isr, ntf)
  let ca0 = (dv, h)
  let ca = pack ca0 at d : exists e. Dev[e] * Reg[e, 8, ro] * Blk[e, 2, 16, wo, stride 4]
  let z = 0
  let r = (ca, z)
  ret r

def main(m : (exists d. Dev[d] * Reg[d, 8, ro] * Blk[d, 2, 16, wo, stride 4]) * ThreadId) : Int =
  let (ca, d) = m
  let z = 0
  ret z
