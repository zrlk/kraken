-- The device page run test (Scc/Test/DevPage.lean, Scc/Test/devpage/devpage.sh): WeakCore's
-- device-indexed registers on one ordinary page (4096 bytes of .bss, `Scc.Test.DevPage.pageSym`).
--
-- `drv` gets the handles of one device `d` from the board routine (`scc_board_args`,
-- `Scc.Test.DevPage.boardFn`): the device handle,
-- a block of four 64-bit registers (stride 8), an 8-bit and a 16-bit register, and a 32-bit
-- register twice (read-write and read-only, the same address). It splits registers 0 and 2 off
-- the block, writes and reads back each width, spawns `worker` (with `spawnI`, handing it the
-- read-write 32-bit register), which writes that register, and polls the read-only one until
-- the worker's value arrives. It prints "devpage" and returns the number of values read back
-- wrong (the exit status, 0).
--
-- scc's entry point cannot take handles, so the generator replaces `main`'s body by a call of
-- `scc_board_args` and of `drv` (`Scc.Test.DevPage.patchMain`); compiled by scc
-- itself, the program returns 0 without touching a device.

def print{m}(a : ({Loc own Array[m] LanesU8 | ini >= m} * Int[m]) * Int) : Unit =
  ret ()

-- 0 if the two values are equal, else 1.
def miss(a : Int * Int) : Int =
  let (x, y) = a
  if x = y then
    ret 0
  else
    ret 1

-- The worker: one 32-bit write (0x5a5a5a5a) through the register it was handed. Any name would
-- do: every thread trampoline `scc_rt_thr_<f>` has its tables computed per program
-- (`Scc.Cert.MapsRt.constRoutine`).
def worker{d}(a : Dev[d] * Reg[d, 32, rw]) : Unit =
  let (dv, r) = a
  let v = cvt U32 1515870810
  let rv = (r, v)
  let w = (dv, rv)
  let r2 = mmioWriteD[d, 32, rw, plain] w
  ret ()

-- Read the register until it holds the worker's value; 0.
def poll{d}(a : Dev[d] * Reg[d, 32, ro]) : Int =
  let rv = mmioReadD[d, 32, ro, plain] a
  let (r, v) = rv
  let x = toInt v
  if x = 1515870810 then
    ret 0
  else
    tail poll{d}(a)

def drv{d}(a : Dev[d] * Blk[d, 4, 64, rw] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 32, ro] * ThreadId) : Int =
  let (dv, a1) = a
  let (blk, a2) = a1
  let (r8, a3) = a2
  let (r16, a4) = a3
  let (rw32, a5) = a4
  let (ro32, me) = a5
  -- 64-bit registers 0 and 2 of the block: write, then read back
  let s0 = regAtD[0 of Blk[d, 4, 64, rw]] blk
  let (q0, blk1) = s0
  let s2 = regAtD[2 of Blk[d, 4, 64, rw; 0]] blk1
  let (q2, blk2) = s2
  let c0 = cvt U64 1229782938247303441
  let c0r = (q0, c0)
  let c0w = (dv, c0r)
  let q0a = mmioWriteD[d, 64, rw, plain] c0w
  let c2 = cvt U64 2459565876494606882
  let c2r = (q2, c2)
  let c2w = (dv, c2r)
  let q2a = mmioWriteD[d, 64, rw, plain] c2w
  let g0 = (dv, q0a)
  let h0 = mmioReadD[d, 64, rw, plain] g0
  let (q0b, v0) = h0
  let i0 = toInt v0
  let k0 = (i0, 1229782938247303441)
  let m0 = miss(k0)
  let g2 = (dv, q2a)
  let h2 = mmioReadD[d, 64, rw, plain] g2
  let (q2b, v2) = h2
  let i2 = toInt v2
  let k2 = (i2, 2459565876494606882)
  let m2 = miss(k2)
  -- the 16-bit register, then the 8-bit one next to it: exact-width accesses
  let c16 = cvt U16 52719
  let c16r = (r16, c16)
  let c16w = (dv, c16r)
  let r16a = mmioWriteD[d, 16, rw, plain] c16w
  let c8 = cvt U8 171
  let c8r = (r8, c8)
  let c8w = (dv, c8r)
  let r8a = mmioWriteD[d, 8, rw, plain] c8w
  let g16 = (dv, r16a)
  let h16 = mmioReadD[d, 16, rw, plain] g16
  let (r16b, v16) = h16
  let i16 = toInt v16
  let k16 = (i16, 52719)
  let m16 = miss(k16)
  let g8 = (dv, r8a)
  let h8 = mmioReadD[d, 8, rw, plain] g8
  let (r8b, v8) = h8
  let i8 = toInt v8
  let k8 = (i8, 171)
  let m8 = miss(k8)
  -- the worker writes the 32-bit register; poll it through the read-only handle
  let cw = (dv, rw32)
  let t = spawnI worker{d}(cw) : Dev[d] * Reg[d, 32, rw]
  let pr = (dv, ro32)
  let m32 = poll{d}(pr)
  -- "devpage\n"
  let one = 1
  let n1 = nameI one
  let b = newBuf[LanesU8] n1
  let w0 = asLanes U8 749118581223351652
  let o0 = xchg b[0] w0
  let eight = 8
  let sm = (b, n1)
  let sl0 = (sm, eight)
  let sl = pack sl0 at n1 : exists q. ({Loc own Array[q] LanesU8 | ini >= q} * Int[q]) * Int
  let <q, sl1> = unpack sl
  let u = print{q}(sl1)
  let e1 = m0 + m2
  let e2 = e1 + m16
  let e3 = e2 + m8
  let e4 = e3 + m32
  ret e4

def main(me : ThreadId) : Int =
  ret 0
