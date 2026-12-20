-- A window walk at a run-time register offset under QEMU (untrusted test program, `scc --host raw
-- --start fnpkg` only; Scc/Test/devpage/board_walk_qemu.sh builds and runs it with tools/rtldev as
-- the RTL8168). The unit gets the function as a window package and its one line (start version 5,
-- built with RAW_UNIT_LINES=1; a window start is a binding start, and `main` leaves the line
-- unbound) and:
--   * reads the vendor ID from the configuration window (10ECh) and takes the register offset from
--     it at run time: vendor and 0Ch = 0Ch, MAR4 of the register BAR (BAR 2, piece 0);
--   * splits the BAR window at that offset plus 2 (0Eh) with alignment 2^2: the split is refused,
--     so it splits at 0, and the head's length must differ from the offset asked for;
--   * splits the tail, the whole window again, at 0Ch, checks that the head's length is 0Ch and
--     that the tail holds at least 4 bytes, splits 4 bytes off it and carves them as a read-write
--     32-bit register;
--   * writes 5A5AA5A5h through that register and reads it back.
-- rtldev (--strict) logs the write at offset 0Ch; the runner checks it there.
--
-- Result (the exit status): 0 all as above; 3 the configuration read failed; 6 the misaligned
-- split was not refused; 4 the aligned split was refused; 5 the tail is shorter than 4 bytes; 2 the
-- value read back differs; 7 the BAR window is empty.

device def devMain(u : Unit * ThreadId) : Unit =
  ret ()

-- The walk on a read-write window of alignment 2 at the run-time offset `o64`: 0 if the register
-- there holds what was written, else the result code above.
def walk{d}(a : Dev[d] * ((exists a. Win[d, a, align 2, rw, 64] * Int[a]) * U64)) : Int =
  let (dv, rest) = a
  let (pw, o64) = rest
  let <n, w0> = unpack pw
  let oi = toInt o64
  let q0 = (w0, o64)
  let r1 = winSplitD[d, n, 2, rw, 64, 2] q0
  let <s, r1b> = unpack r1
  let <r, pr> = unpack r1b
  let (hd, tl) = pr
  let (hw, hn) = hd
  let (tw, tn) = tl
  if hn = oi then
    iflt 3 < tn as z then
      if z = 3 then
        let q2 = (tw, 4)
        let sp = winSplit[d, 4, z_d, 2, rw, 64] q2
        let (w4, rest2) = sp
        let reg = winReg[d, 4, 2, rw, 64, 32, rw] w4
        let v = cvt U32 1515890085
        let c = (reg, v)
        let cw = (dv, c)
        let reg2 = mmioWriteD[d, 32, rw, plain] cw
        let g = (dv, reg2)
        let h = mmioReadD[d, 32, rw, plain] g
        let (reg3, x) = h
        let xi = toInt x
        if xi = 1515890085 then
          let ok = 0
          ret ok
        else
          let two = 2
          ret two
      else
        let five = 5
        ret five
    else
      let five2 = 5
      ret five2
  else
    let four = 4
    ret four

def setup(a : Unit * (exists a. Dev[a] * (((exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64)) * (exists b. Win[a, b, align 12, ro, 32] * Int[b])))) : Int * Unit =
  let (l, p) = a
  let <i, x> = unpack p
  let (h, rest) = x
  let (pcs, cfg) = rest
  let (p0, r0) = pcs
  let (p1, r1) = r0
  let (p2, r2) = r1
  let (p3, r3) = r2
  let (p4, r4) = r3
  let (p5, r5) = r4
  let (p6, r6) = r5
  let <cn, cy> = unpack cfg
  let (cw, cl) = cy
  let cq1 = (cw, cl)
  let o0 = cvt U64 0
  let cq = (cq1, o0)
  let cr = winReadAtD[i, cn, 12, ro, 32, 32, ro, plain] cq
  let (cwb, cfv) = cr
  let (cf, vid) = cfv
  let u = ()
  if cf = 0 then
    let three = 3
    let res3 = (three, u)
    ret res3
  else
    let vi = toInt vid
    let off = bits and vi 12
    let <bn, by> = unpack p6
    let (bwl, boff) = by
    let (bw, bl) = bwl
    iflt 15 < bl as bz then
      let mis = off + 2
      let mis64 = cvt U64 mis
      let bq1 = (bw, bl)
      let bq = (bq1, mis64)
      let m1 = winSplitD[i, bn, 3, rw, 64, 2] bq
      let <ms, m1b> = unpack m1
      let <mr, mpr> = unpack m1b
      let (mhd, mtl) = mpr
      let (mhw, mhn) = mhd
      if mhn = mis then
        let six = 6
        let res6 = (six, u)
        ret res6
      else
        let tp = pack mtl at mr : exists a. Win[i, a, align 2, rw, 64] * Int[a]
        let off64 = cvt U64 off
        let wq = (tp, off64)
        let wa = (h, wq)
        let rc = walk{i}(wa)
        let res = (rc, u)
        ret res
    else
      let seven = 7
      let res7 = (seven, u)
      ret res7

def main(m : Int * (ThreadId * (exists l. (exists r. Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E) * (Ptr pub ThreadId * Line[l])))) * Line[l]))) : Int =
  let (rc, dl) = m
  ret rc
