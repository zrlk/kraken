-- `nameI` on a plain `Int`: a value read from memory at run time (as a register read
-- would give it, with no index) gets a fresh index with no fact, sizes a buffer, and,
-- after an `iflt` against it, indexes that buffer.  The cell holds 6; slot 0 is written
-- twice (the second `xchg` returns the first value, 40).  Exit status: 40 + 6 = 46.
def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 6
  let c = publish c0
  let s = load c
  let m = nameI s
  let b = newBuf[Int] m
  let lo = 0
  iflt lo < m as i then
    let o1 = xchg b[i] 40
    let o2 = xchg b[i] 2
    let r = o2 + s
    ret r
  else
    ret 1
