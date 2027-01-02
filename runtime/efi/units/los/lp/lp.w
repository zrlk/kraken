-- lp: two large objects, 2 MiB and 32 MiB of Ints, each written at its last element and read back.
def main(u : Unit) : Int =
  let a = newBuf[Int] 262143
  let oa = xchg a[262142] 5
  let b = newBuf[Int] 4194303
  let ob = xchg b[4194302] 7
  let xa = load a[262142]
  let xb = load b[4194302]
  let s0 = xa + xb
  let s = s0 + oa
  ret s
