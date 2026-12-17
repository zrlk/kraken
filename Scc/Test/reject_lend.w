-- Rejected on the Linux host: lending a buffer to a device (`lnNew … else`, `lend`) needs device memory, which only `--host raw` has.
def f{d}(h : Dev[d]) : Int =
  let b = lnNew[d, U64] h 4 else ret 1
  let a = (h, b)
  let p = lend[d, U64, 4] a
  ret 0

def main(u : Unit) : Int =
  ret 0
