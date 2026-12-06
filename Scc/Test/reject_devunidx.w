-- Rejected: an unindexed device register type; scc admits only the device-indexed
-- `Reg[d, w, acc]`, `Blk[d, n, w, acc]` and `Dev[d]`.
def peek(r : Reg[32, ro]) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
