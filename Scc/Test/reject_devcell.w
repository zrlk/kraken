-- Rejected: a device handle in a memory cell (behind a reference).
def peek{d}(p : Ptr own Reg[d, 32, ro]) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
