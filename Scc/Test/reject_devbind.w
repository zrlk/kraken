-- Rejected: a binding whose type holds a device handle in a memory cell (`new` of a register).
def keep{d}(r : Reg[d, 32, ro]) : Int =
  let p = new[Reg[d, 32, ro]] r
  ret 0

def main(u : Unit) : Int =
  ret 0
