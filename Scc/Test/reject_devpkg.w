-- Rejected: a device handle package in a memory cell (behind a reference). A device handle
-- package as a value (a device start's argument) is accepted (Scc/Test/FrontendTest.lean).
def peek(a : Ptr own (exists d. Dev[d] * Reg[d, 32, ro])) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
