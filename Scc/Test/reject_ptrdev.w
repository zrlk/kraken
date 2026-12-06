-- Rejected on --host linux: device memory (`Ptr dev τ`, WeakCore's mode `dev`) is lowered for
-- --host raw only (a Linux process has no device memory; `Scc.Lower.DevMem`).
def peek(p : Ptr dev U32) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
