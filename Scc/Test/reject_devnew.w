-- Rejected on --host linux: device memory creation (`devNew`), with its result type `Ptr? dev τ`,
-- is lowered for --host raw only (a Linux process has no device memory; `Scc.Lower.DevMem`).
def mk{d}(h : Dev[d]) : Int =
  let q = devNew[U32] h
  ret 0

def main(u : Unit) : Int =
  ret 0
