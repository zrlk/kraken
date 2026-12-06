-- Rejected: a device extern called from a plain block is an extern call outside the accepted fragment.
def main(u : Unit) : Int =
  let x = cvt U64 0
  let o = devOut[64] x
  ret 0
