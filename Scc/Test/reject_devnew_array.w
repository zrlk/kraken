-- Rejected (WeakCore's checker): device memory holds integer cells and records of them only, so an
-- array cell is refused (`Ty.devMemCellOK`).
def mk{d}(h : Dev[d]) : Int =
  let q = devNew[Array[4] U32] h
  ret 0

def main(u : Unit) : Int =
  ret 0
