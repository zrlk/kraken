-- Rejected (WeakCore's checker): `devNew` needs a device handle (`Dev[d]`), not a number.
def mk(h : Int) : Int =
  let q = devNew[U32] h
  ret 0

def main(u : Unit) : Int =
  ret 0
