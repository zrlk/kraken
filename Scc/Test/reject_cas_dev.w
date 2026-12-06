-- Rejected: `cas` on a device memory cell (`Ptr dev U32`). WeakCore's checker refuses it
-- (`casCellTy`: not a pub or region cell).
def f(p : Ptr dev U32) : Int =
  let z = cvt U32 0
  let one = cvt U32 1
  cas p z -> one as t then
    ret 0
  else
    ret 1

def main(u : Unit) : Int =
  ret 0
