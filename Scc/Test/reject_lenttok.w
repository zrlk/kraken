-- Rejected: a lent buffer's token (`Lent[d, c, k]`) in a pub cell. A token is a value (frames,
-- arguments, results) and may sit in an own cell; any other cell is refused.
def f{d}(p : Ptr pub Lent[d, U64, 4]) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
