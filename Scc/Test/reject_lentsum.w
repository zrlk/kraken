-- Rejected: a lent buffer's token (`Lent[d, c, k]`) in a sum's arm. A token is admitted in values,
-- but not inside a sum until a layout test of such a sum exists.
def f{d}(t : Lent[d, U64, 4] + Int) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
