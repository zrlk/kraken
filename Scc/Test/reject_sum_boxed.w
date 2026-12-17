-- Rejected (for now): a boxed sum, one of whose arms is wider than one word
-- (`(Int * Int) + Unit`): its lowering (an allocated, born-frozen block) is not there yet.
def f(s : (Int * Int) + Unit) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
