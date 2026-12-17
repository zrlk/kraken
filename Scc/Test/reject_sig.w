-- Rejected: a type outside the fragment in a block's signature: a boxed sum (an arm of more
-- than one word; niche and wide sums are lowered, boxed ones not yet).
def pick(a : Int * Int + Unit) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
