-- Rejected: `casp` (the two-word compare-and-swap) stays outside the fragment. WeakCore
-- admits it only on a protocol pair, which needs a region (refused), so the checker
-- refuses a `casp` on a plain pair cell first.
def f(c : Ptr pub (Int * Int)) : Int =
  casp c (0, 0) -> (1, 1) as t then ret 0 else ret 1

def main(u : Unit) : Int =
  ret 0
