-- Rejected (WeakCore's checker): map in a restricted function.
restricted[fuel 64, stack 8] def f{d}(a : Dev[d] * Ptr dev U32) : U64 =
  let r = devMap[d, U32] a
  ret r

def main(u : Unit) : Int =
  ret 0
