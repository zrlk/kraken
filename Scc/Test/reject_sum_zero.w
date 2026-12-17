-- Rejected (for now): a buffer of a niche sum whose zero word is not 0.  The zero arm of
-- `Ptr pub Int + Unit` is its first payload-free arm, `Unit`, arm 1 (WeakCore's
-- `TermRun.zeroIdx`), so its zero word is 1, while the arena is zero-filled.
def main(u : Unit) : Int =
  let k = 2
  let m = nameI k
  let b = newBuf[Ptr pub Int + Unit] m
  ret 0
