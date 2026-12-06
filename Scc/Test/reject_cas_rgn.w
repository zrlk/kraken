-- Rejected: `cas` on a region cell (`Ptr[r] Int`) under a writing capability (`Cap[bor, r]`),
-- which WeakCore's checker admits. Region modes and capabilities are outside the fragment:
-- the frontend's type check (`tyBad`, `modeBad`) refuses the signature.
def f{r}(a : Cap[bor, r] * Ptr[r] Int) : Int =
  let (c, p) = a
  cas p 0 -> 1 as t then
    ret 0
  else
    ret 1

def main(u : Unit) : Int =
  ret 0
