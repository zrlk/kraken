-- Rejected: `cas` on a protocol word (a `Word` field of a pub cell), which WeakCore's checker
-- admits. Protocol words are outside the fragment: the frontend's type check (`tyBad`)
-- refuses the signature.
def f{r}(m : Ptr pub (Word[r, Mutex] * Ptr[r] Int)) : Unit =
  let w = fld 0 m
  cas acq w 0 -> 1 as t then
    let u = store rel w 0 with t
    ret ()
  else
    ret ()

def main(u : Unit) : Int =
  ret 0
