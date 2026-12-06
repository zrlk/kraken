-- Rejected: a nullable reference in a region mode (`Ptr? [r] τ`); own and pub are accepted.
def f{r}(u : Unit) : Int =
  let z = null : Ptr? [r] Int
  ret 0

def main(u : Unit) : Int =
  ret 0
