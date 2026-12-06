-- Interface of Bad.u: keep, and succ with an argument type that differs from
-- Bad.u's (a pair, not an Int).  Nothing checks the two against each other.

def succ(x : Int * Int) : Int
def keep(x : Int) : Int
