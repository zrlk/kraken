-- Restricted functions called from plain code (`Scc.Lower.Restricted`): `main` calls `viaTail`,
-- which tail-calls the restricted `twice`, which calls the restricted `add3` twice. The
-- restricted functions have no stack check; `viaTail`'s prologue checks for the stack the
-- restricted chain needs. Exit status: 36 + 3 + 3 = 42.
restricted[fuel 16, stack 4] def add3(x : Int) : Int =
  let t = 3
  let y = x + t
  ret y

restricted[fuel 64, stack 8] def twice(x : Int) : Int =
  let a = add3(x)
  let b = add3(a)
  ret b

def viaTail(x : Int) : Int =
  tail twice(x)

def main(u : Unit) : Int =
  let z = 36
  let r = viaTail(z)
  ret r
