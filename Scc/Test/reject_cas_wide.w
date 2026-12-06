-- Rejected: `cas` on a two-word cell (`Ptr pub (Int * Int)`). WeakCore's checker admits a
-- plain `cas` only on a one-word cell.
def f(p : Ptr pub (Int * Int)) : Int =
  let e = (0, 0)
  let v = (1, 1)
  cas p e -> v as t then
    ret 0
  else
    ret 1

def main(u : Unit) : Int =
  ret 0
