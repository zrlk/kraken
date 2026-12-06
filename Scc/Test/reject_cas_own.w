-- Rejected: `cas` on an own cell. WeakCore's checker admits a plain `cas` only on a pub
-- cell or a region cell under a writing capability (`casCellTy`).
def main(u : Unit) : Int =
  let z = zero[Int]
  let o = new[Int] z
  cas o 0 -> 1 as t then
    ret 0
  else
    ret 1
