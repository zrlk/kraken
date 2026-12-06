-- Rejected: a literal that does not fit in 64 bits as an operand of the comparison form `iflt`.
def f{n}(a : Int[n]) : Int =
  iflt 18446744073709551616 < a as i then
    ret 1
  else
    ret 0

def main(u : Unit) : Int =
  let k = 3
  let n = nameI k
  let r = f{n}(n)
  ret r
