-- Device memory (`--host raw`, x86-64): one U32 cell created by `devNew` (kernel routine slot 14,
-- `scc_rt_devmem_create(h, 8, 8)`), `ifnull` on the result (null: 2), a 32-bit store and a 32-bit
-- load through a cell register (`movl`), and the value back (0 when it reads what it wrote).
def mk{d}(h : Dev[d]) : Int =
  let q = devNew[U32] h
  ifnull q then
    ret 2
  else p =>
    let v = cvt U32 7
    let s = store p v
    let w = load p
    let x = toInt w
    if x = 7 then
      ret 0
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
