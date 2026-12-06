-- Device memory (`--host raw`, x86-64): one record cell {U8, U16, U32, U64} (16 bytes, cells at
-- 0, 2, 4, 8; `Lower.Device.cellLayout`) created by `devNew` (`scc_rt_devmem_create(h, 16, 8)`),
-- `ifnull` on the result (null: 2); each field written and read back at its exact width
-- (`movb`/`movw`/`movl`/`movq`) through `fld` chains, then the whole record loaded at once.
def mk{d}(h : Dev[d]) : Int =
  let q = devNew[U8 * (U16 * (U32 * U64))] h
  ifnull q then
    ret 2
  else p =>
    let f0 = fld 0 p
    let r1 = fld 1 p
    let f1 = fld 0 r1
    let r2 = fld 1 r1
    let f2 = fld 0 r2
    let f3 = fld 1 r2
    let v0 = cvt U8 165
    let v1 = cvt U16 48879
    let v2 = cvt U32 3735928559
    let v3 = cvt U64 81985529216486895
    let s0 = store f0 v0
    let s1 = store f1 v1
    let s2 = store rel f2 v2
    let s3 = store f3 v3
    let w0 = load f0
    let w1 = load f1
    let w2 = load acq f2
    let w3 = load f3
    let all = load p
    let x0 = toInt w0
    let x1 = toInt w1
    let x2 = toInt w2
    let x3 = toInt w3
    if x0 = 165 then
      if x1 = 48879 then
        if x2 = 3735928559 then
          if x3 = 81985529216486895 then
            ret 0
          else
            ret 1
        else
          ret 1
      else
        ret 1
    else
      ret 1

def main(u : Unit) : Int =
  ret 0
