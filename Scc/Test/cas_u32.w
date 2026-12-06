-- `cas` on a `pub` U32 cell holding 2^32 - 1 (the cell's word is zero-extended).
-- `cas 0 -> 1` fails (1); `cas 2^32-1 -> 1` succeeds (2); the cell then holds 1
-- (4).  Exit status: 1 + 2 + 4 = 7.
def tryZero(c : Ptr pub U32) : Int =
  let z = cvt U32 0
  let one = cvt U32 1
  cas c z -> one as t then
    ret 0
  else
    ret 1

def tryMax(c : Ptr pub U32) : Int =
  let m = cvt U32 4294967295
  let one = cvt U32 1
  cas c m -> one as t then
    ret 2
  else
    ret 0

def check(c : Ptr pub U32) : Int =
  let one = cvt U32 1
  let v = load c
  let e = fcmp eq v one
  if e = 1 then
    ret 4
  else
    ret 0

def main(u : Unit) : Int =
  let m = cvt U32 4294967295
  let o = new[U32] m
  let c = publish o
  let r1 = tryZero(c)
  let r2 = tryMax(c)
  let r3 = check(c)
  let a = r1 + r2
  let b = a + r3
  ret b
