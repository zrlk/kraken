-- Reference words among the stack parameters, live and dead, for the root
-- maps at the prologue (Scc/Test/ParamRoots*Test.lean, plantcheck.py).
-- `sp` takes six locatives and a counter (thirteen words): x64 passes words
-- 6-12 (l3, l4, l5, n) on the stack, AArch64 words 8-12 (l4, l5, n).  Every
-- locative base is a trace word.  l3 and l4 are read; l5 is dead on entry
-- (never read: the recursive call passes l0 in its place).  `sp` recurses
-- 20000 deep without a tail call, so the 16 KiB initial stack grows while
-- these words are listed at the prologue check.
-- Exit status: (7 + 20000 * 9) mod 256 = 39.
def sp(a : ((Loc pub Int * Loc pub Int) * (Loc pub Int * Loc pub Int)) * ((Loc pub Int * Loc pub Int) * U64)) : Int =
  let (ab, cd) = a
  let (lx, ly) = ab
  let (l0, l1) = lx
  let (l2, l3) = ly
  let (ef, n) = cd
  let (l4, l5) = ef
  let nil = cvt U64 0
  let c = fcmp eq n nil
  if c = 1 then
    let v = load l4
    ret v
  else
    let one = cvt U64 1
    let n1 = fop sub n one
    let ef1 = (l4, l0)
    let cd1 = (ef1, n1)
    let a1 = (ab, cd1)
    let r = sp(a1)
    let v3 = load l3
    let s = r + v3
    ret s

def main(u : Unit) : Int =
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 7
  let p = publish c0
  let v7 = load p
  let v9 = v7 + 2
  let q = (v7, v9)
  let c1 = new[Int * Int] q
  let c = publish c1
  let la = fld 0 c
  let lb = fld 1 c
  let lx = (lb, lb)
  let ly = (lb, lb)
  let ab = (lx, ly)
  let ef = (la, lb)
  let n = cvt U64 20000
  let cd = (ef, n)
  let a = (ab, cd)
  let r = sp(a)
  ret r
