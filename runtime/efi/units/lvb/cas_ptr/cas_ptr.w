-- `cas` on a `pub` cell holding a nullable reference (a trace word).  The cell
-- starts `null`; `cas null -> p` succeeds (1); `cas null -> q` fails (2), and
-- the cell still holds `p`, whose cell holds 4 (4).  Under `--gc lvb
-- --lvb-force` the failure takes the heal path (heal is the identity today).
-- Between the two, 200 000 rounds each allocate one short-lived 64-word buffer, so
-- that the driver flips while c, p and q are held across the flips.
-- Exit status: 1 + 2 + 4 = 7.
def set(a : Ptr pub (Ptr? pub Int) * Ptr pub Int) : Int =
  let (c, p) = a
  let n = null : Ptr? pub Int
  cas c n -> p as t then
    ret 1
  else
    ret 0

def setAgain(a : Ptr pub (Ptr? pub Int) * Ptr pub Int) : Int =
  let (c, q) = a
  let n = null : Ptr? pub Int
  cas c n -> q as t then
    ret 0
  else
    ret 2

def churn(a : U64 * Int) : Int =
  let (k, x) = a
  let z0 = cvt U64 0
  let d = fcmp eq k z0
  if d = 1 then
    ret x
  else
    let kb = 64
    let b = newBuf[Int] kb
    let one = cvt U64 1
    let k1 = fop sub k one
    let a1 = (k1, x)
    tail churn(a1)

def get(c : Ptr pub (Ptr? pub Int)) : Int =
  let r = load c
  ifnull r then
    ret 0
  else y =>
    let v = load y
    ret v

def main(u : Unit) : Int =
  let z = zero[Int]
  let n = null : Ptr? pub Int
  let o = new[Ptr? pub Int] n
  let c = publish o
  let po = new[Int] z
  let s = store po 4
  let p = publish po
  let qo = new[Int] z
  let q = publish qo
  let a1 = (c, p)
  let r0 = set(a1)
  let m = cvt U64 200000
  let a0 = (m, r0)
  let r1 = churn(a0)
  let a2 = (c, q)
  let r2 = setAgain(a2)
  let r3 = get(c)
  let x = r1 + r2
  let y = x + r3
  ret y
