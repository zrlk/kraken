-- Register roots through save slots (scc-be-x64 --be-level 5): `outer` keeps the
-- references x and y in callee-saved registers across its calls of `mid`; `mid`
-- keeps its own reference in a callee-saved register across its allocations, so its
-- prologue saves outer's registers, and a collection inside `mid` finds outer's x and
-- y in mid's save slots (the walk's register map). Every reference is live across
-- each allocation. Exit status: the sum (mod 256) (scc's binary gives the reference).
def mid(a : Int * Int) : Int =
  let (k, j) = a
  let s = k + j
  let t = s + 3
  let w0 = new[Int] t
  let w = publish w0
  let u0 = new[Int] s
  let u = publish u0
  let v1 = load w
  let v2 = load u
  let r0 = v1 + v2
  let r = r0 + k
  ret r

def outer(n : Int) : Int =
  let a1 = n + 1
  let a2 = n + 2
  let a3 = n + 3
  let x0 = new[Int] a1
  let x = publish x0
  let y0 = new[Int] a2
  let y = publish y0
  let p = (a1, a2)
  let r1 = mid(p)
  let q = (a3, r1)
  let r2 = mid(q)
  let vx = load x
  let vy = load y
  let s0 = r1 + r2
  let s1 = s0 + vx
  let s2 = s1 + vy
  let s3 = s2 + a3
  ret s3

def loop(a : U64 * Int) : Int =
  let (i, acc) = a
  let z = cvt U64 0
  let c = fcmp eq i z
  if c = 1 then
    ret acc
  else
    let iv = toInt i
    let v = outer(iv)
    let acc1 = acc + v
    let one = cvt U64 1
    let i1 = fop sub i one
    let b = (i1, acc1)
    let r = loop(b)
    ret r

def main(u : Unit) : Int =
  let n = cvt U64 300
  let a = (n, 0)
  let r = loop(a)
  ret r
