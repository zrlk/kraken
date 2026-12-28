-- Medium-object fragmentation control: fragmix's shape with every medium buffer one group (short and long),
-- so every hole a dead buffer leaves fits every later buffer. No step bound is reached: the unit ends at the
-- heap abort.
-- churn(k, acc): k small cells (one Int each), each allocated, written and dropped
def churn(a : U64 * Int) : Int =
  let (k, acc) = a
  let z0 = cvt U64 0
  let c = fcmp eq k z0
  if c = 1 then
    ret acc
  else
    let z = zero[Int]
    let c0 = new[Int] z
    let kv = toInt k
    let s0 = store c0 kv
    let one = cvt U64 1
    let k1 = fop sub k one
    let a1 = (k1, acc)
    tail churn(a1)

-- short(s): one medium buffer of the size class s (0: 1 groups), dropped on return
def short(s : U64) : Int =
  let b = newBuf[Int] 32640
  let x = load b[32639]
  ret x

def step(a : U64 * Int) : Int =
  let (i, acc) = a
  let z0 = cvt U64 0
  let one = cvt U64 1
  let stop = cvt U64 100000
  let c = fcmp eq i stop
  if c = 1 then
    ret acc
  else
    let ss = z0
    let s = short(ss)
    let cn = cvt U64 2000
    let ca = (cn, s)
    let ch = churn(ca)
    let acc1 = acc + ch
    let i1 = fop add i one
    let a1 = (i1, acc1)
    let sl = z0
    let b = newBuf[Int] 32640
    let r = step(a1)
    let x = load b[32639]
    let t = r + x
    ret t

def main(u : Unit) : Int =
  let i = cvt U64 0
  let z = zero[Int]
  let a = (i, z)
  tail step(a)
