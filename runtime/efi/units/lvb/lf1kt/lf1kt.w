-- livefrac lf1kt: a fixed live set of 85 medium buffers of 32 groups each (712946000 bytes of heap budget,
-- 0.664 (2/3 is 682.67 MiB) of HEAP_MB 1024), allocated first and held by hold's frames until the unit exits, then steady churn above
-- it: 4096 rounds, each a short-lived buffer of 4 groups (dropped on return) and 200 small Int cells that die at once.
-- A buffer of n Ints takes its 16-rounded 8 (n + 1) bytes, its run of groups less 1008 bytes (256 KiB groups).
-- Exit status: 4096 x 20100 (each round's cells hold c, c - 1, ..., 1, loaded back) + 85 (one per held buffer;
-- every buffer element is zero) = 82329685 = 0x4e84055.
-- cells(k, acc): k small cells, each allocated, written with k, loaded back and dropped; acc + k + ... + 1
def cells(a : U64 * Int) : Int =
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
    let v = load c0
    let acc1 = acc + v
    let one = cvt U64 1
    let k1 = fop sub k one
    let a1 = (k1, acc1)
    tail cells(a1)

-- churn(r, acc): r rounds of a short-lived 4-group buffer and 200 cells
def churn(a : U64 * Int) : Int =
  let (r, acc) = a
  let z0 = cvt U64 0
  let c = fcmp eq r z0
  if c = 1 then
    ret acc
  else
    let b = newBuf[Int] 130944
    let x = load b[130943]
    let cn = cvt U64 200
    let ca = (cn, x)
    let s = cells(ca)
    let acc1 = acc + s
    let one = cvt U64 1
    let r1 = fop sub r one
    let a1 = (r1, acc1)
    tail churn(a1)

-- hold(k): k live buffers, one per frame, each held across the rest; then the churn; + 1 per buffer
def hold(k : U64) : Int =
  let z0 = cvt U64 0
  let c = fcmp eq k z0
  if c = 1 then
    let rn = cvt U64 4096
    let z = zero[Int]
    let ra = (rn, z)
    let s = churn(ra)
    ret s
  else
    let b = newBuf[Int] 1048448
    let one = cvt U64 1
    let k1 = fop sub k one
    let r = hold(k1)
    let x = load b[1048447]
    let t0 = r + x
    let t = t0 + 1
    ret t

def main(u : Unit) : Int =
  let k = cvt U64 85
  tail hold(k)
