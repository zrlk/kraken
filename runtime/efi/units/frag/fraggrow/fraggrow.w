-- Medium-object fragmentation unit, growing sizes (a buffer that grows, its old copy dropped). Step i (from 0)
-- is at level q = min(7, i / 12); it allocates a short-lived medium buffer of q + 1 groups, then 2000 small
-- cells that die at once, then a long-lived medium buffer of q + 1 groups, held by step i's frame across every
-- later step. A dead short buffer's hole is one level too small for the next level's buffers. Groups are 256 KiB
-- of S; a buffer of n Ints takes its 16-rounded 8 (n + 1) bytes, its run's groups less 1008 bytes. No step
-- bound is reached: the unit ends at the heap abort.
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

-- short(s): one medium buffer of the size class s (0: 1 groups, 1: 2 groups, 2: 3 groups, 3: 4 groups, 4: 5 groups, 5: 6 groups, 6: 7 groups, 7: 8 groups), dropped on return
def short(s : U64) : Int =
  let v0 = cvt U64 0
  let e0 = fcmp eq s v0
  if e0 = 1 then
    let b = newBuf[Int] 32640
    let x = load b[32639]
    ret x
  else
    let v1 = cvt U64 1
    let e1 = fcmp eq s v1
    if e1 = 1 then
    let b = newBuf[Int] 65408
    let x = load b[65407]
    ret x
    else
      let v2 = cvt U64 2
      let e2 = fcmp eq s v2
      if e2 = 1 then
    let b = newBuf[Int] 98176
    let x = load b[98175]
    ret x
      else
        let v3 = cvt U64 3
        let e3 = fcmp eq s v3
        if e3 = 1 then
    let b = newBuf[Int] 130944
    let x = load b[130943]
    ret x
        else
          let v4 = cvt U64 4
          let e4 = fcmp eq s v4
          if e4 = 1 then
    let b = newBuf[Int] 163712
    let x = load b[163711]
    ret x
          else
            let v5 = cvt U64 5
            let e5 = fcmp eq s v5
            if e5 = 1 then
    let b = newBuf[Int] 196480
    let x = load b[196479]
    ret x
            else
              let v6 = cvt U64 6
              let e6 = fcmp eq s v6
              if e6 = 1 then
    let b = newBuf[Int] 229248
    let x = load b[229247]
    ret x
              else
                let b = newBuf[Int] 262016
                let x = load b[262015]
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
    let twelve = cvt U64 12
    let ss = fop div i twelve
    let s = short(ss)
    let cn = cvt U64 2000
    let ca = (cn, s)
    let ch = churn(ca)
    let acc1 = acc + ch
    let i1 = fop add i one
    let a1 = (i1, acc1)
    let sl = ss
    let v0 = cvt U64 0
    let e0 = fcmp eq sl v0
    if e0 = 1 then
      let b = newBuf[Int] 32640
      let r = step(a1)
      let x = load b[32639]
      let t = r + x
      ret t
    else
      let v1 = cvt U64 1
      let e1 = fcmp eq sl v1
      if e1 = 1 then
      let b = newBuf[Int] 65408
      let r = step(a1)
      let x = load b[65407]
      let t = r + x
      ret t
      else
        let v2 = cvt U64 2
        let e2 = fcmp eq sl v2
        if e2 = 1 then
      let b = newBuf[Int] 98176
      let r = step(a1)
      let x = load b[98175]
      let t = r + x
      ret t
        else
          let v3 = cvt U64 3
          let e3 = fcmp eq sl v3
          if e3 = 1 then
      let b = newBuf[Int] 130944
      let r = step(a1)
      let x = load b[130943]
      let t = r + x
      ret t
          else
            let v4 = cvt U64 4
            let e4 = fcmp eq sl v4
            if e4 = 1 then
      let b = newBuf[Int] 163712
      let r = step(a1)
      let x = load b[163711]
      let t = r + x
      ret t
            else
              let v5 = cvt U64 5
              let e5 = fcmp eq sl v5
              if e5 = 1 then
      let b = newBuf[Int] 196480
      let r = step(a1)
      let x = load b[196479]
      let t = r + x
      ret t
              else
                let v6 = cvt U64 6
                let e6 = fcmp eq sl v6
                if e6 = 1 then
      let b = newBuf[Int] 229248
      let r = step(a1)
      let x = load b[229247]
      let t = r + x
      ret t
                else
                  let b = newBuf[Int] 262016
                  let r = step(a1)
                  let x = load b[262015]
                  let t = r + x
                  ret t

def main(u : Unit) : Int =
  let i = cvt U64 0
  let z = zero[Int]
  let a = (i, z)
  tail step(a)
