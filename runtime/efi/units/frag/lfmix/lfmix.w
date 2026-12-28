-- Large-object fragmentation unit at occupancy. Each step allocates a short-lived buffer (class i rem n of its phase;
-- groups of 256 KiB, large and small interleaved), then 2000 small cells that die at once,
-- then long-lived pins held by the step frame across every later step. Phases: steps 0-54: eight pins of 2, 2, 4, 4, 6, 8, 12, 14 MiB and classes of 2 MiB-1 GiB; 55-56: five 44 MiB pins; 57-99: one 2 MiB pin; classes of 2 MiB-512 MiB from step 55.
-- A buffer of n Ints takes its 16-rounded 8 (n + 1) bytes, its run of groups less 1008 bytes. After step 99 the
-- unit exits 0 (every load is zero): reaching the exit means every scheduled buffer was placed.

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

-- shorta(s): one short-lived buffer of 0: 4096, 1: 256, 2: 8, 3: 16, 4: 512, 5: 4096, 6: 1024, 7: 32, 8: 64, 9: 128 groups, dropped on return
def shorta(s : U64) : Int =
  let v0 = cvt U64 0
  let e0 = fcmp eq s v0
  if e0 = 1 then
    let b = newBuf[Int] 134217600
    let x = load b[134217599]
    ret x
  else
    let v1 = cvt U64 1
    let e1 = fcmp eq s v1
    if e1 = 1 then
      let b = newBuf[Int] 8388480
      let x = load b[8388479]
      ret x
    else
      let v2 = cvt U64 2
      let e2 = fcmp eq s v2
      if e2 = 1 then
        let b = newBuf[Int] 262016
        let x = load b[262015]
        ret x
      else
        let v3 = cvt U64 3
        let e3 = fcmp eq s v3
        if e3 = 1 then
          let b = newBuf[Int] 524160
          let x = load b[524159]
          ret x
        else
          let v4 = cvt U64 4
          let e4 = fcmp eq s v4
          if e4 = 1 then
            let b = newBuf[Int] 16777088
            let x = load b[16777087]
            ret x
          else
            let v5 = cvt U64 5
            let e5 = fcmp eq s v5
            if e5 = 1 then
              let b = newBuf[Int] 134217600
              let x = load b[134217599]
              ret x
            else
              let v6 = cvt U64 6
              let e6 = fcmp eq s v6
              if e6 = 1 then
                let b = newBuf[Int] 33554304
                let x = load b[33554303]
                ret x
              else
                let v7 = cvt U64 7
                let e7 = fcmp eq s v7
                if e7 = 1 then
                  let b = newBuf[Int] 1048448
                  let x = load b[1048447]
                  ret x
                else
                  let v8 = cvt U64 8
                  let e8 = fcmp eq s v8
                  if e8 = 1 then
                    let b = newBuf[Int] 2097024
                    let x = load b[2097023]
                    ret x
                  else
                    let b = newBuf[Int] 4194176
                    let x = load b[4194175]
                    ret x

-- shortc(s): one short-lived buffer of 0: 2048, 1: 64, 2: 64, 3: 256, 4: 512, 5: 32, 6: 1024, 7: 128, 8: 8, 9: 16 groups, dropped on return
def shortc(s : U64) : Int =
  let v0 = cvt U64 0
  let e0 = fcmp eq s v0
  if e0 = 1 then
    let b = newBuf[Int] 67108736
    let x = load b[67108735]
    ret x
  else
    let v1 = cvt U64 1
    let e1 = fcmp eq s v1
    if e1 = 1 then
      let b = newBuf[Int] 2097024
      let x = load b[2097023]
      ret x
    else
      let v2 = cvt U64 2
      let e2 = fcmp eq s v2
      if e2 = 1 then
        let b = newBuf[Int] 2097024
        let x = load b[2097023]
        ret x
      else
        let v3 = cvt U64 3
        let e3 = fcmp eq s v3
        if e3 = 1 then
          let b = newBuf[Int] 8388480
          let x = load b[8388479]
          ret x
        else
          let v4 = cvt U64 4
          let e4 = fcmp eq s v4
          if e4 = 1 then
            let b = newBuf[Int] 16777088
            let x = load b[16777087]
            ret x
          else
            let v5 = cvt U64 5
            let e5 = fcmp eq s v5
            if e5 = 1 then
              let b = newBuf[Int] 1048448
              let x = load b[1048447]
              ret x
            else
              let v6 = cvt U64 6
              let e6 = fcmp eq s v6
              if e6 = 1 then
                let b = newBuf[Int] 33554304
                let x = load b[33554303]
                ret x
              else
                let v7 = cvt U64 7
                let e7 = fcmp eq s v7
                if e7 = 1 then
                  let b = newBuf[Int] 4194176
                  let x = load b[4194175]
                  ret x
                else
                  let v8 = cvt U64 8
                  let e8 = fcmp eq s v8
                  if e8 = 1 then
                    let b = newBuf[Int] 262016
                    let x = load b[262015]
                    ret x
                  else
                    let b = newBuf[Int] 524160
                    let x = load b[524159]
                    ret x

def step(a : U64 * Int) : Int =
  let (i, acc) = a
  let one = cvt U64 1
  let stop = cvt U64 100
  let c = fcmp eq i stop
  if c = 1 then
    ret acc
  else
    let i1 = fop add i one
    let u0 = cvt U64 55
    let w0 = fcmp lt i u0
    if w0 = 1 then
      let nc = cvt U64 10
      let ss = fop rem i nc
      let s = shorta(ss)
      let cn = cvt U64 2000
      let ca = (cn, s)
      let ch = churn(ca)
      let acc1 = acc + ch
      let a1 = (i1, acc1)
      let p0 = newBuf[Int] 262016
      let p1 = newBuf[Int] 262016
      let p2 = newBuf[Int] 524160
      let p3 = newBuf[Int] 524160
      let p4 = newBuf[Int] 786304
      let p5 = newBuf[Int] 1048448
      let p6 = newBuf[Int] 1572736
      let p7 = newBuf[Int] 1834880
      let r = step(a1)
      let x0 = load p0[262015]
      let t0 = r + x0
      let x1 = load p1[262015]
      let t1 = t0 + x1
      let x2 = load p2[524159]
      let t2 = t1 + x2
      let x3 = load p3[524159]
      let t3 = t2 + x3
      let x4 = load p4[786303]
      let t4 = t3 + x4
      let x5 = load p5[1048447]
      let t5 = t4 + x5
      let x6 = load p6[1572735]
      let t6 = t5 + x6
      let x7 = load p7[1834879]
      let t7 = t6 + x7
      ret t7
    else
      let u1 = cvt U64 57
      let w1 = fcmp lt i u1
      if w1 = 1 then
        let nc = cvt U64 10
        let ss = fop rem i nc
        let s = shortc(ss)
        let cn = cvt U64 2000
        let ca = (cn, s)
        let ch = churn(ca)
        let acc1 = acc + ch
        let a1 = (i1, acc1)
        let p0 = newBuf[Int] 5767040
        let p1 = newBuf[Int] 5767040
        let p2 = newBuf[Int] 5767040
        let p3 = newBuf[Int] 5767040
        let p4 = newBuf[Int] 5767040
        let r = step(a1)
        let x0 = load p0[5767039]
        let t0 = r + x0
        let x1 = load p1[5767039]
        let t1 = t0 + x1
        let x2 = load p2[5767039]
        let t2 = t1 + x2
        let x3 = load p3[5767039]
        let t3 = t2 + x3
        let x4 = load p4[5767039]
        let t4 = t3 + x4
        ret t4
      else
        let nc = cvt U64 10
        let ss = fop rem i nc
        let s = shortc(ss)
        let cn = cvt U64 2000
        let ca = (cn, s)
        let ch = churn(ca)
        let acc1 = acc + ch
        let a1 = (i1, acc1)
        let p0 = newBuf[Int] 262016
        let r = step(a1)
        let x0 = load p0[262015]
        let t0 = r + x0
        ret t0

def main(u : Unit) : Int =
  let i = cvt U64 0
  let z = zero[Int]
  let a = (i, z)
  tail step(a)
