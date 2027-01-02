-- `current ()` is the thread's own ThreadId: main compares it with the id it was started with (`me`, main's rdi)
-- once at entry and again after 200 000 allocating rounds (so that the driver flips and the id word is recoloured
-- at dispatch), colour-blind as every id compare is. Exit status: 1 (equal at entry) + 2 (equal after the rounds),
-- 3. Under TID_NEG=unwritten (the id word is never written) `current ()` reads 0 and the status is 0.
def spin(k : U64) : Int =
  let z0 = cvt U64 0
  let c = fcmp eq k z0
  if c = 1 then
    ret 0
  else
    let kb = 64
    let b = newBuf[Int] kb
    let one = cvt U64 1
    let k1 = fop sub k one
    tail spin(k1)

def main(me : ThreadId) : Int =
  let t0 = current ()
  let n = cvt U64 200000
  let s = spin(n)
  let t1 = current ()
  if t0 = me then
    if t1 = me then
      ret 3
    else
      ret 1
  else
    if t1 = me then
      ret 2
    else
      ret s
