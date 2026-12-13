-- Two unit threads that compute without routine calls (the board-length variant of spin2.w, the drive's function
-- test): main spawns a worker, both count down from 1 000 000 000 in a
-- tail loop, the worker then sets a flag with a release store and unparks
-- main, which waits for it (parking in between). Exit status 7.
def spin(i : U64) : U64 =
  let z = cvt U64 0
  let c = fcmp eq i z
  if c = 1 then
    ret i
  else
    let one = cvt U64 1
    let i1 = fop sub i one
    tail spin(i1)

def worker(a : Ptr pub Int * ThreadId) : Unit =
  let (f, me) = a
  let n = cvt U64 1000000000
  let r = spin(n)
  let s = store rel f 1
  let w = unpark me
  ret ()

def wait(f : Ptr pub Int) : Int =
  let x = load acq f
  if x = 1 then
    ret 7
  else
    let p = park ()
    tail wait(f)

def main(me : ThreadId) : Int =
  let z = zero[Int]
  let f0 = new[Int] z
  let f = publish f0
  let arg = (f, me)
  let t = spawn{worker}(arg)
  let n = cvt U64 1000000000
  let r = spin(n)
  tail wait(f)
