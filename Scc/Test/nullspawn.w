-- A block spawned only inside an `ifnull` branch (the lowering's spawned-block walk follows
-- both branches): handoff.w's flag, the flag cell passed as a `Ptr? pub Int`.  On a non-null
-- reference `go` spawns `worker`, which sets the flag with a release store and unparks main;
-- main waits for the flag with an acquire load (parking in between).  Exit status: 5.
def worker(a : Ptr pub Int * ThreadId) : Unit =
  let (f, me) = a
  let s = store rel f 1
  let w = unpark me
  ret ()

def wait(f : Ptr pub Int) : Int =
  let x = load acq f
  if x = 1 then
    ret 5
  else
    let p = park ()
    tail wait(f)

def go(a : Ptr? pub Int * ThreadId) : Int =
  let (o, me) = a
  ifnull o then
    ret 9
  else f =>
    let arg = (f, me)
    let t = spawn{worker}(arg)
    tail wait(f)

def main(me : ThreadId) : Int =
  let z = zero[Int]
  let f0 = new[Int] z
  let f = publish f0
  let a = (f, me)
  tail go(a)
