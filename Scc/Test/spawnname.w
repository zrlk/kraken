-- A block whose name ends in `spawn`, called with an index argument, next to the
-- provisional spawn form `spawn{f}(a)`: only the keyword `spawn` directly before `{`
-- is the spawn form (`Scc.Frontend.escapeSpawn`), so `_4Ring_spawn{k}(k)` stays a
-- call of the block `_4Ring_spawn`.  The worker sets a flag with a release store and
-- unparks main, which waits for it.  Exit status: 41 (`_4Ring_spawn`) + 1 (the flag) = 42.
def worker(a : Ptr pub Int * ThreadId) : Unit =
  let (f, me) = a
  let s = store rel f 1
  let w = unpark me
  ret ()

def wait(f : Ptr pub Int) : Int =
  let x = load acq f
  if x = 1 then
    ret x
  else
    let p = park ()
    tail wait(f)

def _4Ring_spawn{n}(a : Int[n]) : Int =
  ret a

def main(me : ThreadId) : Int =
  let z = zero[Int]
  let f0 = new[Int] z
  let f = publish f0
  let fm = (f, me)
  let t = spawn{worker}(fm)
  let v = wait(f)
  let c = 41
  let k = nameI c
  let r = _4Ring_spawn{k}(k)
  let s = r + v
  ret s
