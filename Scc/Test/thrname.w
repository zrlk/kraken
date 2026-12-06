-- Two spawned blocks, neither named `worker`: one thread trampoline each
-- (`scc_rt_thr_aworker`, `scc_rt_thr__4Ring_worker`, the second a qualified
-- name as a module's block gets).  Their tables are computed per program,
-- like the user functions' (`Scc.Cert.Maps.constRoutine`).  Each thread
-- writes its payload, sets its flag with a release store and unparks main;
-- main waits for each flag in turn.  Exit status: 40 + 2 = 42.
def aworker(a : (Ptr pub Int * Ptr pub Int) * ThreadId) : Unit =
  let (cells, me) = a
  let (d, f) = cells
  let s1 = store d 40
  let s2 = store rel f 1
  let w = unpark me
  ret ()

def _4Ring_worker(a : (Ptr pub Int * Ptr pub Int) * ThreadId) : Unit =
  let (cells, me) = a
  let (d, f) = cells
  let s1 = store d 2
  let s2 = store rel f 1
  let w = unpark me
  ret ()

def wait(a : Ptr pub Int * Ptr pub Int) : Int =
  let (d, f) = a
  let x = load acq f
  if x = 1 then
    let v = load d
    ret v
  else
    let p = park ()
    tail wait(a)

def main(me : ThreadId) : Int =
  let z = zero[Int]
  let d0 = new[Int] z
  let d1 = publish d0
  let f0 = new[Int] z
  let f1 = publish f0
  let e0 = new[Int] z
  let d2 = publish e0
  let g0 = new[Int] z
  let f2 = publish g0
  let c1 = (d1, f1)
  let c2 = (d2, f2)
  let a1 = (c1, me)
  let a2 = (c2, me)
  let t1 = spawn{aworker}(a1)
  let t2 = spawn{_4Ring_worker}(a2)
  let v1 = wait(c1)
  let v2 = wait(c2)
  let s = v1 + v2
  ret s
