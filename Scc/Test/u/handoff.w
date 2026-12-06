-- sce: from Scc/Test/u/handoff.u
def worker(a : (Ptr pub Int * Ptr pub Int) * ThreadId) : Unit =
  let (cells, me) = a
  let (d, f) = cells
  let s1 = store d 42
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
  let «%0» = new[Int] z
  let d = publish «%0»
  let f0 = new[Int] z
  let f = publish f0
  let cells = (d, f)
  let arg = (cells, me)
  let t = spawn worker arg : (Ptr pub Int * Ptr pub Int) * ThreadId
  tail wait(cells)
