-- An index-parameter spawn (`spawnI`): handoff.w's message passing, with the
-- payload carried at its singleton type.  `worker` takes an index parameter
-- `n` and the payload as an `Int[n]`; `main` names the index of 42 and spawns
-- `worker` at it.  The worker writes the payload with a plain store, sets the
-- flag with a release store and unparks main; main waits for the flag with an
-- acquire load (parking in between) and reads the payload.  Exit status: the
-- payload, 42.
def worker{n}(a : ((Ptr pub Int * Ptr pub Int) * Int[n]) * ThreadId) : Unit =
  let (cv, me) = a
  let (cells, v) = cv
  let (d, f) = cells
  let s1 = store d v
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
  let d = publish d0
  let f0 = new[Int] z
  let f = publish f0
  let cells = (d, f)
  let k = 42
  let n = nameI k
  let cv = (cells, n)
  let arg = (cv, me)
  let t = spawnI worker{n}(arg) : ((Ptr pub Int * Ptr pub Int) * Int[n]) * ThreadId
  tail wait(cells)
