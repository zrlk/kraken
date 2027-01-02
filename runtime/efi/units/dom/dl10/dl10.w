-- dl10: a domain pointer whose only copy is a yielded thread's build_exit results. main makes a child domain D
-- (dom_new_here) and spawns kid into D (dom_spawn_kid); kid makes its own child domain E and builds one node into
-- it (dom_build_mk): at build_exit's return the result registers {E's name, the node} are E's only name (E is in
-- no build chain any more, and nothing has stored the pair yet). Under GC_DRIVER_TEST=yield_hold the image forces
-- a yield at that return and holds kid off every queue, yielded, across marker generations; main allocates LONG
-- ordinary objects (garbage) meanwhile, so the marker flips while kid is held. When kid runs again it reads the
-- pointer back (dom_isnullp, dom_isdeadp) and returns its verdict.
-- Exit status (main's): 0 after the churn; 5 dom_new_here failed for D; 7 the spawn returned `else`.
type Node = Int * Int
type Dom = Void * Int
type DN = Void * (Int * Ptr pub Node)

def dom_new_here(a : Int * Int) : Unit + Dom =
  tail dom_new_here(a)

def dom_build_mk(a : Dom * Int) : DN =
  tail dom_build_mk(a)

def dom_isnullp(x : DN) : Int =
  tail dom_isnullp(x)

def dom_isdeadp(x : DN) : Int =
  tail dom_isdeadp(x)

def dom_spawn_kid(a : Dom * Int) : Int =
  tail dom_spawn_kid(a)

-- The node dom_build_mk builds into E.
def mk(i : Int) : Ptr pub Node =
  let v = (i, i)
  let o = new[Node] v
  let q = publish o
  ret q

-- Ordinary garbage: objects i .. e-1.
def churn(a : Int * Int) : Int =
  let (i, e) = a
  if i = e then
    ret 0
  else
    let v = (i, e)
    let o = new[Node] v
    let i1 = i + 1
    let a2 = (i1, e)
    tail churn(a2)

-- The pointer back: 0 live and not null; 2 null; 3 dead; 6 the build returned null at once.
def check(d : DN) : Int =
  let n = dom_isnullp(d)
  if n = 1 then
    ret 2
  else
    let x = dom_isdeadp(d)
    if x = 1 then
      ret 3
    else
      ret 0

def kidE(hE : Dom) : Int =
  let r = 7
  let hr = (hE, r)
  let dn = dom_build_mk(hr)
  tail check(dn)

-- The child: its own child domain E, then the build; 4 dom_new_here failed for E.
def kid(i : Int) : Int =
  let s = 1
  let b = 262144
  let sb = (s, b)
  let re = dom_new_here(sb)
  case re of
  | inl x => let e = 4
    ret e
  | inr hE => tail kidE(hE)

def withD(hD : Dom) : Int =
  let i = 11
  let s = (hD, i)
  let r = dom_spawn_kid(s)
  if r = 1 then
    ret 7
  else
    let z = 0
    let k = 200000
    let zk = (z, k)
    let g = churn(zk)
    ret 0

def go(u : Unit) : Int =
  let s = 1
  let b = 1048576
  let sb = (s, b)
  let ra = dom_new_here(sb)
  case ra of
  | inl x => let e = 5
    ret e
  | inr hD => tail withD(hD)

def main(u : Unit) : Int =
  tail go(u)
