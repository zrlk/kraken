-- spawnenv: a domain pointer whose only copy is in a never-run child's spawn words. main makes two child domains
-- of its own (dom_new_here), D and E; builds one node into E (dom_build_mk) and spawns kid into D with the env
-- (i, dn) (dom_spawn_kid), then drops dn: from there the child's spawn words (its entry's pair) are E's only
-- name. The image holds the child off every queue, never run, across marker generations (GC_DRIVER_TEST=unrun_hold);
-- main allocates LONG ordinary objects (garbage) meanwhile, so the marker flips while the child is held.
-- When the child runs, it reads the pointer back (dom_isnullp, dom_isdeadp) and returns its verdict.
-- Exit status (main's): 0 after the churn; 5 dom_new_here failed for D, 4 for E; 6 the build returned null;
-- 7 the spawn returned `else`.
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

def dom_spawn_kid(a : Dom * (Int * DN)) : Int =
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

-- The child: 0 the pointer is live and not null; 2 it reads null; 3 it reads dead.
def kid(a : Int * DN) : Int =
  let (i, d) = a
  let n = dom_isnullp(d)
  if n = 1 then
    ret 2
  else
    let x = dom_isdeadp(d)
    if x = 1 then
      ret 3
    else
      ret 0

-- dn's only copy goes into the spawn's words; nothing here keeps it after the spawn.
def spawnit(a : Dom * DN) : Int =
  let (hD, dn) = a
  let i = 11
  let env = (i, dn)
  let s = (hD, env)
  let r = dom_spawn_kid(s)
  if r = 1 then
    ret 7
  else
    let z = 0
    let k = 200000
    let zk = (z, k)
    let g = churn(zk)
    ret 0

def withE(a : Dom * Dom) : Int =
  let (hD, hE) = a
  let r = 7
  let hr = (hE, r)
  let dn = dom_build_mk(hr)
  let n = dom_isnullp(dn)
  if n = 1 then
    ret 6
  else
    let p = (hD, dn)
    tail spawnit(p)

def withD(hD : Dom) : Int =
  let s = 1
  let b = 1048576
  let sb = (s, b)
  let rb = dom_new_here(sb)
  case rb of
  | inl x => let e = 4
    ret e
  | inr hE => let p = (hD, hE)
    tail withE(p)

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
