-- dl8d: dl8 (units/dom/dl8) with E killed while the child is held: main kills E right after the spawn, so from
-- there the never-run child's spawn words (its entry's pair) hold a dead pair, E's only name. main makes child
-- domains D and E (dom_new_here), builds one node into E (dom_build_mk), spawns kid into D with the env (i, dn)
-- (dom_spawn_kid), drops dn and kills E (dom_kill). The image holds the child off every queue, never run, across
-- marker generations (GC_DRIVER_TEST=unrun_hold); main allocates LONG ordinary objects meanwhile, so the marker
-- flips while it is held. When the child runs, it reads the pointer back and returns its verdict (3: dead).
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

def dom_kill(h : Dom) : Unit =
  tail dom_kill(h)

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

-- dn's only copy goes into the spawn's words; nothing here keeps it after the spawn. E is killed at once.
def spawnit(a : Dom * (Dom * DN)) : Int =
  let (hD, ed) = a
  let (hE, dn) = ed
  let i = 11
  let env = (i, dn)
  let s = (hD, env)
  let r = dom_spawn_kid(s)
  if r = 1 then
    ret 7
  else
    let k0 = dom_kill(hE)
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
    let ed = (hE, dn)
    let p = (hD, ed)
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
