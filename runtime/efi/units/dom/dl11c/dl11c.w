-- dl11c: a dead pair copied from cell to cell, under NE_STEP=rc (the step driver, runtime/efi/stub/ne_step_x64.cc).
-- main makes a child domain D and spawns into it the one actor `act` (actor 1), then allocates ordinary garbage (the
-- collections the script needs: 64 rounds of 200000 objects; Node objects only, no cell) and exits 0. A spawn's
-- words carry no reference (T-4), so the cells the row's roles share are the actor's own, and the actor plays T's
-- role, then its second and third turns.
-- An actor's gate is its call of dom_isdeadp: the driver parks it there until the row's step releases it.
-- act: its own child domain E, a node built into E, the pair stored into its cell X; its cell Z (null).
--   gate 1: the driver registers X (non-null) and Z (null).
--   T: loads X, kills E, makes its cell W (null); gate 2, holding the pair; stores it into Z and drops it; gate 3
--   (the driver registers Z, non-null, and W, null).
--   second turn: loads Z, stores the copy into W; gate 4.
--   third turn: loads W; gate 5, holding it; then reads it back.
-- Exit status (main's): 0 after the garbage; 5 dom_new_here failed for D; 7 the spawn returned `else`.
type Node = Int * Int
type Dom = Void * Int
type DN = Void * (Int * Ptr pub Node)
type DCell = (Void * Void) * (Int * Ptr pub Node)

def dom_new_here(a : Int * Int) : Unit + Dom =
  tail dom_new_here(a)

def dom_build_mk(a : Dom * Int) : DN =
  tail dom_build_mk(a)

def dom_isnullp(x : DN) : Int =
  tail dom_isnullp(x)

def dom_isdeadp(x : DN) : Int =
  tail dom_isdeadp(x)

def dom_kill(h : Dom) : Unit =
  tail dom_kill(h)

def dom_cell_new(x : Unit) : Ptr own DCell =
  tail dom_cell_new(x)

def dom_cell_load(x : Ptr pub DCell) : DN =
  tail dom_cell_load(x)

def dom_cell_store(x : Ptr pub DCell * DN) : Unit =
  tail dom_cell_store(x)

def dom_spawn_act(a : Dom * Int) : Int =
  tail dom_spawn_act(a)

-- The node dom_build_mk builds into E.
def mk(i : Int) : Ptr pub Node =
  let v = (i, i)
  let o = new[Node] v
  let q = publish o
  ret q

def cell(u : Unit) : Ptr pub DCell =
  let c0 = dom_cell_new(u)
  let c = publish c0
  ret c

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

-- Rounds i .. e-1 of garbage.
def rounds(a : Int * Int) : Int =
  let (i, e) = a
  if i = e then
    ret 0
  else
    let z = 0
    let k = 200000
    let zk = (z, k)
    let g = churn(zk)
    let i1 = i + 1
    let a2 = (i1, e)
    tail rounds(a2)

def actE(hE : Dom) : Int =
  let u = ()
  let cx = cell(u)
  let cz = cell(u)
  let ce = cell(u)
  let nul = dom_cell_load(ce)
  let r = 7
  let hr = (hE, r)
  let d0 = dom_build_mk(hr)
  let xd = (cx, d0)
  let s0 = dom_cell_store(xd)
  let g1 = dom_isdeadp(nul)
  let d = dom_cell_load(cx)
  let k = dom_kill(hE)
  let cw = cell(u)
  let g2 = dom_isdeadp(d)
  let zd = (cz, d)
  let s1 = dom_cell_store(zd)
  let g3 = dom_isdeadp(nul)
  let v = dom_cell_load(cz)
  let wv = (cw, v)
  let s2 = dom_cell_store(wv)
  let g4 = dom_isdeadp(nul)
  let v2 = dom_cell_load(cw)
  let g5 = dom_isdeadp(v2)
  let n = dom_isnullp(v2)
  ret n

-- The actor; 4 dom_new_here failed for E.
def act(i : Int) : Int =
  let s = 1
  let b = 262144
  let sb = (s, b)
  let re = dom_new_here(sb)
  case re of
  | inl x => let e = 4
    ret e
  | inr hE => tail actE(hE)

def withD(hD : Dom) : Int =
  let i = 1
  let s1 = (hD, i)
  let r1 = dom_spawn_act(s1)
  if r1 = 1 then
    ret 7
  else
    let z = 0
    let n = 64
    let zn = (z, n)
    let g = rounds(zn)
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
