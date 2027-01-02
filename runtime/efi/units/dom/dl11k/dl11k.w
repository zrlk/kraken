-- dl11k: a domain handle copied from cell to cell, under NE_STEP=rk (the step driver, runtime/efi/stub/ne_step_x64.cc).
-- main makes a child domain D and spawns into it the one actor `act` (actor 1), then allocates ordinary garbage (the
-- collections the script needs: 64 rounds of 200000 objects; Node objects only, no cell) and exits 0. A spawn's
-- words carry no reference (T-4), so the cells the row's roles share are the actor's own, and the actor plays T's
-- role, then its second and third turns.
-- An actor's gate is its call of dom_isdeadp: the driver parks it there until the row's step releases it. Every gate
-- passes the same pair, a node built into the actor's child domain F, so the gate's name is F's.
-- A cell is a `Ptr pub Dom` (new[Dom]); one holding F's handle is the driver's "null" cell.
-- act: its child domains E and F; its cell X holding E's handle (E's only one) and its cell Z holding F's.
--   gate 1: the driver registers X (non-null) and Z (null).
--   T: loads X, overwrites X with F's handle, makes its cell W (F's); gate 2, holding E's handle; stores it into Z
--   and drops it; gate 3 (the driver registers Z, non-null, and W, null).
--   second turn: loads Z, stores the copy into W, overwrites Z with F's handle; gate 4.
--   third turn: loads W; gate 5, holding it; then builds a node into E with it.
-- Exit status (main's): 0 after the garbage; 5 dom_new_here failed for D; 7 the spawn returned `else`.
-- The actor's (not main's): 0 the build into E with the handle read back is a node, 1 it is null; 4 dom_new_here
-- failed for E, 6 for F.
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

def dom_spawn_act(a : Dom * Int) : Int =
  tail dom_spawn_act(a)

-- The node dom_build_mk builds.
def mk(i : Int) : Ptr pub Node =
  let v = (i, i)
  let o = new[Node] v
  let q = publish o
  ret q

def cell(h : Dom) : Ptr pub Dom =
  let o = new[Dom] h
  let c = publish o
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

def actEF(a : Dom * Dom) : Int =
  let (hE, hF) = a
  let r = 7
  let fr = (hF, r)
  let dF = dom_build_mk(fr)
  let cx = cell(hE)
  let cz = cell(hF)
  let g1 = dom_isdeadp(dF)
  let h = load cx
  let s0 = store cx hF
  let cw = cell(hF)
  let g2 = dom_isdeadp(dF)
  let s1 = store cz h
  let g3 = dom_isdeadp(dF)
  let v = load cz
  let s2 = store cw v
  let s3 = store cz hF
  let g4 = dom_isdeadp(dF)
  let v2 = load cw
  let g5 = dom_isdeadp(dF)
  let vr = (v2, r)
  let d = dom_build_mk(vr)
  let n = dom_isnullp(d)
  ret n

def actE(hE : Dom) : Int =
  let s = 1
  let b = 262144
  let sb = (s, b)
  let rf = dom_new_here(sb)
  case rf of
  | inl x => let e = 6
    ret e
  | inr hF => let a = (hE, hF)
    tail actEF(a)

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
