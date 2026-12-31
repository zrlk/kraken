-- domloop: a long-running domain unit for the DOMAINS marker's rows. main makes two child domains A and B of its
-- own (dom_new_here), and two heap cells cA and cB (DCell objects, dom_cell_new). Each round:
--   * builds a node into B (dom_build_mk) and stores its domain pointer into cB, keeps a copy in the frame, overwrites
--     a third cell cT with the null pointer, allocates CHURN ordinary objects (garbage; the marker flips meanwhile),
--     then reloads cB and checks it equals the frame copy (the frame pair was the only other root during the churn);
--   * before round KILL: does the same for A and cA;
--   * at round KILL: kills A (dom_kill); from then on, reloads cA every round and checks that its domain pointer is
--     dead (dom_isdeadp), never storing to it again.
-- ROUNDS rounds, then exit 0. Exit status: 2 a B pointer read back differs; 3 an A pointer read back differs before
-- the kill; 4 cA's pointer is neither dead nor null after the kill; 7 cA's pointer was null and then not null; 5 a dom_new_here failed; 6 a build returned null.
type Node = Int * Int
type Dom = Void * Int
type DN = Void * (Int * Ptr pub Node)
type DCell = (Void * Void) * (Int * Ptr pub Node)

def dom_new_here(a : Int * Int) : Unit + Dom =
  tail dom_new_here(a)

def dom_kill(h : Dom) : Unit =
  tail dom_kill(h)

def dom_build_mk(a : Dom * Int) : DN =
  tail dom_build_mk(a)

def dom_cell_new(x : Unit) : Ptr own DCell =
  tail dom_cell_new(x)

def dom_cell_load(x : Ptr pub DCell) : DN =
  tail dom_cell_load(x)

def dom_cell_store(x : Ptr pub DCell * DN) : Unit =
  tail dom_cell_store(x)

def dom_isnullp(x : DN) : Int =
  tail dom_isnullp(x)

def dom_isdeadp(x : DN) : Int =
  tail dom_isdeadp(x)

def dom_eq(x : DN * DN) : Int =
  tail dom_eq(x)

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

-- One domain's step: a node built into h, its pointer stored into c and kept here (the frame pair) while cT is
-- nulled and the churn runs; 1 if c reads back the same pointer, 0 if not, 6 if the build failed.
def step(a : (Dom * Ptr pub DCell) * (Ptr pub DCell * Int)) : Int =
  let (hc, tr) = a
  let (h, c) = hc
  let (t, r) = tr
  let hr = (h, r)
  let d = dom_build_mk(hr)
  let n = dom_isnullp(d)
  if n = 1 then
    ret 6
  else
    let cd = (c, d)
    let s = dom_cell_store(cd)
    let u = ()
    let z0 = cell(u)
    let nul = dom_cell_load(z0)
    let tn = (t, nul)
    let s2 = dom_cell_store(tn)
    let z = 0
    let k = 64
    let zk = (z, k)
    let g = churn(zk)
    let v = dom_cell_load(c)
    let vn = dom_isnullp(v)
    let vx = dom_isdeadp(v)
    let w = vn + vx
    if w = 0 then
      let one = 1
      ret one
    else
      let nz = 0
      ret nz

def rounds(a : ((Dom * Dom) * (Ptr pub DCell * Ptr pub DCell)) * (Ptr pub DCell * Int)) : Int =
  let (hcs, tr) = a
  let (hs, cs) = hcs
  let (hA, hB) = hs
  let (cA, cB) = cs
  let (t, r) = tr
  if r = 3000 then
    ret 0
  else
    let bc = (hB, cB)
    let tb = (t, r)
    let ab = (bc, tb)
    let eb = step(ab)
    if eb = 1 then
      tail roundA(a)
    else
      if eb = 6 then
        ret 6
      else
        ret 2

def roundA(a : ((Dom * Dom) * (Ptr pub DCell * Ptr pub DCell)) * (Ptr pub DCell * Int)) : Int =
  let (hcs, tr) = a
  let (hs, cs) = hcs
  let (hA, hB) = hs
  let (cA, cB) = cs
  let (t, r) = tr
  let r1 = r + 1
  let tr1 = (t, r1)
  let a1 = (hcs, tr1)
  if r = 750 then
    let k = dom_kill(hA)
    tail deadA(a1)
  else
    let ac = (hA, cA)
    let ta = (t, r)
    let aa = (ac, ta)
    let ea = step(aa)
    if ea = 1 then
      tail rounds(a1)
    else
      if ea = 6 then
        ret 6
      else
        ret 3

-- After the kill, cA's pointer is first dead (DEAD record) and later null (the marker nulls a dead pair); once null
-- it must stay null. Not null and not dead: exit 4. Null and then not null again: exit 7.
def deadA(a : ((Dom * Dom) * (Ptr pub DCell * Ptr pub DCell)) * (Ptr pub DCell * Int)) : Int =
  let (hcs, tr) = a
  let (hs, cs) = hcs
  let (cA, cB) = cs
  let v = dom_cell_load(cA)
  let n = dom_isnullp(v)
  if n = 1 then
    tail roundsNull(a)
  else
    let x = dom_isdeadp(v)
    if x = 1 then
      tail roundsDead(a)
    else
      ret 4

def nullA(a : ((Dom * Dom) * (Ptr pub DCell * Ptr pub DCell)) * (Ptr pub DCell * Int)) : Int =
  let (hcs, tr) = a
  let (hs, cs) = hcs
  let (cA, cB) = cs
  let v = dom_cell_load(cA)
  let n = dom_isnullp(v)
  if n = 1 then
    tail roundsNull(a)
  else
    ret 7

def roundsDead(a : ((Dom * Dom) * (Ptr pub DCell * Ptr pub DCell)) * (Ptr pub DCell * Int)) : Int =
  let (hcs, tr) = a
  let (hs, cs) = hcs
  let (hA, hB) = hs
  let (cA, cB) = cs
  let (t, r) = tr
  if r = 3000 then
    ret 0
  else
    let bc = (hB, cB)
    let tb = (t, r)
    let ab = (bc, tb)
    let eb = step(ab)
    if eb = 1 then
      let r1 = r + 1
      let tr1 = (t, r1)
      let a1 = (hcs, tr1)
      tail deadA(a1)
    else
      if eb = 6 then
        ret 6
      else
        ret 2

def roundsNull(a : ((Dom * Dom) * (Ptr pub DCell * Ptr pub DCell)) * (Ptr pub DCell * Int)) : Int =
  let (hcs, tr) = a
  let (hs, cs) = hcs
  let (hA, hB) = hs
  let (cA, cB) = cs
  let (t, r) = tr
  if r = 3000 then
    ret 0
  else
    let bc = (hB, cB)
    let tb = (t, r)
    let ab = (bc, tb)
    let eb = step(ab)
    if eb = 1 then
      let r1 = r + 1
      let tr1 = (t, r1)
      let a1 = (hcs, tr1)
      tail nullA(a1)
    else
      if eb = 6 then
        ret 6
      else
        ret 2

def go(u : Unit) : Int =
  let s = 1
  let b = 1048576
  let sb = (s, b)
  let ra = dom_new_here(sb)
  case ra of
  | inl x => let e = 5
    ret e
  | inr hA => let rb = dom_new_here(sb)
    case rb of
    | inl y => let e = 5
      ret e
    | inr hB => let cA = cell(u)
      let cB = cell(u)
      let t = cell(u)
      let hs = (hA, hB)
      let cs = (cA, cB)
      let hcs = (hs, cs)
      let z = 0
      let tr = (t, z)
      let a = (hcs, tr)
      tail rounds(a)

def main(u : Unit) : Int =
  tail go(u)
