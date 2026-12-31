-- frameonly: a domain unit whose one domain pointer is held only in a frame. main makes a child domain B of its
-- own (dom_new_here), then allocates PRE ordinary objects (garbage), so that the block the cells were placed in
-- retires; builds one node into B (dom_build_mk) and keeps its domain pointer only in hold's frame (it is stored
-- into no cell), while LONG ordinary objects are allocated (garbage; the marker flips meanwhile and the node's
-- block retires with the node its only live object); then reads the pointer back (dom_isnullp, dom_isdeadp).
-- Exit status: 0 the pointer is live and not null at the end; 2 it reads null; 3 it reads dead; 5 dom_new_here
-- failed; 6 the build returned null.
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

-- The node's pointer d lives only in this frame (the frame pair) across the churn.
def hold(h : Dom) : Int =
  let r = 7
  let hr = (h, r)
  let d = dom_build_mk(hr)
  let n = dom_isnullp(d)
  if n = 1 then
    ret 6
  else
    let z = 0
    let k = 200000
    let zk = (z, k)
    let g = churn(zk)
    let n2 = dom_isnullp(d)
    if n2 = 1 then
      ret 2
    else
      let x = dom_isdeadp(d)
      if x = 1 then
        ret 3
      else
        ret 0

def go(u : Unit) : Int =
  let s = 1
  let b = 1048576
  let sb = (s, b)
  let ra = dom_new_here(sb)
  case ra of
  | inl x => let e = 5
    ret e
  | inr hB => let z = 0
    let k = 16384
    let zk = (z, k)
    let g = churn(zk)
    tail hold(hB)

def main(u : Unit) : Int =
  tail go(u)
