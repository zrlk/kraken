-- dl7 with a large buffer: dl7 (dl7/dl7.w) with one change in hold. Right after the node is built into B, hold
-- allocates one ordinary Node L (mk, in its own domain) and a buffer of 262143 references (2 MiB with its header:
-- class 0 of L, the large-object space) whose element 0 is L; it keeps the buffer only in its frame across the
-- churn, and reads element 0 and then L's first word back after the churn before any status is decided, so the
-- buffer stays live through every cycle and the marker scans its words. Each status is dl7's, or 8 if L's word
-- changed. It is the base of dl7b_kp (README.md), whose patch puts a pair in the buffer.
-- Exit status: as dl7: 0 live and not null at the end; 2 null; 3 dead; 5 dom_new_here failed; 6 the build
-- returned null; and 8 L's first word is not the value stored.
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

-- The node's pointer d lives only in this frame (the frame pair) across the churn; so does the buffer.
def hold(h : Dom) : Int =
  let r = 7
  let hr = (h, r)
  let d = dom_build_mk(hr)
  let k = 41
  let l = mk(k)
  let c = 262143
  let bm = nameI c
  let b = newBuf[Ptr pub Node] bm
  let b1 = bufInit b 0 l
  let n = dom_isnullp(d)
  if n = 1 then
    ret 6
  else
    let z = 0
    let m = 200000
    let zm = (z, m)
    let g = churn(zm)
    let e = load b1[0]
    let lv = load acq e
    let (lf, lg) = lv
    if lf = k then
      let n2 = dom_isnullp(d)
      if n2 = 1 then
        ret 2
      else
        let x = dom_isdeadp(d)
        if x = 1 then
          ret 3
        else
          ret 0
    else
      ret 8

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
