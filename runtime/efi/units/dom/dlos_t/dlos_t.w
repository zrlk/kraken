-- dlos_t: dlos with mk's test against 821, so a kept cell takes the overflow abort: the verdict's tooth.
-- dlos: a large object under a domain's record. main makes a strict child domain B of its own (dom_new_here,
-- 64 MiB) and builds one node into it (dom_build_mk); inside the build the thread's ACTING is B, so all that mk
-- allocates is charged to B and each heal it takes logs B's record. mk is lr's body: a 2 MiB buffer of 262143
-- references (2 MiB with its header: class 0 of L, charged to B by its 2 MiB pages) gets the only reference to
-- a small cell (820) at element 0; churn allocates 50000 small buffers of 1023 Ints (8 KiB each, about 400 MiB
-- in all), each dropped at once, so the marker flips while the buffer is live in mk's frame; element 0 is read
-- after the churn (a stale L reference, healed under B's record) and then the cell. t = the cell + 65536 x (the
-- sum of each churn buffer's old last element, 0 in a zeroed buffer): 820 when the cell was kept and every
-- buffer read zero. If t is not 820, mk ends the unit with scc's Int addition overflow abort (code 1); an
-- overflow anywhere in this unit means the same (a lost cell's or a dirty buffer's word in t or in the sum).
-- Else mk returns the node, and main reads the domain pointer back.
-- Exit status (main's): 0x334 the node's pointer is not null; 6 it reads null; 5 dom_new_here failed.
type Node = Int * Int
type Dom = Void * Int
type DN = Void * (Int * Ptr pub Node)

def dom_new_here(a : Int * Int) : Unit + Dom =
  tail dom_new_here(a)

def dom_build_mk(a : Dom * Int) : DN =
  tail dom_build_mk(a)

def dom_isnullp(x : DN) : Int =
  tail dom_isnullp(x)

-- Small garbage: r buffers of 1023 Ints, each dropped at once; the sum of their old last elements.
def churn(a : U64 * Int) : Int =
  let (r, acc) = a
  let z0 = cvt U64 0
  let c = fcmp eq r z0
  if c = 1 then
    ret acc
  else
    let g = newBuf[Int] 1023
    let o = xchg g[1022] 1
    let acc0 = acc + o
    let one = cvt U64 1
    let r1 = fop sub r one
    let a1 = (r1, acc0)
    tail churn(a1)

-- The build's callee: lr's body under B; t other than 820 is the overflow abort.
def mk(i : Int) : Ptr pub Node =
  let z = zero[Int]
  let c0 = new[Int] z
  let s0 = store c0 820
  let p = publish c0
  let k = 262143
  let m = nameI k
  let b = newBuf[Ptr pub Int] m
  let b1 = bufInit b 0 p
  let n = cvt U64 50000
  let a = (n, z)
  let w = churn(a)
  let e = load b1[0]
  let v = load e
  let wu = cvt U64 w
  let k16 = cvt U64 65536
  let wk = fop mul wu k16
  let w16 = toInt wk
  let t = v + w16
  if t = 821 then
    let tt = (t, i)
    let o = new[Node] tt
    let q = publish o
    ret q
  else
    let big = 18446744073709551615
    let x0 = t + big
    let x = x0 + big
    let tt = (x, i)
    let o = new[Node] tt
    let q = publish o
    ret q

-- The pointer back: 0x334 not null, 6 null.
def read(d : DN) : Int =
  let n = dom_isnullp(d)
  if n = 1 then
    ret 6
  else
    ret 820

def main(u : Unit) : Int =
  let s = 1
  let bb = 67108864
  let sb = (s, bb)
  let ra = dom_new_here(sb)
  case ra of
  | inl x => let e = 5
    ret e
  | inr hB => let r = 7
    let hr = (hB, r)
    let d = dom_build_mk(hr)
    tail read(d)
