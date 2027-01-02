-- hmix: domain handles (`Dom`) in every place a word can live, each across a churn of ordinary garbage (the
-- marker flips meanwhile), then used. main makes child domains D and E of its own (dom_new_here) and runs:
--   heap:  E's handle stored into a heap object (new[Dom]), the object kept, the handle loaded back after the churn;
--   frame: E's handle held only in a frame across the churn;
--   opt:   E's handle as a `Dom?` (Unit + Dom, a tag word and a trace word) held in a frame across the churn;
--   lot:   a new domain F whose only handle is in a cell c; each round loads it from c, overwrites c with G's
--          handle, keeps F's only in the frame across a churn, uses it and stores it back into c;
--   alias: a new domain A whose only handle is in an object left unloaded across three churns, then loaded,
--          stored into a new object, and used from there after one more churn;
--   dead:  a new domain K killed while its handle is held: dom_isdead reads 1 and a build into K is null;
--   spawn: E's handle in a child's spawn words (dom_spawn_kid into D), the child building into E when it runs.
-- After each live sub-test, a node is built into its domain with the handle read back (dom_build_mk) and must not
-- be null.
-- Exit status: 0 every sub-test ok; 5 dom_new_here failed for D, 4 for E, 6 for F, 7 for G, 8 for A, 9 for K;
-- 11 heap, 12 frame, 13 opt, 15 lot, 16 alias: the build with the handle read back returned null; 17 dead:
-- dom_isdead read 0; 18 dead: the build into K was not null; 14 the spawn returned `else`.
type Node = Int * Int
type Dom = Void * Int
type DN = Void * (Int * Ptr pub Node)

def dom_new_here(a : Int * Int) : Unit + Dom =
  tail dom_new_here(a)

def dom_build_mk(a : Dom * Int) : DN =
  tail dom_build_mk(a)

def dom_isnullp(x : DN) : Int =
  tail dom_isnullp(x)

def dom_spawn_kid(a : Dom * (Int * Dom)) : Int =
  tail dom_spawn_kid(a)

def dom_kill(h : Dom) : Unit =
  tail dom_kill(h)

def dom_isdead(h : Dom) : Int =
  tail dom_isdead(h)

-- The node dom_build_mk builds.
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

def long(u : Unit) : Int =
  let z = 0
  let k = 200000
  let zk = (z, k)
  let g = churn(zk)
  ret g

-- 0 a node built into h is not null, 1 it is.
def use(h : Dom) : Int =
  let r = 7
  let hr = (h, r)
  let d = dom_build_mk(hr)
  let n = dom_isnullp(d)
  ret n

-- The child: builds into the handle its spawn words carried.
def kid(a : Int * Dom) : Int =
  let (i, h) = a
  let n = use(h)
  ret n

def heap(h : Dom) : Int =
  let o = new[Dom] h
  let q = publish o
  let u = ()
  let g = long(u)
  let h2 = load q
  let n = use(h2)
  ret n

def frame(h : Dom) : Int =
  let u = ()
  let g = long(u)
  let n = use(h)
  ret n

def opt(s : Unit + Dom) : Int =
  let u = ()
  let g = long(u)
  case s of
  | inl x => let e = 1
    ret e
  | inr h2 => let n = use(h2)
    ret n

-- A new domain of the acting one (`inl` if dom_new_here fails).
def fresh(u : Unit) : Unit + Dom =
  let s = 1
  let b = 1048576
  let sb = (s, b)
  let r = dom_new_here(sb)
  ret r

-- Rounds i .. e-1 of lot: F's handle out of c, G's into c, F's kept in the frame across the churn, then used and
-- put back.
def lotround(a : Ptr pub Dom * (Dom * (Int * Int))) : Int =
  let (c, gie) = a
  let (hG, ie) = gie
  let (i, e) = ie
  if i = e then
    ret 0
  else
    let hF = load c
    let s1 = store c hG
    let u = ()
    let g = long(u)
    let n = use(hF)
    if n = 1 then
      ret 15
    else
      let s2 = store c hF
      let i1 = i + 1
      let ie1 = (i1, e)
      let gie1 = (hG, ie1)
      let a1 = (c, gie1)
      tail lotround(a1)

def lotG(a : Ptr pub Dom * Dom) : Int =
  let (c, hG) = a
  let i = 0
  let e = 4
  let ie = (i, e)
  let gie = (hG, ie)
  let a1 = (c, gie)
  tail lotround(a1)

def lotF(hF : Dom) : Int =
  let o = new[Dom] hF
  let c = publish o
  let e = 7
  let u = ()
  let rg = fresh(u)
  case rg of
  | inl x => ret e
  | inr hG => let a = (c, hG)
    tail lotG(a)

def lot(w : Unit) : Int =
  let e = 6
  let u = ()
  let rf = fresh(u)
  case rf of
  | inl x => ret e
  | inr hF => tail lotF(hF)

def aliasA(hA : Dom) : Int =
  let o = new[Dom] hA
  let q = publish o
  let u = ()
  let g1 = long(u)
  let g2 = long(u)
  let g3 = long(u)
  let h = load q
  let o2 = new[Dom] h
  let q2 = publish o2
  let g4 = long(u)
  let h2 = load q2
  let n = use(h2)
  if n = 1 then
    ret 16
  else
    ret 0

def alias(w : Unit) : Int =
  let e = 8
  let u = ()
  let ra = fresh(u)
  case ra of
  | inl x => ret e
  | inr hA => tail aliasA(hA)

def deadK(hK : Dom) : Int =
  let k0 = dom_kill(hK)
  let u = ()
  let g = long(u)
  let x = dom_isdead(hK)
  if x = 0 then
    ret 17
  else
    let n = use(hK)
    if n = 0 then
      ret 18
    else
      ret 0

def dead(w : Unit) : Int =
  let e = 9
  let u = ()
  let rk = fresh(u)
  case rk of
  | inl x => ret e
  | inr hK => tail deadK(hK)

def spawnE(a : Dom * Dom) : Int =
  let (hD, hE) = a
  let i = 11
  let env = (i, hE)
  let s = (hD, env)
  let r = dom_spawn_kid(s)
  if r = 1 then
    ret 14
  else
    let u = ()
    let g = long(u)
    ret 0

def all(a : Dom * Dom) : Int =
  let (hD, hE) = a
  let n1 = heap(hE)
  if n1 = 1 then
    ret 11
  else
    let n2 = frame(hE)
    if n2 = 1 then
      ret 12
    else
      let s3 = inr[Unit] hE
      let n3 = opt(s3)
      if n3 = 1 then
        ret 13
      else
        let u = ()
        let n4 = lot(u)
        if n4 = 0 then
          let n5 = alias(u)
          if n5 = 0 then
            let n6 = dead(u)
            if n6 = 0 then
              tail spawnE(a)
            else
              ret n6
          else
            ret n5
        else
          ret n4

def withD(hD : Dom) : Int =
  let s = 1
  let b = 1048576
  let sb = (s, b)
  let rb = dom_new_here(sb)
  case rb of
  | inl x => let e = 4
    ret e
  | inr hE => let p = (hD, hE)
    tail all(p)

def main(u : Unit) : Int =
  let s = 1
  let b = 1048576
  let sb = (s, b)
  let ra = dom_new_here(sb)
  case ra of
  | inl x => let e = 5
    ret e
  | inr hD => tail withD(hD)
