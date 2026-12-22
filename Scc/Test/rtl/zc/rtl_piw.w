-- sce: from rtl_piw.u
def newFrm(n : Int) : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int =
  let «%0» = n + 7
  let «%1» = bits shr «%0» 3
  let w = nameI «%1»
  let b = newBuf[LanesU8] w
  let «%2» = (b, w)
  let «%3» = («%2», n)
  let «%4» = pack «%3» at w : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
  ret «%4»

def below(a : Int * Int) : Int =
  let (v, lim) = a
  let «%0» = cvt U64 v
  let «%1» = cvt U64 lim
  let «%2» = fcmp lt «%0» «%1»
  ret «%2»

def vd(a : Int * Int) : Int =
  let (ok, v) = a
  if ok = 1 then
    ret v
  else
    ret 50

def flen(f : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let <n, s> = unpack f
  let («%0», len) = s
  let (b, nv) = «%0»
  let «%1» = (b, nv)
  let «%2» = («%1», len)
  let «%3» = pack «%2» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
  let «%4» = («%3», len)
  ret «%4»

def room(f : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let <n, s> = unpack f
  let («%0», len) = s
  let (b, nv) = «%0»
  let cap = bits shl nv 3
  let «%1» = (len, cap)
  let «%2» = below(«%1»)
  if «%2» = 1 then
    let «%3» = (b, nv)
    let «%4» = («%3», len)
    let «%5» = pack «%4» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
    let «%6» = («%5», len)
    ret «%6»
  else
    let «%3» = (b, nv)
    let «%4» = («%3», len)
    let «%5» = pack «%4» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
    let «%6» = («%5», cap)
    ret «%6»

def span(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (k, e) = «%0»
  let «%1» = room(f)
  let (f1, r) = «%1»
  let «%2» = (r, e)
  let «%3» = below(«%2»)
  if «%3» = 1 then
    let «%4» = (f1, 0)
    ret «%4»
  else
    let «%4» = (e, k)
    let «%5» = below(«%4»)
    if «%5» = 1 then
      let «%6» = (f1, 0)
      ret «%6»
    else
      let «%6» = (f1, 1)
      ret «%6»

def rd8(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (f, k) = a
  let <n, s> = unpack f
  let («%0», len) = s
  let (b, nv) = «%0»
  let «%1» = (k, len)
  let «%2» = below(«%1»)
  if «%2» = 1 then
    let «%3» = bits shr k 3
    let wi = nameI «%3»
    iflt wi < nv as i then
      let «%4» = load b[i]
      let «%5» = lane «%4» k
      let x = toInt «%5»
      let «%6» = (b, nv)
      let «%7» = («%6», len)
      let «%8» = pack «%7» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
      let «%9» = (1, x)
      let «%10» = («%8», «%9»)
      ret «%10»
    else
      let «%4» = (b, nv)
      let «%5» = («%4», len)
      let «%6» = pack «%5» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
      let «%7» = (0, 0)
      let «%8» = («%6», «%7»)
      ret «%8»
  else
    let «%3» = (b, nv)
    let «%4» = («%3», len)
    let «%5» = pack «%4» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
    let «%6» = (0, 0)
    let «%7» = («%5», «%6»)
    ret «%7»

def wr8(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (k, v) = «%0»
  let <n, s> = unpack f
  let («%1», len) = s
  let (b, nv) = «%1»
  let «%2» = (k, len)
  let «%3» = below(«%2»)
  if «%3» = 1 then
    let «%4» = bits shr k 3
    let wi = nameI «%4»
    iflt wi < nv as i then
      let «%5» = load b[i]
      let «%6» = cvt U8 v
      let «%7» = setLane «%5» k «%6»
      let «%8» = xchg b[i] «%7»
      let «%9» = (b, nv)
      let «%10» = («%9», len)
      let «%11» = pack «%10» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
      let «%12» = («%11», 1)
      ret «%12»
    else
      let «%5» = (b, nv)
      let «%6» = («%5», len)
      let «%7» = pack «%6» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
      let «%8» = («%7», 0)
      ret «%8»
  else
    let «%4» = (b, nv)
    let «%5» = («%4», len)
    let «%6» = pack «%5» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
    let «%7» = («%6», 0)
    ret «%7»

def rdBEL(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (f, «%0») = a
  let (ok, «%1») = «%0»
  let (off, «%2») = «%1»
  let (n0, acc) = «%2»
  let n = nameI n0
  if n = 0 then
    let «%3» = (ok, acc)
    let «%4» = (f, «%3»)
    ret «%4»
  else
    let «%3» = (f, off)
    let «%4» = rd8(«%3»)
    let (f1, «%5») = «%4»
    let (o, x) = «%5»
    let «%6» = bits and ok o
    let «%7» = off + 1
    let «%8» = n - 1
    let «%9» = bits shl acc 8
    let «%10» = bits or «%9» x
    let «%11» = («%8», «%10»)
    let «%12» = («%7», «%11»)
    let «%13» = («%6», «%12»)
    let «%14» = (f1, «%13»)
    tail rdBEL(«%14»)

def rdBE(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (f, «%0») = a
  let (off, n) = «%0»
  let «%1» = off + n
  let «%2» = (off, «%1»)
  let «%3» = (f, «%2»)
  let «%4» = span(«%3»)
  let (f1, ok) = «%4»
  if ok = 1 then
    let «%5» = (n, 0)
    let «%6» = (off, «%5»)
    let «%7» = (1, «%6»)
    let «%8» = (f1, «%7»)
    tail rdBEL(«%8»)
  else
    let «%5» = (0, 0)
    let «%6» = (f1, «%5»)
    ret «%6»

def wrBEL(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (ok, «%1») = «%0»
  let (off, «%2») = «%1»
  let (n0, v) = «%2»
  let n = nameI n0
  if n = 0 then
    let «%3» = (f, ok)
    ret «%3»
  else
    let m = n - 1
    let «%3» = off + m
    let «%4» = («%3», v)
    let «%5» = (f, «%4»)
    let «%6» = wr8(«%5»)
    let (f1, o) = «%6»
    let «%7» = bits and ok o
    let «%8» = bits shr v 8
    let «%9» = (m, «%8»)
    let «%10» = (off, «%9»)
    let «%11» = («%7», «%10»)
    let «%12» = (f1, «%11»)
    tail wrBEL(«%12»)

def wrBE(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (off, «%1») = «%0»
  let (n, v) = «%1»
  let «%2» = off + n
  let «%3» = (off, «%2»)
  let «%4» = (f, «%3»)
  let «%5» = span(«%4»)
  let (f1, ok) = «%5»
  if ok = 1 then
    let «%6» = (n, v)
    let «%7» = (off, «%6»)
    let «%8» = (1, «%7»)
    let «%9» = (f1, «%8»)
    tail wrBEL(«%9»)
  else
    let «%6» = (f1, 0)
    ret «%6»

def r8(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (f, «%0») = a
  let (ok, k) = «%0»
  let «%1» = (f, k)
  let «%2» = rd8(«%1»)
  let (f1, «%3») = «%2»
  let (o, x) = «%3»
  let «%4» = bits and ok o
  let «%5» = («%4», x)
  let «%6» = (f1, «%5»)
  ret «%6»

def rBE(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (f, «%0») = a
  let (ok, «%1») = «%0»
  let (off, n) = «%1»
  let «%2» = (off, n)
  let «%3» = (f, «%2»)
  let «%4» = rdBE(«%3»)
  let (f1, «%5») = «%4»
  let (o, x) = «%5»
  let «%6» = bits and ok o
  let «%7» = («%6», x)
  let «%8» = (f1, «%7»)
  ret «%8»

def w8(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (ok, «%1») = «%0»
  let (k, v) = «%1»
  let «%2» = (k, v)
  let «%3» = (f, «%2»)
  let «%4» = wr8(«%3»)
  let (f1, o) = «%4»
  let «%5» = bits and ok o
  let «%6» = (f1, «%5»)
  ret «%6»

def wBE(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (ok, «%1») = «%0»
  let (off, «%2») = «%1»
  let (n, v) = «%2»
  let «%3» = (n, v)
  let «%4» = (off, «%3»)
  let «%5» = (f, «%4»)
  let «%6» = wrBE(«%5»)
  let (f1, o) = «%6»
  let «%7» = bits and ok o
  let «%8» = (f1, «%7»)
  ret «%8»

def csFold(s : Int) : Int =
  let hi = bits shr s 16
  if hi = 0 then
    ret s
  else
    let «%0» = bits and s 65535
    let «%1» = «%0» + hi
    tail csFold(«%1»)

def csumL(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (f, «%0») = a
  let (ok, «%1») = «%0»
  let (k, «%2») = «%1»
  let (e, sum) = «%2»
  if k = e then
    let «%3» = (ok, sum)
    let «%4» = (f, «%3»)
    ret «%4»
  else
    let «%3» = k + 1
    if «%3» = e then
      let «%4» = (f, k)
      let «%5» = rd8(«%4»)
      let (f1, «%6») = «%5»
      let (o, x) = «%6»
      let «%7» = bits and ok o
      let «%8» = bits shl x 8
      let «%9» = sum + «%8»
      let «%10» = («%7», «%9»)
      let «%11» = (f1, «%10»)
      ret «%11»
    else
      let «%4» = (2, 0)
      let «%5» = (k, «%4»)
      let «%6» = (ok, «%5»)
      let «%7» = (f, «%6»)
      let «%8» = rdBEL(«%7»)
      let (f1, «%9») = «%8»
      let (o, w) = «%9»
      let «%10» = k + 2
      let «%11» = sum + w
      let «%12» = (e, «%11»)
      let «%13» = («%10», «%12»)
      let «%14» = (o, «%13»)
      let «%15» = (f1, «%14»)
      tail csumL(«%15»)

def csumR(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (f, «%0») = a
  let (k, e) = «%0»
  let «%1» = (k, e)
  let «%2» = (f, «%1»)
  let «%3» = span(«%2»)
  let (f1, ok) = «%3»
  if ok = 1 then
    let «%4» = (e, 0)
    let «%5» = (k, «%4»)
    let «%6» = (1, «%5»)
    let «%7» = (f1, «%6»)
    let «%8» = csumL(«%7»)
    let (f2, «%9») = «%8»
    let (o, s) = «%9»
    let c = csFold(s)
    let «%10» = bits xor c 65535
    let «%11» = (o, «%10»)
    let «%12» = (f2, «%11»)
    ret «%12»
  else
    let «%4» = (0, 0)
    let «%5» = (f1, «%4»)
    ret «%5»

def csum(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (f, «%0») = a
  let (off, n) = «%0»
  let «%1» = off + n
  let «%2» = (off, «%1»)
  let «%3» = (f, «%2»)
  tail csumR(«%3»)

def cs(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (f, «%0») = a
  let (ok, «%1») = «%0»
  let (k, e) = «%1»
  let «%2» = (k, e)
  let «%3» = (f, «%2»)
  let «%4» = csumR(«%3»)
  let (f1, «%5») = «%4»
  let (o, c) = «%5»
  let «%6» = bits and ok o
  let «%7» = («%6», c)
  let «%8» = (f1, «%7»)
  ret «%8»

def fillL(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (ok, «%1») = «%0»
  let (k, «%2») = «%1»
  let (v, e) = «%2»
  if k = e then
    let «%3» = (f, ok)
    ret «%3»
  else
    let «%3» = (k, v)
    let «%4» = (f, «%3»)
    let «%5» = wr8(«%4»)
    let (f1, o) = «%5»
    let «%6» = bits and ok o
    let «%7» = k + 1
    let «%8» = v + 1
    let «%9» = («%8», e)
    let «%10» = («%7», «%9»)
    let «%11» = («%6», «%10»)
    let «%12» = (f1, «%11»)
    tail fillL(«%12»)

def fill(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (k, «%1») = «%0»
  let (v, e) = «%1»
  let «%2» = (k, e)
  let «%3» = (f, «%2»)
  let «%4» = span(«%3»)
  let (f1, ok) = «%4»
  if ok = 1 then
    let «%5» = (v, e)
    let «%6» = (k, «%5»)
    let «%7» = (1, «%6»)
    let «%8» = (f1, «%7»)
    tail fillL(«%8»)
  else
    let «%5» = (f1, 0)
    ret «%5»

def ethWrite(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (dst, «%1») = «%0»
  let (src, ty) = «%1»
  let «%2» = flen(f)
  let (f1, len) = «%2»
  let «%3» = (len, 14)
  let «%4» = below(«%3»)
  if «%4» = 1 then
    let «%5» = (f1, 42)
    ret «%5»
  else
    let «%5» = (dst, 281474976710656)
    let «%6» = below(«%5»)
    let «%7» = (src, 281474976710656)
    let «%8» = below(«%7»)
    let okm = bits and «%6» «%8»
    if okm = 1 then
      let «%9» = (ty, 65536)
      let «%10» = below(«%9»)
      if «%10» = 1 then
        let «%11» = (6, dst)
        let «%12» = (0, «%11»)
        let «%13» = (1, «%12»)
        let «%14» = (f1, «%13»)
        let «%15» = wBE(«%14»)
        let (f2, k2) = «%15»
        let «%16» = (6, src)
        let «%17» = (6, «%16»)
        let «%18» = (k2, «%17»)
        let «%19» = (f2, «%18»)
        let «%20» = wBE(«%19»)
        let (f3, k3) = «%20»
        let «%21» = (2, ty)
        let «%22» = (12, «%21»)
        let «%23» = (k3, «%22»)
        let «%24» = (f3, «%23»)
        let «%25» = wBE(«%24»)
        let (f4, k4) = «%25»
        let «%26» = (k4, 0)
        let «%27» = vd(«%26»)
        let «%28» = (f4, «%27»)
        ret «%28»
      else
        let «%11» = (f1, 43)
        ret «%11»
    else
      let «%9» = (f1, 40)
      ret «%9»

def arpBody(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (ok, «%1») = «%0»
  let (op, «%2») = «%1»
  let (sha, «%3») = «%2»
  let (spa, «%4») = «%3»
  let (tha, tpa) = «%4»
  let «%5» = (2, 1)
  let «%6» = (14, «%5»)
  let «%7» = (ok, «%6»)
  let «%8» = (f, «%7»)
  let «%9» = wBE(«%8»)
  let (f1, k1) = «%9»
  let «%10» = (2, 2048)
  let «%11» = (16, «%10»)
  let «%12» = (k1, «%11»)
  let «%13» = (f1, «%12»)
  let «%14» = wBE(«%13»)
  let (f2, k2) = «%14»
  let «%15» = (18, 6)
  let «%16» = (k2, «%15»)
  let «%17» = (f2, «%16»)
  let «%18» = w8(«%17»)
  let (f3, k3) = «%18»
  let «%19» = (19, 4)
  let «%20» = (k3, «%19»)
  let «%21» = (f3, «%20»)
  let «%22» = w8(«%21»)
  let (f4, k4) = «%22»
  let «%23» = (2, op)
  let «%24» = (20, «%23»)
  let «%25» = (k4, «%24»)
  let «%26» = (f4, «%25»)
  let «%27» = wBE(«%26»)
  let (f5, k5) = «%27»
  let «%28» = (6, sha)
  let «%29» = (22, «%28»)
  let «%30» = (k5, «%29»)
  let «%31» = (f5, «%30»)
  let «%32» = wBE(«%31»)
  let (f6, k6) = «%32»
  let «%33» = (4, spa)
  let «%34» = (28, «%33»)
  let «%35» = (k6, «%34»)
  let «%36» = (f6, «%35»)
  let «%37» = wBE(«%36»)
  let (f7, k7) = «%37»
  let «%38» = (6, tha)
  let «%39» = (32, «%38»)
  let «%40» = (k7, «%39»)
  let «%41» = (f7, «%40»)
  let «%42» = wBE(«%41»)
  let (f8, k8) = «%42»
  let «%43» = (4, tpa)
  let «%44» = (38, «%43»)
  let «%45» = (k8, «%44»)
  let «%46» = (f8, «%45»)
  tail wBE(«%46»)

def arpRequest(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (mac, «%1») = «%0»
  let (ip, tip) = «%1»
  let «%2» = flen(f)
  let (f1, len) = «%2»
  let «%3» = (len, 42)
  let «%4» = below(«%3»)
  if «%4» = 1 then
    let «%5» = (f1, 42)
    ret «%5»
  else
    let «%5» = (ip, 4294967296)
    let «%6» = below(«%5»)
    let «%7» = (tip, 4294967296)
    let «%8» = below(«%7»)
    let oki = bits and «%6» «%8»
    if oki = 1 then
      let «%9» = (mac, 2054)
      let «%10» = (281474976710655, «%9»)
      let «%11» = (f1, «%10»)
      let «%12» = ethWrite(«%11»)
      let (f2, e) = «%12»
      if e = 0 then
        let «%13» = (0, tip)
        let «%14» = (ip, «%13»)
        let «%15» = (mac, «%14»)
        let «%16» = (1, «%15»)
        let «%17» = (1, «%16»)
        let «%18» = (f2, «%17»)
        let «%19» = arpBody(«%18»)
        let (f3, k3) = «%19»
        let «%20» = (k3, 0)
        let «%21» = vd(«%20»)
        let «%22» = (f3, «%21»)
        ret «%22»
      else
        let «%13» = (f2, e)
        ret «%13»
    else
      let «%9» = (f1, 41)
      ret «%9»

def arpCheck(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, ip) = a
  let «%0» = flen(f)
  let (f1, len) = «%0»
  let «%1» = (len, 42)
  let «%2» = below(«%1»)
  if «%2» = 1 then
    let «%3» = (f1, 10)
    ret «%3»
  else
    let «%3» = (12, 2)
    let «%4» = (1, «%3»)
    let «%5» = (f1, «%4»)
    let «%6» = rBE(«%5»)
    let (f2, «%7») = «%6»
    let (k2, ty) = «%7»
    if ty = 2054 then
      let «%8» = (14, 4)
      let «%9» = (k2, «%8»)
      let «%10» = (f2, «%9»)
      let «%11» = rBE(«%10»)
      let (f3, «%12») = «%11»
      let (k3, hp) = «%12»
      let «%13» = (18, 2)
      let «%14» = (k3, «%13»)
      let «%15» = (f3, «%14»)
      let «%16» = rBE(«%15»)
      let (f4, «%17») = «%16»
      let (k4, ln) = «%17»
      let «%18» = (hp, 67585)
      let «%19» = below(«%18»)
      let «%20» = (67583, hp)
      let «%21» = below(«%20»)
      let okh = bits and «%19» «%21»
      let «%22» = (ln, 1541)
      let «%23» = below(«%22»)
      let «%24» = (1539, ln)
      let «%25» = below(«%24»)
      let okl = bits and «%23» «%25»
      let «%26» = bits and okh okl
      if «%26» = 1 then
        let «%27» = (38, 4)
        let «%28» = (k4, «%27»)
        let «%29» = (f4, «%28»)
        let «%30» = rBE(«%29»)
        let (f5, «%31») = «%30»
        let (k5, tpa) = «%31»
        if tpa = ip then
          let «%32» = (20, 2)
          let «%33» = (k5, «%32»)
          let «%34» = (f5, «%33»)
          let «%35» = rBE(«%34»)
          let (f6, «%36») = «%35»
          let (k6, op) = «%36»
          if op = 1 then
            let «%37» = (k6, 1)
            let «%38» = vd(«%37»)
            let «%39» = (f6, «%38»)
            ret «%39»
          else
            if op = 2 then
              let «%37» = (k6, 2)
              let «%38» = vd(«%37»)
              let «%39» = (f6, «%38»)
              ret «%39»
            else
              let «%37» = (k6, 14)
              let «%38» = vd(«%37»)
              let «%39» = (f6, «%38»)
              ret «%39»
        else
          let «%32» = (k5, 13)
          let «%33» = vd(«%32»)
          let «%34» = (f5, «%33»)
          ret «%34»
      else
        let «%27» = (k4, 12)
        let «%28» = vd(«%27»)
        let «%29» = (f4, «%28»)
        ret «%29»
    else
      let «%8» = (k2, 11)
      let «%9» = vd(«%8»)
      let «%10» = (f2, «%9»)
      ret «%10»

def arpReply(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (mac, ip) = «%0»
  let «%1» = (mac, 281474976710656)
  let okm = below(«%1»)
  let «%2» = (ip, 4294967296)
  let oki = below(«%2»)
  if okm = 1 then
    if oki = 1 then
      let «%3» = (f, ip)
      let «%4» = arpCheck(«%3»)
      let (f1, v) = «%4»
      if v = 1 then
        let «%5» = (22, 6)
        let «%6» = (1, «%5»)
        let «%7» = (f1, «%6»)
        let «%8» = rBE(«%7»)
        let (f2, «%9») = «%8»
        let (k2, sha) = «%9»
        let «%10» = (28, 4)
        let «%11» = (k2, «%10»)
        let «%12» = (f2, «%11»)
        let «%13» = rBE(«%12»)
        let (f3, «%14») = «%13»
        let (k3, spa) = «%14»
        let «%15» = (mac, 2054)
        let «%16» = (sha, «%15»)
        let «%17» = (f3, «%16»)
        let «%18» = ethWrite(«%17»)
        let (f4, e) = «%18»
        let «%19» = (sha, spa)
        let «%20» = (ip, «%19»)
        let «%21» = (mac, «%20»)
        let «%22» = (2, «%21»)
        let «%23» = (k3, «%22»)
        let «%24» = (f4, «%23»)
        let «%25» = arpBody(«%24»)
        let (f5, k5) = «%25»
        let «%26» = (k5, e)
        let «%27» = vd(«%26»)
        let «%28» = (f5, «%27»)
        ret «%28»
      else
        let «%5» = (f1, v)
        ret «%5»
    else
      let «%3» = (f, 41)
      ret «%3»
  else
    let «%3» = (f, 40)
    ret «%3»

def arpSender(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (f, ip) = a
  let «%0» = (f, ip)
  let «%1» = arpCheck(«%0»)
  let (f1, v) = «%1»
  if v = 2 then
    let «%2» = (22, 6)
    let «%3» = (1, «%2»)
    let «%4» = (f1, «%3»)
    let «%5» = rBE(«%4»)
    let (f2, «%6») = «%5»
    let (k2, mac) = «%6»
    if k2 = 1 then
      let «%7» = (0, mac)
      let «%8» = (f2, «%7»)
      ret «%8»
    else
      let «%7» = (50, 0)
      let «%8» = (f2, «%7»)
      ret «%8»
  else
    let «%2» = (v, 0)
    let «%3» = (f1, «%2»)
    ret «%3»

def ipWrite(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (tot, «%1») = «%0»
  let (id, «%2») = «%1»
  let (ttl, «%3») = «%2»
  let (pr, «%4») = «%3»
  let (src, dst) = «%4»
  let «%5» = flen(f)
  let (f1, len) = «%5»
  let «%6» = tot + 14
  let «%7» = (len, «%6»)
  let «%8» = below(«%7»)
  if «%8» = 1 then
    let «%9» = (f1, 42)
    ret «%9»
  else
    let «%9» = (19, tot)
    let «%10» = below(«%9»)
    let «%11» = (tot, 65536)
    let «%12» = below(«%11»)
    let okt = bits and «%10» «%12»
    let «%13» = (src, 4294967296)
    let «%14» = below(«%13»)
    let «%15» = (dst, 4294967296)
    let «%16» = below(«%15»)
    let oki = bits and «%14» «%16»
    let «%17» = (ttl, 256)
    let «%18» = below(«%17»)
    let «%19» = (pr, 256)
    let «%20» = below(«%19»)
    let okb = bits and «%18» «%20»
    if okt = 1 then
      let «%21» = (id, 65536)
      let «%22» = below(«%21»)
      if «%22» = 1 then
        if okb = 1 then
          if oki = 1 then
            let «%23» = (14, 69)
            let «%24» = (1, «%23»)
            let «%25» = (f1, «%24»)
            let «%26» = w8(«%25»)
            let (f2, k2) = «%26»
            let «%27» = (15, 0)
            let «%28» = (k2, «%27»)
            let «%29» = (f2, «%28»)
            let «%30» = w8(«%29»)
            let (f3, k3) = «%30»
            let «%31» = (2, tot)
            let «%32» = (16, «%31»)
            let «%33» = (k3, «%32»)
            let «%34» = (f3, «%33»)
            let «%35» = wBE(«%34»)
            let (f4, k4) = «%35»
            let «%36» = (2, id)
            let «%37» = (18, «%36»)
            let «%38» = (k4, «%37»)
            let «%39» = (f4, «%38»)
            let «%40» = wBE(«%39»)
            let (f5, k5) = «%40»
            let «%41» = (2, 0)
            let «%42» = (20, «%41»)
            let «%43» = (k5, «%42»)
            let «%44» = (f5, «%43»)
            let «%45» = wBE(«%44»)
            let (f6, k6) = «%45»
            let «%46» = (22, ttl)
            let «%47» = (k6, «%46»)
            let «%48» = (f6, «%47»)
            let «%49» = w8(«%48»)
            let (f7, k7) = «%49»
            let «%50» = (23, pr)
            let «%51» = (k7, «%50»)
            let «%52» = (f7, «%51»)
            let «%53» = w8(«%52»)
            let (f8, k8) = «%53»
            let «%54» = (2, 0)
            let «%55» = (24, «%54»)
            let «%56» = (k8, «%55»)
            let «%57» = (f8, «%56»)
            let «%58» = wBE(«%57»)
            let (f9, k9) = «%58»
            let «%59» = (4, src)
            let «%60» = (26, «%59»)
            let «%61» = (k9, «%60»)
            let «%62» = (f9, «%61»)
            let «%63» = wBE(«%62»)
            let (f10, k10) = «%63»
            let «%64» = (4, dst)
            let «%65» = (30, «%64»)
            let «%66» = (k10, «%65»)
            let «%67» = (f10, «%66»)
            let «%68» = wBE(«%67»)
            let (f11, k11) = «%68»
            let «%69» = (14, 34)
            let «%70» = (k11, «%69»)
            let «%71» = (f11, «%70»)
            let «%72» = cs(«%71»)
            let (f12, «%73») = «%72»
            let (k12, c) = «%73»
            let «%74» = (2, c)
            let «%75» = (24, «%74»)
            let «%76» = (k12, «%75»)
            let «%77» = (f12, «%76»)
            let «%78» = wBE(«%77»)
            let (f13, k13) = «%78»
            let «%79» = (k13, 0)
            let «%80» = vd(«%79»)
            let «%81» = (f13, «%80»)
            ret «%81»
          else
            let «%23» = (f1, 41)
            ret «%23»
        else
          let «%23» = (f1, 46)
          ret «%23»
      else
        let «%23» = (f1, 45)
        ret «%23»
    else
      let «%21» = (f1, 44)
      ret «%21»

def ipCheck(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, pr) = a
  let «%0» = flen(f)
  let (f1, len) = «%0»
  let «%1» = (len, 34)
  let «%2» = below(«%1»)
  if «%2» = 1 then
    let «%3» = (f1, 20)
    ret «%3»
  else
    let «%3» = (12, 2)
    let «%4» = (1, «%3»)
    let «%5» = (f1, «%4»)
    let «%6» = rBE(«%5»)
    let (f2, «%7») = «%6»
    let (k2, ty) = «%7»
    if ty = 2048 then
      let «%8» = (k2, 14)
      let «%9» = (f2, «%8»)
      let «%10» = r8(«%9»)
      let (f3, «%11») = «%10»
      let (k3, vi) = «%11»
      let «%12» = bits shr vi 4
      if «%12» = 4 then
        let «%13» = bits and vi 15
        if «%13» = 5 then
          let «%14» = (16, 2)
          let «%15» = (k3, «%14»)
          let «%16» = (f3, «%15»)
          let «%17» = rBE(«%16»)
          let (f4, «%18») = «%17»
          let (k4, tot) = «%18»
          let «%19» = (tot, 20)
          let «%20» = below(«%19»)
          if «%20» = 1 then
            let «%21» = (k4, 24)
            let «%22» = vd(«%21»)
            let «%23» = (f4, «%22»)
            ret «%23»
          else
            let «%21» = tot + 14
            let «%22» = (len, «%21»)
            let «%23» = below(«%22»)
            if «%23» = 1 then
              let «%24» = (k4, 24)
              let «%25» = vd(«%24»)
              let «%26» = (f4, «%25»)
              ret «%26»
            else
              let «%24» = (14, 34)
              let «%25» = (k4, «%24»)
              let «%26» = (f4, «%25»)
              let «%27» = cs(«%26»)
              let (f5, «%28») = «%27»
              let (k5, c) = «%28»
              if c = 0 then
                let «%29» = (20, 2)
                let «%30» = (k5, «%29»)
                let «%31» = (f5, «%30»)
                let «%32» = rBE(«%31»)
                let (f6, «%33») = «%32»
                let (k6, ff) = «%33»
                let «%34» = bits and ff 16383
                if «%34» = 0 then
                  let «%35» = (k6, 23)
                  let «%36» = (f6, «%35»)
                  let «%37» = r8(«%36»)
                  let (f7, «%38») = «%37»
                  let (k7, p) = «%38»
                  if p = pr then
                    let «%39» = (k7, 0)
                    let «%40» = vd(«%39»)
                    let «%41» = (f7, «%40»)
                    ret «%41»
                  else
                    let «%39» = (k7, 27)
                    let «%40» = vd(«%39»)
                    let «%41» = (f7, «%40»)
                    ret «%41»
                else
                  let «%35» = (k6, 26)
                  let «%36» = vd(«%35»)
                  let «%37» = (f6, «%36»)
                  ret «%37»
              else
                let «%29» = (k5, 25)
                let «%30» = vd(«%29»)
                let «%31» = (f5, «%30»)
                ret «%31»
        else
          let «%14» = (k3, 23)
          let «%15» = vd(«%14»)
          let «%16» = (f3, «%15»)
          ret «%16»
      else
        let «%13» = (k3, 22)
        let «%14» = vd(«%13»)
        let «%15» = (f3, «%14»)
        ret «%15»
    else
      let «%8» = (k2, 21)
      let «%9» = vd(«%8»)
      let «%10» = (f2, «%9»)
      ret «%10»

def icmpEcho(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (smac, «%1») = «%0»
  let (dmac, «%2») = «%1»
  let (sip, «%3») = «%2»
  let (dip, «%4») = «%3»
  let (id, «%5») = «%4»
  let (seq, plen) = «%5»
  let «%6» = flen(f)
  let (f1, len) = «%6»
  let «%7» = plen + 42
  let «%8» = (len, «%7»)
  let «%9» = below(«%8»)
  if «%9» = 1 then
    let «%10» = (f1, 42)
    ret «%10»
  else
    let «%10» = (id, 65536)
    let «%11» = below(«%10»)
    let «%12» = (seq, 65536)
    let «%13» = below(«%12»)
    let oks = bits and «%11» «%13»
    if oks = 1 then
      let «%14» = (smac, 2048)
      let «%15» = (dmac, «%14»)
      let «%16» = (f1, «%15»)
      let «%17» = ethWrite(«%16»)
      let (f2, e) = «%17»
      if e = 0 then
        let «%18» = plen + 28
        let «%19» = (sip, dip)
        let «%20» = (1, «%19»)
        let «%21» = (64, «%20»)
        let «%22» = (seq, «%21»)
        let «%23» = («%18», «%22»)
        let «%24» = (f2, «%23»)
        let «%25» = ipWrite(«%24»)
        let (f3, e2) = «%25»
        if e2 = 0 then
          let «%26» = (34, 8)
          let «%27» = (1, «%26»)
          let «%28» = (f3, «%27»)
          let «%29» = w8(«%28»)
          let (f4, k4) = «%29»
          let «%30» = (35, 0)
          let «%31» = (k4, «%30»)
          let «%32» = (f4, «%31»)
          let «%33» = w8(«%32»)
          let (f5, k5) = «%33»
          let «%34» = (2, 0)
          let «%35» = (36, «%34»)
          let «%36» = (k5, «%35»)
          let «%37» = (f5, «%36»)
          let «%38» = wBE(«%37»)
          let (f6, k6) = «%38»
          let «%39» = (2, id)
          let «%40» = (38, «%39»)
          let «%41» = (k6, «%40»)
          let «%42» = (f6, «%41»)
          let «%43» = wBE(«%42»)
          let (f7, k7) = «%43»
          let «%44» = (2, seq)
          let «%45» = (40, «%44»)
          let «%46» = (k7, «%45»)
          let «%47» = (f7, «%46»)
          let «%48» = wBE(«%47»)
          let (f8, k8) = «%48»
          let «%49» = plen + 42
          let «%50» = (0, «%49»)
          let «%51» = (42, «%50»)
          let «%52» = (f8, «%51»)
          let «%53» = fill(«%52»)
          let (f9, o9) = «%53»
          let «%54» = bits and k8 o9
          let «%55» = plen + 42
          let «%56» = (34, «%55»)
          let «%57» = («%54», «%56»)
          let «%58» = (f9, «%57»)
          let «%59» = cs(«%58»)
          let (f10, «%60») = «%59»
          let (k10, c) = «%60»
          let «%61» = (2, c)
          let «%62» = (36, «%61»)
          let «%63» = (k10, «%62»)
          let «%64» = (f10, «%63»)
          let «%65» = wBE(«%64»)
          let (f11, k11) = «%65»
          let «%66» = (k11, 0)
          let «%67» = vd(«%66»)
          let «%68» = (f11, «%67»)
          ret «%68»
        else
          let «%26» = (f3, e2)
          ret «%26»
      else
        let «%18» = (f2, e)
        ret «%18»
    else
      let «%14» = (f1, 45)
      ret «%14»

def icmpEnd(f : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let «%0» = (16, 2)
  let «%1» = (1, «%0»)
  let «%2» = (f, «%1»)
  let «%3» = rBE(«%2»)
  let (f1, «%4») = «%3»
  let (k1, tot) = «%4»
  let «%5» = (tot, 28)
  let «%6» = below(«%5»)
  if «%6» = 1 then
    let «%7» = (k1, 30)
    let «%8» = vd(«%7»)
    let «%9» = («%8», 0)
    let «%10» = (f1, «%9»)
    ret «%10»
  else
    let e = tot + 14
    let «%7» = (34, e)
    let «%8» = (k1, «%7»)
    let «%9» = (f1, «%8»)
    let «%10» = cs(«%9»)
    let (f2, «%11») = «%10»
    let (k2, c) = «%11»
    if k2 = 1 then
      if c = 0 then
        let «%12» = (0, e)
        let «%13» = (f2, «%12»)
        ret «%13»
      else
        let «%12» = (32, 0)
        let «%13» = (f2, «%12»)
        ret «%13»
    else
      let «%12» = (50, 0)
      let «%13» = (f2, «%12»)
      ret «%13»

def icmpReply(f : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let «%0» = (f, 1)
  let «%1» = ipCheck(«%0»)
  let (f1, v) = «%1»
  if v = 0 then
    let «%2» = icmpEnd(f1)
    let (f2, «%3») = «%2»
    let (v2, e) = «%3»
    if v2 = 0 then
      let «%4» = (34, 2)
      let «%5» = (1, «%4»)
      let «%6» = (f2, «%5»)
      let «%7» = rBE(«%6»)
      let (f3, «%8») = «%7»
      let (k3, tc) = «%8»
      if tc = 2048 then
        let «%9» = (0, 6)
        let «%10» = (k3, «%9»)
        let «%11» = (f3, «%10»)
        let «%12» = rBE(«%11»)
        let (f4, «%13») = «%12»
        let (k4, dm) = «%13»
        let «%14» = (6, 6)
        let «%15» = (k4, «%14»)
        let «%16» = (f4, «%15»)
        let «%17» = rBE(«%16»)
        let (f5, «%18») = «%17»
        let (k5, sm) = «%18»
        let «%19» = (26, 4)
        let «%20» = (k5, «%19»)
        let «%21» = (f5, «%20»)
        let «%22» = rBE(«%21»)
        let (f6, «%23») = «%22»
        let (k6, si) = «%23»
        let «%24» = (30, 4)
        let «%25» = (k6, «%24»)
        let «%26» = (f6, «%25»)
        let «%27» = rBE(«%26»)
        let (f7, «%28») = «%27»
        let (k7, di) = «%28»
        let «%29» = (6, sm)
        let «%30» = (0, «%29»)
        let «%31» = (k7, «%30»)
        let «%32» = (f7, «%31»)
        let «%33» = wBE(«%32»)
        let (f8, k8) = «%33»
        let «%34» = (6, dm)
        let «%35» = (6, «%34»)
        let «%36» = (k8, «%35»)
        let «%37» = (f8, «%36»)
        let «%38» = wBE(«%37»)
        let (f9, k9) = «%38»
        let «%39» = (4, di)
        let «%40» = (26, «%39»)
        let «%41» = (k9, «%40»)
        let «%42» = (f9, «%41»)
        let «%43» = wBE(«%42»)
        let (f10, k10) = «%43»
        let «%44» = (4, si)
        let «%45» = (30, «%44»)
        let «%46» = (k10, «%45»)
        let «%47» = (f10, «%46»)
        let «%48» = wBE(«%47»)
        let (f11, k11) = «%48»
        let «%49» = (22, 64)
        let «%50» = (k11, «%49»)
        let «%51» = (f11, «%50»)
        let «%52» = w8(«%51»)
        let (f12, k12) = «%52»
        let «%53» = (2, 0)
        let «%54» = (24, «%53»)
        let «%55» = (k12, «%54»)
        let «%56» = (f12, «%55»)
        let «%57» = wBE(«%56»)
        let (f13, k13) = «%57»
        let «%58» = (14, 34)
        let «%59» = (k13, «%58»)
        let «%60» = (f13, «%59»)
        let «%61» = cs(«%60»)
        let (f14, «%62») = «%61»
        let (k14, ic) = «%62»
        let «%63» = (2, ic)
        let «%64» = (24, «%63»)
        let «%65» = (k14, «%64»)
        let «%66» = (f14, «%65»)
        let «%67» = wBE(«%66»)
        let (f15, k15) = «%67»
        let «%68» = (34, 0)
        let «%69» = (k15, «%68»)
        let «%70» = (f15, «%69»)
        let «%71» = w8(«%70»)
        let (f16, k16) = «%71»
        let «%72» = (2, 0)
        let «%73» = (36, «%72»)
        let «%74» = (k16, «%73»)
        let «%75» = (f16, «%74»)
        let «%76» = wBE(«%75»)
        let (f17, k17) = «%76»
        let «%77» = (34, e)
        let «%78» = (k17, «%77»)
        let «%79» = (f17, «%78»)
        let «%80» = cs(«%79»)
        let (f18, «%81») = «%80»
        let (k18, cc) = «%81»
        let «%82» = (2, cc)
        let «%83» = (36, «%82»)
        let «%84» = (k18, «%83»)
        let «%85» = (f18, «%84»)
        let «%86» = wBE(«%85»)
        let (f19, k19) = «%86»
        let «%87» = (k19, 0)
        let «%88» = vd(«%87»)
        let «%89» = (f19, «%88»)
        ret «%89»
      else
        let «%9» = (k3, 31)
        let «%10» = vd(«%9»)
        let «%11» = (f3, «%10»)
        ret «%11»
    else
      let «%4» = (f2, v2)
      ret «%4»
  else
    let «%2» = (f1, v)
    ret «%2»

def icmpIsReply(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (id, seq) = «%0»
  let «%1» = (f, 1)
  let «%2» = ipCheck(«%1»)
  let (f1, v) = «%2»
  if v = 0 then
    let «%3» = icmpEnd(f1)
    let (f2, «%4») = «%3»
    let (v2, e) = «%4»
    if v2 = 0 then
      let «%5» = (34, 2)
      let «%6» = (1, «%5»)
      let «%7» = (f2, «%6»)
      let «%8» = rBE(«%7»)
      let (f3, «%9») = «%8»
      let (k3, tc) = «%9»
      if tc = 0 then
        let «%10» = (38, 4)
        let «%11» = (k3, «%10»)
        let «%12» = (f3, «%11»)
        let «%13» = rBE(«%12»)
        let (f4, «%14») = «%13»
        let (k4, is) = «%14»
        let «%15» = bits shl id 16
        let «%16» = bits or «%15» seq
        if is = «%16» then
          let «%17» = (k4, 0)
          let «%18» = vd(«%17»)
          let «%19» = (f4, «%18»)
          ret «%19»
        else
          let «%17» = (k4, 34)
          let «%18» = vd(«%17»)
          let «%19» = (f4, «%18»)
          ret «%19»
      else
        let «%10» = (k3, 33)
        let «%11» = vd(«%10»)
        let «%12» = (f3, «%11»)
        ret «%12»
    else
      let «%5» = (f2, v2)
      ret «%5»
  else
    let «%3» = (f1, v)
    ret «%3»

def print{m}(a : ({Loc own Array[m] LanesU8 | ini >= m} * Int[m]) * Int) : Unit =
  ret ()

def newOut(cap : Int) : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int =
  let «%0» = cap + 7
  let «%1» = bits shr «%0» 3
  let w = nameI «%1»
  let b = newBuf[LanesU8] w
  let «%2» = (b, w)
  let «%3» = («%2», 0)
  let «%4» = pack «%3» at w : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
  ret «%4»

def oPut(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (o, «%0») = a
  let (ok, c) = «%0»
  let <n, s> = unpack o
  let («%1», len) = s
  let (b, nv) = «%1»
  let «%2» = bits shr len 3
  let wi = nameI «%2»
  iflt wi < nv as i then
    let «%3» = load b[i]
    let «%4» = cvt U8 c
    let «%5» = setLane «%3» len «%4»
    let «%6» = xchg b[i] «%5»
    let «%7» = (b, nv)
    let «%8» = len + 1
    let «%9» = («%7», «%8»)
    let «%10» = pack «%9» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
    let «%11» = («%10», ok)
    ret «%11»
  else
    let «%3» = (b, nv)
    let «%4» = («%3», len)
    let «%5» = pack «%4» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
    let «%6» = («%5», 0)
    ret «%6»

def hexd(d : Int) : Int =
  let «%0» = (d, 10)
  let «%1» = below(«%0»)
  if «%1» = 1 then
    let «%2» = d + 48
    ret «%2»
  else
    let «%2» = d + 87
    ret «%2»

def oHex8(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (o, «%0») = a
  let (ok, v) = «%0»
  let «%1» = bits shr v 4
  let «%2» = bits and «%1» 15
  let «%3» = hexd(«%2»)
  let «%4» = (ok, «%3»)
  let «%5» = (o, «%4»)
  let «%6» = oPut(«%5»)
  let (o1, k1) = «%6»
  let «%7» = bits and v 15
  let «%8» = hexd(«%7»)
  let «%9» = (k1, «%8»)
  let «%10» = (o1, «%9»)
  tail oPut(«%10»)

def oHexBE(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (o, «%0») = a
  let (ok, «%1») = «%0»
  let (v, n0) = «%1»
  let n = nameI n0
  if n = 0 then
    let «%2» = (o, ok)
    ret «%2»
  else
    let m = n - 1
    let «%2» = bits shl m 3
    let «%3» = bits shr v «%2»
    let «%4» = (ok, «%3»)
    let «%5» = (o, «%4»)
    let «%6» = oHex8(«%5»)
    let (o1, k1) = «%6»
    let «%7» = (v, m)
    let «%8» = (k1, «%7»)
    let «%9» = (o1, «%8»)
    tail oHexBE(«%9»)

def flush(o : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) : Unit =
  let <q, sl> = unpack o
  let «%0» = print{q}(sl)
  ret ()

def pErr(u : Unit) : Unit =
  let «%0» = newOut(2)
  let «%1» = (1, 33)
  let «%2» = («%0», «%1»)
  let «%3» = oPut(«%2»)
  let (o1, k1) = «%3»
  let «%4» = (k1, 10)
  let «%5» = (o1, «%4»)
  let «%6» = oPut(«%5»)
  let (o2, k2) = «%6»
  tail flush(o2)

def flushK(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int) : Unit =
  let (o, ok) = a
  let «%0» = flush(o)
  if ok = 1 then
    ret ()
  else
    tail pErr(())

def pVal(a : Int * Int) : Unit =
  let (v, n) = a
  let «%0» = newOut(32)
  let «%1» = (v, n)
  let «%2» = (1, «%1»)
  let «%3» = («%0», «%2»)
  let «%4» = oHexBE(«%3»)
  let (o, k) = «%4»
  let «%5» = (k, 10)
  let «%6» = (o, «%5»)
  let «%7» = oPut(«%6»)
  let (o1, k1) = «%7»
  let «%8» = (o1, k1)
  tail flushK(«%8»)

def pRes(a : Int * Int * Int) : Unit =
  let (ok, «%0») = a
  let (v, n) = «%0»
  let «%1» = newOut(32)
  let «%2» = (1, ok)
  let «%3» = («%1», «%2»)
  let «%4» = oHex8(«%3»)
  let (o, k) = «%4»
  let «%5» = (v, n)
  let «%6» = (k, «%5»)
  let «%7» = (o, «%6»)
  let «%8» = oHexBE(«%7»)
  let (o1, k1) = «%8»
  let «%9» = (k1, 10)
  let «%10» = (o1, «%9»)
  let «%11» = oPut(«%10»)
  let (o2, k2) = «%11»
  let «%12» = (o2, k2)
  tail flushK(«%12»)

def oBytes(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int =
  let (o, «%0») = a
  let (ok, «%1») = «%0»
  let (f, «%2») = «%1»
  let (k, e) = «%2»
  if k = e then
    let «%3» = (ok, 10)
    let «%4» = (o, «%3»)
    let «%5» = oPut(«%4»)
    let (o1, k1) = «%5»
    let «%6» = (o1, k1)
    let «%7» = flushK(«%6»)
    ret f
  else
    let «%3» = (f, k)
    let «%4» = rd8(«%3»)
    let (f1, «%5») = «%4»
    let (r, x) = «%5»
    let «%6» = bits and ok r
    let «%7» = («%6», x)
    let «%8» = (o, «%7»)
    let «%9» = oHex8(«%8»)
    let (o1, k1) = «%9»
    let «%10» = k + 1
    let «%11» = («%10», e)
    let «%12» = (f1, «%11»)
    let «%13» = (k1, «%12»)
    let «%14» = (o1, «%13»)
    tail oBytes(«%14»)

def pFrm(f : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int =
  let «%0» = flen(f)
  let (f1, len) = «%0»
  let «%1» = bits shl len 1
  let «%2» = «%1» + 1
  let «%3» = newOut(«%2»)
  let «%4» = (0, len)
  let «%5» = (f1, «%4»)
  let «%6» = (1, «%5»)
  let «%7» = («%3», «%6»)
  tail oBytes(«%7»)

def poke(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int =
  let (f, «%0») = a
  let (k, v) = «%0»
  let «%1» = (k, v)
  let «%2» = (f, «%1»)
  let «%3» = wr8(«%2»)
  let (f1, ok) = «%3»
  if ok = 1 then
    ret f1
  else
    let «%4» = pErr(())
    ret f1

def pokeBE(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int =
  let (f, «%0») = a
  let (off, «%1») = «%0»
  let (n, v) = «%1»
  let «%2» = (n, v)
  let «%3» = (off, «%2»)
  let «%4» = (f, «%3»)
  let «%5» = wrBE(«%4»)
  let (f1, ok) = «%5»
  if ok = 1 then
    ret f1
  else
    let «%6» = pErr(())
    ret f1

def badFrm(a : Int * Int) : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int =
  let (w0, len) = a
  let w = nameI w0
  let b = newBuf[LanesU8] w
  let «%0» = (b, w)
  let «%1» = («%0», len)
  let «%2» = pack «%1» at w : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
  ret «%2»

def xidOf(v : Int) : Int =
  let «%0» = bits shr v 20
  let «%1» = bits and «%0» 4047
  ret «%1»

def macOf(a : Int * Int) : Int =
  let (w0, w4) = a
  let b0 = bits and w0 255
  let «%0» = bits shr w0 8
  let b1 = bits and «%0» 255
  let «%1» = bits shr w0 16
  let b2 = bits and «%1» 255
  let «%2» = bits shr w0 24
  let b3 = bits and «%2» 255
  let b4 = bits and w4 255
  let «%3» = bits shr w4 8
  let b5 = bits and «%3» 255
  let «%4» = bits shl b0 8
  let hi = bits or «%4» b1
  let «%5» = bits shl b2 8
  let mid = bits or «%5» b3
  let «%6» = bits shl b4 8
  let lo = bits or «%6» b5
  let «%7» = bits shl hi 32
  let «%8» = bits shl mid 16
  let «%9» = bits or «%7» «%8»
  let «%10» = bits or «%9» lo
  ret «%10»

def macOk(m : Int) : Int =
  if m = 0 then
    ret 0
  else
    if m = 281474976710655 then
      ret 0
    else
      let «%0» = bits shr m 40
      let «%1» = bits and «%0» 1
      if «%1» = 0 then
        ret 1
      else
        ret 0

def phyIdOk(a : Int * Int) : Int =
  let (i1, i2) = a
  if i1 = 28 then
    let «%0» = bits and i2 65520
    if «%0» = 51200 then
      ret 1
    else
      ret 0
  else
    ret 0

def speedOf(s : Int) : Int =
  let «%0» = bits shr s 4
  let f = bits and «%0» 3
  if f = 0 then
    ret 10
  else
    if f = 1 then
      ret 100
    else
      if f = 2 then
        ret 1000
      else
        ret 0

def speedText(sp : Int) : Int =
  if sp = 1000 then
    ret 808464433
  else
    if sp = 100 then
      ret 3158065
    else
      ret 12337

def duplexText(s : Int) : Int =
  let «%0» = bits and s 8
  if «%0» = 0 then
    ret 439904987168
  else
    ret 465676101152

def rxOut(a : Ptr? own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * Int * Int) : Ptr? own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * Int * Int =
  ret a

def rxFail(st : Int) : Ptr? own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * Int * Int =
  let z = null : Ptr? own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int))
  let «%0» = (st, 0)
  let «%1» = (z, «%0»)
  tail rxOut(«%1»)

def rxOpts(last : Int) : Int =
  if last = 1 then
    ret 3221227520
  else
    ret 2147485696

def rxArmAll{n}(a : {Loc dev Array[4*n + 4] U32 | ini >= 4*n + 4} * Int[n + 1] * Int * Int) : Int =
  let (d, «%0») = a
  let (sv, «%1») = «%0»
  let (k0, ba) = «%1»
  let k = nameI k0
  iflt k < sv as e then
    let e2 = e + e
    let e4 = e2 + e2
    let «%2» = bits shl k0 11
    let ad = ba + «%2»
    let j2 = e4 + 2
    let p2 = d[j2]
    let «%3» = bits and ad 4294967295
    let «%4» = cvt U32 «%3»
    let «%5» = store p2 «%4»
    let j3 = e4 + 3
    let p3 = d[j3]
    let «%6» = bits shr ad 32
    let «%7» = cvt U32 «%6»
    let «%8» = store p3 «%7»
    let j1 = e4 + 1
    let p1 = d[j1]
    let «%9» = cvt U32 0
    let «%10» = store p1 «%9»
    let p0 = d[e4]
    let «%11» = k0 + 1
    if «%11» = sv then
      let «%12» = rxOpts(1)
      let «%13» = cvt U32 «%12»
      let «%14» = store rel p0 «%13»
      ret 0
    else
      let «%12» = rxOpts(0)
      let «%13» = cvt U32 «%12»
      let «%14» = store rel p0 «%13»
      let «%15» = k0 + 1
      let «%16» = («%15», ba)
      let «%17» = (sv, «%16»)
      let «%18» = (d, «%17»)
      tail rxArmAll{n}(«%18»)
  else
    ret 6

def rxArea{d}(a : Dev[d] * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * Int) : Ptr? own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * Int * Int =
  let (h, «%0») = a
  let (rg, rb) = «%0»
  let <n, rt> = unpack rg
  let (dd, «%1») = rt
  let (sh, sv) = «%1»
  let «%2» = bits shl sv 8
  let nc = nameI «%2»
  let qa = devNew[U64] h nc
  ifnull qa then
    tail rxFail(4)
  else ar =>
    let «%3» = (h, ar)
    let «%4» = devMap[d, U64, nc] «%3»
    let ab = toInt «%4»
    if ab = 0 then
      tail rxFail(5)
    else
      let «%5» = (0, ab)
      let «%6» = (sv, «%5»)
      let «%7» = (dd, «%6»)
      let st = rxArmAll{n}(«%7»)
      if st = 0 then
        let «%8» = (sh, sv)
        let «%9» = (dd, «%8»)
        let «%10» = pack «%9» at n : exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]
        let «%11» = (nc, ab)
        let «%12» = (ar, «%11»)
        let «%13» = pack «%12» at nc : exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int
        let «%14» = («%10», «%13»)
        let c = new[(exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)] «%14»
        let «%15» = (0, rb)
        let «%16» = (c, «%15»)
        tail rxOut(«%16»)
      else
        tail rxFail(st)

def rxNew{d}(a : Dev[d] * Int) : Ptr? own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * Int * Int =
  let (h, m) = a
  let n = nameI m
  let sv = n + 1
  let s2 = sv + sv
  let s4 = s2 + s2
  let qd = devNew[U32] h s4
  ifnull qd then
    tail rxFail(1)
  else dd =>
    let «%0» = (h, dd)
    let «%1» = devMap[d, U32, 4*n + 4] «%0»
    let rb = toInt «%1»
    if rb = 0 then
      tail rxFail(2)
    else
      let «%2» = bits and rb 255
      if «%2» = 0 then
        let sh0 = newBuf[Int] sv
        let sh = publish sh0
        let q0 = sh[0]
        let «%3» = store q0 0
        let «%4» = (sh, sv)
        let «%5» = (dd, «%4»)
        let «%6» = pack «%5» at n : exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]
        let «%7» = («%6», rb)
        let «%8» = (h, «%7»)
        tail rxArea{d}(«%8»)
      else
        tail rxFail(3)

def rxOpen(s : (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) : Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) =
  let c = new[(exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)] s
  ret c

def rxBuf(c : Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int))) : Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) =
  let «%0» = newFrm(2048)
  let «%1» = (c, «%0»)
  ret «%1»

def rxDrop(a : Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int)) : Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) =
  let (c, f) = a
  ret c

def rxWords(f : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let <n, s> = unpack f
  let («%0», len) = s
  let (b, nv) = «%0»
  let «%1» = (b, nv)
  let «%2» = («%1», len)
  let «%3» = pack «%2» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
  let «%4» = («%3», nv)
  ret «%4»

def rxSetLen(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int) : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int =
  let (f, l) = a
  let <n, s> = unpack f
  let («%0», len) = s
  let (b, nv) = «%0»
  let «%1» = (b, nv)
  let «%2» = («%1», l)
  let «%3» = pack «%2» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
  ret «%3»

def rxPutW(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (f, «%0») = a
  let (i0, x) = «%0»
  let <n, s> = unpack f
  let («%1», len) = s
  let (b, nv) = «%1»
  let i1 = nameI i0
  iflt i1 < nv as i then
    let «%2» = asLanes U8 x
    let «%3» = xchg b[i] «%2»
    let «%4» = (b, nv)
    let «%5» = («%4», len)
    let «%6» = pack «%5» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
    let «%7» = («%6», 1)
    ret «%7»
  else
    let «%2» = (b, nv)
    let «%3» = («%2», len)
    let «%4» = pack «%3» at n : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
    let «%5» = («%4», 0)
    ret «%5»

def rxCopy{m}(a : {Loc dev Array[m] U64 | ini >= m} * Int[m] * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (bf, «%0») = a
  let (mv, «%1») = «%0»
  let (f, «%2») = «%1»
  let (ok, «%3») = «%2»
  let (j0, «%4») = «%3»
  let (i, k) = «%4»
  if k = 0 then
    let «%5» = (f, ok)
    ret «%5»
  else
    let j = nameI j0
    iflt j < mv as q then
      let pc = bf[q]
      let «%5» = load pc
      let x = toInt «%5»
      let «%6» = (i, x)
      let «%7» = (f, «%6»)
      let «%8» = rxPutW(«%7»)
      let (f1, o) = «%8»
      let «%9» = bits and ok o
      let «%10» = j0 + 1
      let «%11» = i + 1
      let «%12» = bits wsub k 1
      let «%13» = («%11», «%12»)
      let «%14» = («%10», «%13»)
      let «%15» = («%9», «%14»)
      let «%16» = (f1, «%15»)
      let «%17» = (mv, «%16»)
      let «%18» = (bf, «%17»)
      tail rxCopy{m}(«%18»)
    else
      let «%5» = (f, 0)
      ret «%5»

def rxRearm{n}(a : {Loc dev Array[4*n + 4] U32 | ini >= 4*n + 4} * {Loc pub Array[n + 1] Int | ini >= n + 1} * Int[n + 1] * Int) : Int =
  let (d, «%0») = a
  let (sh, «%1») = «%0»
  let (sv, k0) = «%1»
  let k = nameI k0
  iflt k < sv as e then
    let e2 = e + e
    let e4 = e2 + e2
    let j1 = e4 + 1
    let p1 = d[j1]
    let «%2» = cvt U32 0
    let «%3» = store p1 «%2»
    let p0 = d[e4]
    let q0 = sh[0]
    let «%4» = k0 + 1
    if «%4» = sv then
      let «%5» = rxOpts(1)
      let «%6» = cvt U32 «%5»
      let «%7» = store rel p0 «%6»
      let «%8» = store q0 0
      ret 0
    else
      let «%5» = rxOpts(0)
      let «%6» = cvt U32 «%5»
      let «%7» = store rel p0 «%6»
      let «%8» = k0 + 1
      let «%9» = store q0 «%8»
      ret 0
  else
    ret 64

def rxCheck(v : Int) : Int =
  let «%0» = bits and v 805306368
  if «%0» = 805306368 then
    let «%1» = bits and v 2097152
    if «%1» = 0 then
      let len = bits and v 16383
      let «%2» = (len, 18)
      let «%3» = below(«%2»)
      if «%3» = 1 then
        ret 62
      else
        let «%4» = (2048, len)
        let «%5» = below(«%4»)
        if «%5» = 1 then
          ret 62
        else
          ret 0
    else
      ret 61
  else
    ret 60

def rxGet{n}(a : {Loc dev Array[4*n + 4] U32 | ini >= 4*n + 4} * {Loc pub Array[n + 1] Int | ini >= n + 1} * Int[n + 1] * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (d, «%0») = a
  let (sh, «%1») = «%0»
  let (sv, «%2») = «%1»
  let (ar, «%3») = «%2»
  let (f, «%4») = «%3»
  let (k0, v) = «%4»
  let len = bits and v 16383
  let l = bits wsub len 4
  let <m, aq> = unpack ar
  let (bf, «%5») = aq
  let (mv, ab) = «%5»
  let «%6» = bits shl k0 8
  let «%7» = l + 7
  let «%8» = bits shr «%7» 3
  let «%9» = (0, «%8»)
  let «%10» = («%6», «%9»)
  let «%11» = (1, «%10»)
  let «%12» = (f, «%11»)
  let «%13» = (mv, «%12»)
  let «%14» = (bf, «%13»)
  let «%15» = rxCopy{m}(«%14»)
  let (f1, ok) = «%15»
  let «%16» = (sv, k0)
  let «%17» = (sh, «%16»)
  let «%18» = (d, «%17»)
  let r = rxRearm{n}(«%18»)
  if r = 0 then
    if ok = 1 then
      let «%19» = (f1, l)
      let «%20» = rxSetLen(«%19»)
      let «%21» = («%20», 0)
      ret «%21»
    else
      let «%19» = (f1, 62)
      ret «%19»
  else
    let «%19» = (f1, r)
    ret «%19»

def rxOne{n}(a : {Loc dev Array[4*n + 4] U32 | ini >= 4*n + 4} * {Loc pub Array[n + 1] Int | ini >= n + 1} * Int[n + 1] * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int)) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (d, «%0») = a
  let (sh, «%1») = «%0»
  let (sv, «%2») = «%1»
  let (ar, f) = «%2»
  let q0 = sh[0]
  let k0 = load q0
  let k = nameI k0
  iflt k < sv as e then
    let e2 = e + e
    let e4 = e2 + e2
    let p0 = d[e4]
    let «%3» = load acq p0
    let v = toInt «%3»
    let «%4» = bits and v 2147483648
    if «%4» = 0 then
      let ck = rxCheck(v)
      if ck = 0 then
        let «%5» = (k0, v)
        let «%6» = (f, «%5»)
        let «%7» = (ar, «%6»)
        let «%8» = (sv, «%7»)
        let «%9» = (sh, «%8»)
        let «%10» = (d, «%9»)
        tail rxGet{n}(«%10»)
      else
        let «%5» = (sv, k0)
        let «%6» = (sh, «%5»)
        let «%7» = (d, «%6»)
        let r = rxRearm{n}(«%7»)
        if r = 0 then
          let «%8» = (f, ck)
          ret «%8»
        else
          let «%8» = (f, r)
          ret «%8»
    else
      let «%5» = (f, 1)
      ret «%5»
  else
    let «%3» = (f, 64)
    ret «%3»

def rxTake(a : Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int)) : Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (c, f) = a
  let «%0» = rxWords(f)
  let (f1, w) = «%0»
  let «%1» = (w, 256)
  let «%2» = below(«%1»)
  if «%2» = 1 then
    let «%3» = (f1, 63)
    let «%4» = (c, «%3»)
    ret «%4»
  else
    let s = load c
    let (rg, ar) = s
    let <n, rt> = unpack rg
    let (d, «%3») = rt
    let (sh, sv) = «%3»
    let «%4» = (ar, f1)
    let «%5» = (sv, «%4»)
    let «%6» = (sh, «%5»)
    let «%7» = (d, «%6»)
    let «%8» = rxOne{n}(«%7»)
    let (f2, v) = «%8»
    let «%9» = (f2, v)
    let «%10» = (c, «%9»)
    ret «%10»

def dFold(s : Int) : Int =
  let hi = bits shr s 16
  if hi = 0 then
    ret s
  else
    let «%0» = bits and s 65535
    let «%1» = «%0» + hi
    tail dFold(«%1»)

def dSum(s : Int) : Int =
  let «%0» = dFold(s)
  let «%1» = bits xor «%0» 65535
  ret «%1»

def dWords4(w : Int) : Int =
  let «%0» = bits shr w 48
  let «%1» = bits and «%0» 65535
  let «%2» = bits shr w 32
  let «%3» = bits and «%2» 65535
  let a = «%1» + «%3»
  let «%4» = bits shr w 16
  let «%5» = bits and «%4» 65535
  let «%6» = bits and w 65535
  let b = «%5» + «%6»
  let «%7» = a + b
  ret «%7»

def dWords2(v : Int) : Int =
  let «%0» = bits shr v 16
  let «%1» = bits and v 65535
  let «%2» = «%0» + «%1»
  ret «%2»

def dWBE{m}(a : {Loc dev Array[m] U8 | ini >= m} * Int[m] * Int * Int * Int * Int) : Int =
  let (b, «%0») = a
  let (mv, «%1») = «%0»
  let (o, «%2») = «%1»
  let (n, «%3») = «%2»
  let (v, ok) = «%3»
  if n = 0 then
    ret ok
  else
    let j = bits wsub n 1
    let «%4» = o + j
    let kn = nameI «%4»
    iflt kn < mv as i then
      let p = b[i]
      let «%5» = bits and v 255
      let «%6» = cvt U8 «%5»
      let «%7» = store p «%6»
      let «%8» = bits shr v 8
      let «%9» = («%8», ok)
      let «%10» = (j, «%9»)
      let «%11» = (o, «%10»)
      let «%12» = (mv, «%11»)
      let «%13» = (b, «%12»)
      tail dWBE{m}(«%13»)
    else
      ret 0

def dCopy{m}(a : {Loc dev Array[m] U8 | ini >= m} * Int[m] * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (b, «%0») = a
  let (mv, «%1») = «%0»
  let (f, «%2») = «%1»
  let (ok, «%3») = «%2»
  let (k, «%4») = «%3»
  let (e, «%5») = «%4»
  let (base, sum) = «%5»
  let «%6» = (k, e)
  let «%7» = below(«%6»)
  if «%7» = 1 then
    let «%8» = (f, k)
    let «%9» = rd8(«%8»)
    let (f1, «%10») = «%9»
    let (r, x) = «%10»
    let «%11» = base + k
    let kn = nameI «%11»
    iflt kn < mv as i then
      let p = b[i]
      let «%12» = bits and x 255
      let «%13» = cvt U8 «%12»
      let «%14» = store p «%13»
      let «%15» = bits and k 1
      let «%16» = bits xor «%15» 1
      let «%17» = bits shl «%16» 3
      let w = bits shl x «%17»
      let «%18» = bits and ok r
      let «%19» = k + 1
      let «%20» = sum + w
      let «%21» = (base, «%20»)
      let «%22» = (e, «%21»)
      let «%23» = («%19», «%22»)
      let «%24» = («%18», «%23»)
      let «%25» = (f1, «%24»)
      let «%26» = (mv, «%25»)
      let «%27» = (b, «%26»)
      tail dCopy{m}(«%27»)
    else
      let «%12» = (0, sum)
      let «%13» = (f1, «%12»)
      ret «%13»
  else
    let «%8» = (ok, sum)
    let «%9» = (f, «%8»)
    ret «%9»

def dStatus(a : Int * Int) : Int =
  let (ok, r) = a
  if r = 0 then
    ret 50
  else
    if ok = 0 then
      ret 46
    else
      ret 0

def echoCheck(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (g, ip) = a
  let «%0» = (g, 1)
  let «%1» = ipCheck(«%0»)
  let (g1, vi) = «%1»
  if vi = 0 then
    let «%2» = (30, 4)
    let «%3» = (g1, «%2»)
    let «%4» = rdBE(«%3»)
    let (g2, «%5») = «%4»
    let (k2, di) = «%5»
    let «%6» = (16, 2)
    let «%7» = (g2, «%6»)
    let «%8» = rdBE(«%7»)
    let (g3, «%9») = «%8»
    let (k3, tot) = «%9»
    let «%10» = bits and k2 k3
    if «%10» = 0 then
      let «%11» = (g3, 50)
      ret «%11»
    else
      if di = ip then
        let «%11» = (tot, 28)
        let «%12» = below(«%11»)
        if «%12» = 1 then
          let «%13» = (g3, 30)
          ret «%13»
        else
          let «%13» = tot + 14
          let «%14» = (g3, «%13»)
          tail echoSum(«%14»)
      else
        let «%11» = (g3, 35)
        ret «%11»
  else
    let «%2» = (g1, vi)
    ret «%2»

def echoSum(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (g, e) = a
  let «%0» = (34, e)
  let «%1» = (g, «%0»)
  let «%2» = csumR(«%1»)
  let (g1, «%3») = «%2»
  let (k1, c) = «%3»
  let «%4» = (34, 2)
  let «%5» = (g1, «%4»)
  let «%6» = rdBE(«%5»)
  let (g2, «%7») = «%6»
  let (k2, tc) = «%7»
  let «%8» = bits and k1 k2
  if «%8» = 0 then
    let «%9» = (g2, 50)
    ret «%9»
  else
    if c = 0 then
      if tc = 2048 then
        let «%9» = (g2, 0)
        ret «%9»
      else
        let «%9» = (g2, 31)
        ret «%9»
    else
      let «%9» = (g2, 32)
      ret «%9»

def devArp{m}(a : {Loc dev Array[m] U8 | ini >= m} * Int[m] * Int * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (b, «%0») = a
  let (mv, «%1») = «%0»
  let (base, «%2») = «%1»
  let (g, «%3») = «%2»
  let (mac, ip) = «%3»
  let «%4» = (22, 6)
  let «%5» = (g, «%4»)
  let «%6» = rdBE(«%5»)
  let (g1, «%7») = «%6»
  let (k1, sha) = «%7»
  let «%8» = (28, 4)
  let «%9» = (g1, «%8»)
  let «%10» = rdBE(«%9»)
  let (g2, «%11») = «%10»
  let (k2, spa) = «%11»
  let «%12» = (sha, 1)
  let «%13» = (6, «%12»)
  let «%14» = (base, «%13»)
  let «%15» = (mv, «%14»)
  let «%16» = (b, «%15»)
  let o1 = dWBE{m}(«%16»)
  let «%17» = base + 6
  let «%18» = (mac, o1)
  let «%19» = (6, «%18»)
  let «%20» = («%17», «%19»)
  let «%21» = (mv, «%20»)
  let «%22» = (b, «%21»)
  let o2 = dWBE{m}(«%22»)
  let «%23» = base + 12
  let «%24» = (2054, o2)
  let «%25» = (2, «%24»)
  let «%26» = («%23», «%25»)
  let «%27» = (mv, «%26»)
  let «%28» = (b, «%27»)
  let o3 = dWBE{m}(«%28»)
  let «%29» = base + 14
  let «%30» = (290271170658306, o3)
  let «%31» = (8, «%30»)
  let «%32» = («%29», «%31»)
  let «%33» = (mv, «%32»)
  let «%34» = (b, «%33»)
  let o4 = dWBE{m}(«%34»)
  let «%35» = base + 22
  let «%36» = (mac, o4)
  let «%37» = (6, «%36»)
  let «%38» = («%35», «%37»)
  let «%39» = (mv, «%38»)
  let «%40» = (b, «%39»)
  let o5 = dWBE{m}(«%40»)
  let «%41» = base + 28
  let «%42» = (ip, o5)
  let «%43» = (4, «%42»)
  let «%44» = («%41», «%43»)
  let «%45» = (mv, «%44»)
  let «%46» = (b, «%45»)
  let o6 = dWBE{m}(«%46»)
  let «%47» = base + 32
  let «%48» = (sha, o6)
  let «%49» = (6, «%48»)
  let «%50» = («%47», «%49»)
  let «%51» = (mv, «%50»)
  let «%52» = (b, «%51»)
  let o7 = dWBE{m}(«%52»)
  let «%53» = base + 38
  let «%54» = (spa, o7)
  let «%55» = (4, «%54»)
  let «%56» = («%53», «%55»)
  let «%57» = (mv, «%56»)
  let «%58» = (b, «%57»)
  let o8 = dWBE{m}(«%58»)
  let «%59» = bits and k1 k2
  let «%60» = (o8, «%59»)
  let «%61» = dStatus(«%60»)
  let «%62» = («%61», 42)
  let «%63» = (g2, «%62»)
  ret «%63»

def devEcho{m}(a : {Loc dev Array[m] U8 | ini >= m} * Int[m] * Int * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (b, «%0») = a
  let (mv, «%1») = «%0»
  let (base, «%2») = «%1»
  let (g, «%3») = «%2»
  let (mac, ip) = «%3»
  let «%4» = (16, 2)
  let «%5» = (g, «%4»)
  let «%6» = rdBE(«%5»)
  let (g1, «%7») = «%6»
  let (k1, tot) = «%7»
  let «%8» = (mac, ip)
  let «%9» = (g1, «%8»)
  let «%10» = (base, «%9»)
  let «%11» = (mv, «%10»)
  let «%12» = (b, «%11»)
  let «%13» = devIp{m}(«%12»)
  let (g2, «%14») = «%13»
  let (o, r) = «%14»
  let e = tot + 14
  let «%15» = (base, 0)
  let «%16» = (e, «%15»)
  let «%17» = (38, «%16»)
  let «%18» = (o, «%17»)
  let «%19» = (g2, «%18»)
  let «%20» = (mv, «%19»)
  let «%21» = (b, «%20»)
  let «%22» = dCopy{m}(«%21»)
  let (g3, «%23») = «%22»
  let (o3, s) = «%23»
  let «%24» = base + 34
  let «%25» = (0, o3)
  let «%26» = (2, «%25»)
  let «%27» = («%24», «%26»)
  let «%28» = (mv, «%27»)
  let «%29» = (b, «%28»)
  let o4 = dWBE{m}(«%29»)
  let «%30» = base + 36
  let «%31» = dSum(s)
  let «%32» = («%31», o4)
  let «%33» = (2, «%32»)
  let «%34» = («%30», «%33»)
  let «%35» = (mv, «%34»)
  let «%36» = (b, «%35»)
  let o5 = dWBE{m}(«%36»)
  let «%37» = bits and k1 r
  let «%38» = (o5, «%37»)
  let «%39» = dStatus(«%38»)
  let «%40» = («%39», e)
  let «%41» = (g3, «%40»)
  ret «%41»

def devIp{m}(a : {Loc dev Array[m] U8 | ini >= m} * Int[m] * Int * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (b, «%0») = a
  let (mv, «%1») = «%0»
  let (base, «%2») = «%1»
  let (g, «%3») = «%2»
  let (mac, ip) = «%3»
  let «%4» = (6, 6)
  let «%5» = (g, «%4»)
  let «%6» = rdBE(«%5»)
  let (g1, «%7») = «%6»
  let (k1, sm) = «%7»
  let «%8» = (14, 8)
  let «%9» = (g1, «%8»)
  let «%10» = rdBE(«%9»)
  let (g2, «%11») = «%10»
  let (k2, w14) = «%11»
  let «%12» = (26, 4)
  let «%13» = (g2, «%12»)
  let «%14» = rdBE(«%13»)
  let (g3, «%15») = «%14»
  let (k3, si) = «%15»
  let «%16» = dWords4(w14)
  let «%17» = «%16» + 16385
  let «%18» = dWords2(ip)
  let «%19» = «%17» + «%18»
  let «%20» = dWords2(si)
  let hs = «%19» + «%20»
  let «%21» = (sm, 1)
  let «%22» = (6, «%21»)
  let «%23» = (base, «%22»)
  let «%24» = (mv, «%23»)
  let «%25» = (b, «%24»)
  let o1 = dWBE{m}(«%25»)
  let «%26» = base + 6
  let «%27» = (mac, o1)
  let «%28» = (6, «%27»)
  let «%29» = («%26», «%28»)
  let «%30» = (mv, «%29»)
  let «%31» = (b, «%30»)
  let o2 = dWBE{m}(«%31»)
  let «%32» = base + 12
  let «%33» = (2048, o2)
  let «%34» = (2, «%33»)
  let «%35» = («%32», «%34»)
  let «%36» = (mv, «%35»)
  let «%37» = (b, «%36»)
  let o3 = dWBE{m}(«%37»)
  let «%38» = base + 14
  let «%39» = (w14, o3)
  let «%40» = (8, «%39»)
  let «%41» = («%38», «%40»)
  let «%42» = (mv, «%41»)
  let «%43» = (b, «%42»)
  let o4 = dWBE{m}(«%43»)
  let «%44» = base + 22
  let «%45» = (16385, o4)
  let «%46» = (2, «%45»)
  let «%47» = («%44», «%46»)
  let «%48» = (mv, «%47»)
  let «%49» = (b, «%48»)
  let o5 = dWBE{m}(«%49»)
  let «%50» = base + 24
  let «%51» = dSum(hs)
  let «%52» = («%51», o5)
  let «%53» = (2, «%52»)
  let «%54» = («%50», «%53»)
  let «%55» = (mv, «%54»)
  let «%56» = (b, «%55»)
  let o6 = dWBE{m}(«%56»)
  let «%57» = base + 26
  let «%58» = (ip, o6)
  let «%59» = (4, «%58»)
  let «%60» = («%57», «%59»)
  let «%61» = (mv, «%60»)
  let «%62» = (b, «%61»)
  let o7 = dWBE{m}(«%62»)
  let «%63» = base + 30
  let «%64» = (si, o7)
  let «%65» = (4, «%64»)
  let «%66» = («%63», «%65»)
  let «%67» = (mv, «%66»)
  let «%68» = (b, «%67»)
  let o8 = dWBE{m}(«%68»)
  let «%69» = bits and k1 k2
  let «%70» = bits and «%69» k3
  let «%71» = (o8, «%70»)
  let «%72» = (g3, «%71»)
  ret «%72»

def txRing(u : Unit) : Int =
  ret 3

def rxRing(u : Unit) : Int =
  ret 15

def myIp(u : Unit) : Int =
  ret 167772687

def peerIp(u : Unit) : Int =
  ret 167772674

def maxReplies(u : Unit) : Int =
  ret 1000

def servePolls(u : Unit) : Int =
  ret 240

def startReset(u : Unit) : Int =
  ret 1

def linkWaitAn(u : Unit) : Int =
  ret 1

def oTag(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (o, «%0») = a
  let (k, t) = «%0»
  if t = 0 then
    let «%1» = (o, k)
    ret «%1»
  else
    let «%1» = bits and t 255
    let «%2» = (k, «%1»)
    let «%3» = (o, «%2»)
    let «%4» = oPut(«%3»)
    let (o1, k1) = «%4»
    let «%5» = bits shr t 8
    let «%6» = (k1, «%5»)
    let «%7» = (o1, «%6»)
    tail oTag(«%7»)

def hexDigit(d : Int) : Int =
  let «%0» = (d, 10)
  let «%1» = below(«%0»)
  if «%1» = 1 then
    let «%2» = d + 48
    ret «%2»
  else
    let «%2» = d + 87
    ret «%2»

def oNib(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (o, «%0») = a
  let (k, «%1») = «%0»
  let (v, n) = «%1»
  if n = 0 then
    let «%2» = (o, k)
    ret «%2»
  else
    let m = bits wsub n 1
    let «%2» = bits shl m 2
    let «%3» = bits shr v «%2»
    let «%4» = bits and «%3» 15
    let «%5» = hexDigit(«%4»)
    let «%6» = (k, «%5»)
    let «%7» = (o, «%6»)
    let «%8» = oPut(«%7»)
    let (o1, k1) = «%8»
    let «%9» = (v, m)
    let «%10» = (k1, «%9»)
    let «%11» = (o1, «%10»)
    tail oNib(«%11»)

def oField(a : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (o, «%0») = a
  let (k, «%1») = «%0»
  let (v, n) = «%1»
  if n = 0 then
    let «%2» = (o, k)
    ret «%2»
  else
    let «%2» = (k, 32)
    let «%3» = (o, «%2»)
    let «%4» = oPut(«%3»)
    let (o1, k1) = «%4»
    let «%5» = (v, n)
    let «%6» = (k1, «%5»)
    let «%7» = (o1, «%6»)
    tail oNib(«%7»)

def pLine(a : Int * Int * Int * Int * Int) : Unit =
  let (t, «%0») = a
  let (v1, «%1») = «%0»
  let (n1, «%2») = «%1»
  let (v2, n2) = «%2»
  let «%3» = newOut(48)
  let «%4» = (1, t)
  let «%5» = («%3», «%4»)
  let «%6» = oTag(«%5»)
  let (o, k) = «%6»
  let «%7» = (v1, n1)
  let «%8» = (k, «%7»)
  let «%9» = (o, «%8»)
  let «%10» = oField(«%9»)
  let (o1, k1) = «%10»
  let «%11» = (v2, n2)
  let «%12» = (k1, «%11»)
  let «%13» = (o1, «%12»)
  let «%14» = oField(«%13»)
  let (o2, k2) = «%14»
  let «%15» = (k2, 10)
  let «%16» = (o2, «%15»)
  let «%17» = oPut(«%16»)
  let (o3, k3) = «%17»
  let «%18» = (o3, k3)
  tail flushK(«%18»)

def pText(a : Int * Int * Int) : Unit =
  let (t1, «%0») = a
  let (t2, t3) = «%0»
  let «%1» = newOut(32)
  let «%2» = (1, t1)
  let «%3» = («%1», «%2»)
  let «%4» = oTag(«%3»)
  let (o, k) = «%4»
  let «%5» = (k, t2)
  let «%6» = (o, «%5»)
  let «%7» = oTag(«%6»)
  let (o1, k1) = «%7»
  let «%8» = (k1, t3)
  let «%9» = (o1, «%8»)
  let «%10» = oTag(«%9»)
  let (o2, k2) = «%10»
  let «%11» = (k2, 10)
  let «%12» = (o2, «%11»)
  let «%13» = oPut(«%12»)
  let (o3, k3) = «%13»
  let «%14» = (o3, k3)
  tail flushK(«%14»)

def fail(c : Int) : Int =
  let «%0» = (0, 0)
  let «%1» = (2, «%0»)
  let «%2» = (c, «%1»)
  let «%3» = (7500389, «%2»)
  let «%4» = pLine(«%3»)
  ret c

def flagWait{d}(a : Dev[d] * Reg[d, 32, rw] * Int * Int) : Reg[d, 32, rw] * Int * Int =
  let (dv, «%0») = a
  let (r, «%1») = «%0»
  let (want, n) = «%1»
  let «%2» = (dv, r)
  let rr1 = mmioReadD[d, 32, rw, acq] «%2»
  let (r1, x) = rr1
  let v = toInt x
  let «%3» = bits shr v 31
  if «%3» = want then
    let «%4» = (v, 1)
    let «%5» = (r1, «%4»)
    ret «%5»
  else
    if n = 0 then
      let «%4» = (v, 0)
      let «%5» = (r1, «%4»)
      ret «%5»
    else
      let «%4» = bits wsub n 1
      let «%5» = (want, «%4»)
      let «%6» = (r1, «%5»)
      let «%7» = (dv, «%6»)
      tail flagWait{d}(«%7»)

def eriRead{d}(a : Dev[d] * Reg[d, 32, rw] * Reg[d, 32, rw] * Int) : Reg[d, 32, rw] * Reg[d, 32, rw] * Int * Int =
  let (dv, «%0») = a
  let (dr, «%1») = «%0»
  let (ar, addr) = «%1»
  let «%2» = bits or 61440 addr
  let «%3» = cvt U32 «%2»
  let «%4» = (ar, «%3»)
  let «%5» = (dv, «%4»)
  let ar1 = mmioWriteD[d, 32, rw, rel] «%5»
  let «%6» = (1, 1000)
  let «%7» = (ar1, «%6»)
  let «%8» = (dv, «%7»)
  let «%9» = flagWait{d}(«%8»)
  let (ar2, «%10») = «%9»
  let (v, ok) = «%10»
  if ok = 1 then
    let «%11» = (dv, dr)
    let rr2 = mmioReadD[d, 32, rw, acq] «%11»
    let (dr1, x) = rr2
    let «%12» = toInt x
    let «%13» = («%12», 1)
    let «%14» = (ar2, «%13»)
    let «%15» = (dr1, «%14»)
    ret «%15»
  else
    let «%11» = (0, 0)
    let «%12» = (ar2, «%11»)
    let «%13» = (dr, «%12»)
    ret «%13»

def phyRead{d}(a : Dev[d] * Reg[d, 32, rw] * Int) : Reg[d, 32, rw] * Int * Int =
  let (dv, «%0») = a
  let (g, reg) = «%0»
  let cmd = bits shl reg 15
  let «%1» = cvt U32 cmd
  let «%2» = (g, «%1»)
  let «%3» = (dv, «%2»)
  let g1 = mmioWriteD[d, 32, rw, rel] «%3»
  let «%4» = (1, 1000)
  let «%5» = (g1, «%4»)
  let «%6» = (dv, «%5»)
  let «%7» = flagWait{d}(«%6»)
  let (g2, «%8») = «%7»
  let (v, ok) = «%8»
  if ok = 1 then
    let «%9» = bits and v 2147418112
    if «%9» = cmd then
      let «%10» = bits and v 65535
      let «%11» = («%10», 1)
      let «%12» = (g2, «%11»)
      ret «%12»
    else
      let «%10» = (0, 0)
      let «%11» = (g2, «%10»)
      ret «%11»
  else
    let «%9» = (0, 0)
    let «%10» = (g2, «%9»)
    ret «%10»

def phyWrite{d}(a : Dev[d] * Reg[d, 32, rw] * Int * Int) : Reg[d, 32, rw] * Int =
  let (dv, «%0») = a
  let (g, «%1») = «%0»
  let (reg, x) = «%1»
  let «%2» = bits shl reg 15
  let «%3» = bits or «%2» x
  let «%4» = bits or 2147483648 «%3»
  let «%5» = cvt U32 «%4»
  let «%6» = (g, «%5»)
  let «%7» = (dv, «%6»)
  let g1 = mmioWriteD[d, 32, rw, rel] «%7»
  let «%8» = (0, 1000)
  let «%9» = (g1, «%8»)
  let «%10» = (dv, «%9»)
  let «%11» = flagWait{d}(«%10»)
  let (g2, «%12») = «%11»
  let (v, ok) = «%12»
  let «%13» = (g2, ok)
  ret «%13»

def sOut(a : (exists a. Dev[a] * Int) * Unit) : (exists a. Dev[a] * Int) * Unit =
  ret a

def sFail{d}(a : Dev[d] * Int) : (exists a. Dev[a] * Int) * Unit =
  let (dv, c) = a
  let «%0» = (dv, c)
  let «%1» = pack «%0» at d : exists a. Dev[a] * Int
  let «%2» = («%1», ())
  tail sOut(«%2»)

def waitReset{d}(a : Dev[d] * Reg[d, 8, rw] * Int) : Reg[d, 8, rw] * Int =
  let (dv, «%0») = a
  let (c, n) = «%0»
  let «%1» = (dv, c)
  let rr3 = mmioReadD[d, 8, rw, acq] «%1»
  let (c1, x) = rr3
  let v = toInt x
  if v = 255 then
    let «%2» = (c1, 2)
    ret «%2»
  else
    let «%2» = bits and v 16
    if «%2» = 0 then
      let «%3» = (c1, 1)
      ret «%3»
    else
      if n = 0 then
        let «%3» = (c1, 0)
        ret «%3»
      else
        let «%3» = bits wsub n 1
        let «%4» = (c1, «%3»)
        let «%5» = (dv, «%4»)
        tail waitReset{d}(«%5»)

def first(a : Int * Int) : Int =
  let (x, y) = a
  if x = 0 then
    ret y
  else
    ret x

def phyRstWait{d}(a : Dev[d] * Reg[d, 32, rw] * Int) : Reg[d, 32, rw] * Int * Int =
  let (dv, «%0») = a
  let (g, n) = «%0»
  let «%1» = (g, 41984)
  let «%2» = (dv, «%1»)
  let «%3» = phyRead{d}(«%2»)
  let (g1, «%4») = «%3»
  let (v, ok) = «%4»
  if ok = 0 then
    let «%5» = (v, 0)
    let «%6» = (g1, «%5»)
    ret «%6»
  else
    let «%5» = bits and v 32768
    if «%5» = 0 then
      let «%6» = (v, 1)
      let «%7» = (g1, «%6»)
      ret «%7»
    else
      if n = 0 then
        let «%6» = (v, 0)
        let «%7» = (g1, «%6»)
        ret «%7»
      else
        let «%6» = bits wsub n 1
        let «%7» = (g1, «%6»)
        let «%8» = (dv, «%7»)
        tail phyRstWait{d}(«%8»)

def phyReset{d}(a : Dev[d] * Reg[d, 32, rw]) : Reg[d, 32, rw] * Int * Int =
  let (dv, g) = a
  let «%0» = (41984, 32768)
  let «%1» = (g, «%0»)
  let «%2» = (dv, «%1»)
  let «%3» = phyWrite{d}(«%2»)
  let (g1, wok) = «%3»
  if wok = 0 then
    let «%4» = (0, 0)
    let «%5» = (g1, «%4»)
    ret «%5»
  else
    let «%4» = (g1, 100000)
    let «%5» = (dv, «%4»)
    tail phyRstWait{d}(«%5»)

def startRst{d}(a : Dev[d] * Reg[d, 32, rw]) : Reg[d, 32, rw] * Int =
  let (dv, g) = a
  let «%0» = startReset(())
  if «%0» = 1 then
    let «%1» = (dv, g)
    let «%2» = phyReset{d}(«%1»)
    let (g1, «%3») = «%2»
    let (b, ok) = «%3»
    let «%4» = (0, 0)
    let «%5» = (4, «%4»)
    let «%6» = (b, «%5»)
    let «%7» = (128039190620272, «%6»)
    let «%8» = pLine(«%7»)
    if ok = 1 then
      let «%9» = (g1, 0)
      ret «%9»
    else
      let «%9» = (g1, 56)
      ret «%9»
  else
    let «%1» = (g, 0)
    ret «%1»

def macOcpRead{d}(a : Dev[d] * Reg[d, 32, rw] * Int) : Reg[d, 32, rw] * Int =
  let (dv, «%0») = a
  let (o, reg) = «%0»
  let «%1» = bits shl reg 15
  let «%2» = cvt U32 «%1»
  let «%3» = (o, «%2»)
  let «%4» = (dv, «%3»)
  let o1 = mmioWriteD[d, 32, rw, rel] «%4»
  let «%5» = (dv, o1)
  let rr39 = mmioReadD[d, 32, rw, acq] «%5»
  let (o2, x) = rr39
  let «%6» = toInt x
  let «%7» = bits and «%6» 65535
  let «%8» = (o2, «%7»)
  ret «%8»

def macOcpWrite{d}(a : Dev[d] * Reg[d, 32, rw] * Int * Int) : Reg[d, 32, rw] =
  let (dv, «%0») = a
  let (o, «%1») = «%0»
  let (reg, v) = «%1»
  let «%2» = bits shl reg 15
  let «%3» = bits or «%2» v
  let «%4» = bits or 2147483648 «%3»
  let «%5» = cvt U32 «%4»
  let «%6» = (o, «%5»)
  let «%7» = (dv, «%6»)
  let o1 = mmioWriteD[d, 32, rw, rel] «%7»
  ret o1

def «takeBack»{d}(a : Dev[d] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 16, rw]) : Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 16, rw] =
  let (dv, «%0») = a
  let (misc, «%1») = «%0»
  let (cmd, «%2») = «%1»
  let (o, is) = «%2»
  let «%3» = startReset(())
  if «%3» = 1 then
    let «%4» = (dv, misc)
    let rr40 = mmioReadD[d, 32, rw, acq] «%4»
    let (misc1, xm) = rr40
    let «%5» = toInt xm
    let «%6» = bits or «%5» 524288
    let «%7» = cvt U32 «%6»
    let «%8» = (misc1, «%7»)
    let «%9» = (dv, «%8»)
    let misc2 = mmioWriteD[d, 32, rw, rel] «%9»
    let «%10» = (dv, cmd)
    let rr41 = mmioReadD[d, 8, rw, acq] «%10»
    let (cmd1, xc) = rr41
    let «%11» = toInt xc
    let «%12» = bits and «%11» 243
    let «%13» = cvt U8 «%12»
    let «%14» = (cmd1, «%13»)
    let «%15» = (dv, «%14»)
    let cmd2 = mmioWriteD[d, 8, rw, rel] «%15»
    let «%16» = takePolls(())
    let «%17» = (is, «%16»)
    let «%18» = (dv, «%17»)
    let is1 = gap{d}(«%18»)
    let «%19» = (28548142444602209, 0)
    let «%20» = (7310026594510529389, «%19»)
    let «%21» = pText(«%20»)
    let «%22» = (o, 59614)
    let «%23» = (dv, «%22»)
    let «%24» = macOcpRead{d}(«%23»)
    let (o1, v0) = «%24»
    let «%25» = (0, 0)
    let «%26» = (4, «%25»)
    let «%27» = (v0, «%26»)
    let «%28» = (812671855, «%27»)
    let «%29» = pLine(«%28»)
    let «%30» = bits and v0 49151
    let «%31» = (59614, «%30»)
    let «%32» = (o1, «%31»)
    let «%33» = (dv, «%32»)
    let o2 = macOcpWrite{d}(«%33»)
    let «%34» = llPolls(())
    let «%35» = (is1, «%34»)
    let «%36» = (dv, «%35»)
    let is2 = gap{d}(«%36»)
    let «%37» = (o2, 59614)
    let «%38» = (dv, «%37»)
    let «%39» = macOcpRead{d}(«%38»)
    let (o3, v1) = «%39»
    let «%40» = bits or v1 32768
    let «%41» = (59614, «%40»)
    let «%42» = (o3, «%41»)
    let «%43» = (dv, «%42»)
    let o4 = macOcpWrite{d}(«%43»)
    let «%44» = llPolls(())
    let «%45» = (is2, «%44»)
    let «%46» = (dv, «%45»)
    let is3 = gap{d}(«%46»)
    let «%47» = (o4, 59614)
    let «%48» = (dv, «%47»)
    let «%49» = macOcpRead{d}(«%48»)
    let (o5, v2) = «%49»
    let «%50» = (v2, 4)
    let «%51» = (4, «%50»)
    let «%52» = (v1, «%51»)
    let «%53» = (829449071, «%52»)
    let «%54» = pLine(«%53»)
    let «%55» = (o5, is3)
    let «%56» = (cmd2, «%55»)
    let «%57» = (misc2, «%56»)
    ret «%57»
  else
    let «%4» = (o, is)
    let «%5» = (cmd, «%4»)
    let «%6» = (misc, «%5»)
    ret «%6»

def gateOff{d}(a : Dev[d] * Reg[d, 32, rw]) : Reg[d, 32, rw] =
  let (dv, misc) = a
  let «%0» = startReset(())
  if «%0» = 1 then
    let «%1» = (dv, misc)
    let rr42 = mmioReadD[d, 32, rw, acq] «%1»
    let (misc1, xm) = rr42
    let «%2» = toInt xm
    let «%3» = bits and «%2» 4294443007
    let «%4» = cvt U32 «%3»
    let «%5» = (misc1, «%4»)
    let «%6» = (dv, «%5»)
    let misc2 = mmioWriteD[d, 32, rw, rel] «%6»
    let «%7» = (dv, misc2)
    let rr43 = mmioReadD[d, 32, rw, acq] «%7»
    let (misc3, xn) = rr43
    let «%8» = toInt xn
    let «%9» = (0, 0)
    let «%10» = (8, «%9»)
    let «%11» = («%8», «%10»)
    let «%12» = (212121905517, «%11»)
    let «%13» = pLine(«%12»)
    ret misc3
  else
    ret misc

def startState{d}(a : Dev[d] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, ro]) : Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, ro] =
  let (dv, «%0») = a
  let (g, «%1») = «%0»
  let (cmd, phs) = «%1»
  let «%2» = (g, 41984)
  let «%3» = (dv, «%2»)
  let «%4» = phyRead{d}(«%3»)
  let (g1, «%5») = «%4»
  let (bmcr, ok1) = «%5»
  let «%6» = (g1, 41986)
  let «%7» = (dv, «%6»)
  let «%8» = phyRead{d}(«%7»)
  let (g2, «%9») = «%8»
  let (bmsr, ok2) = «%9»
  let «%10» = (g2, 41992)
  let «%11» = (dv, «%10»)
  let «%12» = phyRead{d}(«%11»)
  let (g3, «%13») = «%12»
  let (anar, ok3) = «%13»
  let «%14» = (g3, 41994)
  let «%15» = (dv, «%14»)
  let «%16» = phyRead{d}(«%15»)
  let (g4, «%17») = «%16»
  let (anlp, ok4) = «%17»
  let «%18» = (anlp, 4)
  let «%19» = (4, «%18»)
  let «%20» = (anar, «%19»)
  let «%21» = (4, «%20»)
  let «%22» = (bmsr, «%21»)
  let «%23» = (4, «%22»)
  let «%24» = (bmcr, «%23»)
  let «%25» = (53276693329011, «%24»)
  let «%26» = pLine4(«%25»)
  let «%27» = (g4, 42002)
  let «%28» = (dv, «%27»)
  let «%29» = phyRead{d}(«%28»)
  let (g5, «%30») = «%29»
  let (gbcr, ok5) = «%30»
  let «%31» = (g5, 42004)
  let «%32» = (dv, «%31»)
  let «%33» = phyRead{d}(«%32»)
  let (g6, «%34») = «%33»
  let (gbsr, ok6) = «%34»
  let «%35» = (g6, 42046)
  let «%36» = (dv, «%35»)
  let «%37» = phyRead{d}(«%36»)
  let (g7, «%38») = «%37»
  let (pg, ok7) = «%38»
  let «%39» = (0, 0)
  let «%40» = (4, «%39»)
  let «%41» = (pg, «%40»)
  let «%42» = (4, «%41»)
  let «%43» = (gbsr, «%42»)
  let «%44» = (4, «%43»)
  let «%45» = (gbcr, «%44»)
  let «%46» = (54376204956787, «%45»)
  let «%47» = pLine4(«%46»)
  let «%48» = (dv, cmd)
  let rr36 = mmioReadD[d, 8, rw, acq] «%48»
  let (cmd1, xc) = rr36
  let «%49» = (dv, phs)
  let rr37 = mmioReadD[d, 8, ro, acq] «%49»
  let (phs1, xp) = rr37
  let «%50» = toInt xc
  let «%51» = toInt xp
  let «%52» = («%51», 2)
  let «%53» = (2, «%52»)
  let «%54» = («%50», «%53»)
  let «%55» = (55475716584563, «%54»)
  let «%56» = pLine(«%55»)
  let «%57» = (cmd1, phs1)
  let «%58» = (g7, «%57»)
  ret «%58»

def phyUp{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (im, «%2») = «%1»
  let (is, «%3») = «%2»
  let (g0, «%4») = «%3»
  let (cmd, «%5») = «%4»
  let (txc, «%6») = «%5»
  let (cal, «%7») = «%6»
  let (cah, st) = «%7»
  let «%8» = (dv, g0)
  let «%9» = startRst{d}(«%8»)
  let (g, sr) = «%9»
  let «%10» = (g, 41984)
  let «%11» = (dv, «%10»)
  let «%12» = phyRead{d}(«%11»)
  let (g1, «%13») = «%12»
  let (bmcr, ok) = «%13»
  if ok = 0 then
    let «%14» = (dv, 7)
    tail sFail{d}(«%14»)
  else
    if sr = 56 then
      let «%14» = (dv, 56)
      tail sFail{d}(«%14»)
    else
      let «%14» = (st, bmcr)
      let «%15» = (cah, «%14»)
      let «%16» = (cal, «%15»)
      let «%17» = (txc, «%16»)
      let «%18» = (cmd, «%17»)
      let «%19» = (g1, «%18»)
      let «%20» = (is, «%19»)
      let «%21» = (im, «%20»)
      let «%22» = (tp, «%21»)
      let «%23» = (dv, «%22»)
      tail phyUp2{d}(«%23»)

def phyUp2{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * Int) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (im, «%2») = «%1»
  let (is, «%3») = «%2»
  let (g1, «%4») = «%3»
  let (cmd, «%5») = «%4»
  let (txc, «%6») = «%5»
  let (cal, «%7») = «%6»
  let (cah, «%8») = «%7»
  let (st, bmcr) = «%8»
  if bmcr = 65535 then
    let «%9» = (dv, 10)
    tail sFail{d}(«%9»)
  else
    let «%9» = bits and bmcr 62463
    let nb = bits or «%9» 4608
    let «%10» = (41984, nb)
    let «%11» = (g1, «%10»)
    let «%12» = (dv, «%11»)
    let «%13» = phyWrite{d}(«%12»)
    let (g2, wok) = «%13»
    if wok = 0 then
      let «%14» = (dv, 9)
      tail sFail{d}(«%14»)
    else
      let «%14» = cvt U16 47
      let «%15» = (im, «%14»)
      let «%16» = (dv, «%15»)
      let im1 = mmioWriteD[d, 16, rw, rel] «%16»
      let «%17» = linkWaitAn(())
      if «%17» = 1 then
        let «%18» = linkPolls(())
        let «%19» = («%18», 255)
        let «%20» = (st, «%19»)
        let «%21» = (cah, «%20»)
        let «%22» = (cal, «%21»)
        let «%23» = (txc, «%22»)
        let «%24» = (cmd, «%23»)
        let «%25» = (g2, «%24»)
        let «%26» = (is, «%25»)
        let «%27» = (tp, «%26»)
        let «%28» = (dv, «%27»)
        tail loop{d}(«%28»)
      else
        let «%18» = linkPolls(())
        let «%19» = («%18», 0)
        let «%20» = (st, «%19»)
        let «%21» = (cah, «%20»)
        let «%22» = (cal, «%21»)
        let «%23» = (txc, «%22»)
        let «%24» = (cmd, «%23»)
        let «%25» = (g2, «%24»)
        let «%26» = (is, «%25»)
        let «%27» = (tp, «%26»)
        let «%28» = (dv, «%27»)
        tail loop{d}(«%28»)

def phyId{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (im, «%2») = «%1»
  let (is, «%3») = «%2»
  let (g, «%4») = «%3»
  let (cmd, «%5») = «%4»
  let (txc, «%6») = «%5»
  let (cal, «%7») = «%6»
  let (cah, st) = «%7»
  let «%8» = (g, 41988)
  let «%9» = (dv, «%8»)
  let «%10» = phyRead{d}(«%9»)
  let (g1, «%11») = «%10»
  let (i1, ok1) = «%11»
  let «%12» = (g1, 41990)
  let «%13» = (dv, «%12»)
  let «%14» = phyRead{d}(«%13»)
  let (g2, «%15») = «%14»
  let (i2, ok2) = «%15»
  let «%16» = bits and ok1 ok2
  if «%16» = 0 then
    let «%17» = (dv, 7)
    tail sFail{d}(«%17»)
  else
    let «%17» = (i2, 4)
    let «%18» = (4, «%17»)
    let «%19» = (i1, «%18»)
    let «%20» = (7956592, «%19»)
    let «%21» = pLine(«%20»)
    let «%22» = (i1, i2)
    let «%23» = phyIdOk(«%22»)
    if «%23» = 1 then
      let «%24» = (cah, st)
      let «%25» = (cal, «%24»)
      let «%26» = (txc, «%25»)
      let «%27» = (cmd, «%26»)
      let «%28» = (g2, «%27»)
      let «%29» = (is, «%28»)
      let «%30» = (im, «%29»)
      let «%31» = (tp, «%30»)
      let «%32» = (dv, «%31»)
      tail phyId2{d}(«%32»)
    else
      let «%24» = (dv, 8)
      tail sFail{d}(«%24»)

def phyId2{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) : (exists a. Dev[a] * Int) * Unit =
  tail phyUp{d}(a)

def ringEnd{n}(a : {Loc dev Array[4*n + 4] U32 | ini >= 4*n + 4} * Int[n + 1] * Int) : Int =
  let (d, «%0») = a
  let (sv, k0) = «%0»
  let k = nameI k0
  iflt k < sv as e then
    let e2 = e + e
    let e4 = e2 + e2
    let p0 = d[e4]
    let «%1» = cvt U32 1073741824
    let «%2» = store p0 «%1»
    ret 0
  else
    ret 39

def macs{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int))) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (im, «%2») = «%1»
  let (is, «%3») = «%2»
  let (g, «%4») = «%3»
  let (cmd, «%5») = «%4»
  let (txc, «%6») = «%5»
  let (cal, «%7») = «%6»
  let (cah, «%8») = «%7»
  let (m0, «%9») = «%8»
  let (m4, «%10») = «%9»
  let (dr, «%11») = «%10»
  let (ar, «%12») = «%11»
  let (tx, «%13») = «%12»
  let (bs, «%14») = «%13»
  let (tl, rq) = «%14»
  let rx = load rq
  let «%15» = (dv, m0)
  let rr4 = mmioReadD[d, 32, rw, acq] «%15»
  let (m0a, x0) = rr4
  let «%16» = (dv, m4)
  let rr5 = mmioReadD[d, 32, rw, acq] «%16»
  let (m4a, x4) = rr5
  let «%17» = toInt x0
  let «%18» = toInt x4
  let «%19» = («%17», «%18»)
  let mac = macOf(«%19»)
  let «%20» = (0, 0)
  let «%21» = (12, «%20»)
  let «%22» = (mac, «%21»)
  let «%23» = (6513005, «%22»)
  let «%24» = pLine(«%23»)
  let «%25» = (ar, 224)
  let «%26» = (dr, «%25»)
  let «%27» = (dv, «%26»)
  let «%28» = eriRead{d}(«%27»)
  let (dr1, «%29») = «%28»
  let (ar1, «%30») = «%29»
  let (e0, ok0) = «%30»
  let «%31» = (ar1, 228)
  let «%32» = (dr1, «%31»)
  let «%33» = (dv, «%32»)
  let «%34» = eriRead{d}(«%33»)
  let (dr2, «%35») = «%34»
  let (ar2, «%36») = «%35»
  let (e4, ok4) = «%36»
  let «%37» = bits and ok0 ok4
  if «%37» = 0 then
    let «%38» = (dv, 4)
    tail sFail{d}(«%38»)
  else
    let «%38» = (e0, e4)
    let em = macOf(«%38»)
    let «%39» = (0, 0)
    let «%40» = (12, «%39»)
    let «%41» = (em, «%40»)
    let «%42» = (6910565, «%41»)
    let «%43» = pLine(«%42»)
    if em = mac then
      let «%44» = macOk(mac)
      if «%44» = 1 then
        let «%45» = (tl, rx)
        let «%46» = (mac, «%45»)
        let «%47» = (bs, «%46»)
        let «%48» = (tx, «%47»)
        let «%49» = (cah, «%48»)
        let «%50» = (cal, «%49»)
        let «%51» = (txc, «%50»)
        let «%52» = (cmd, «%51»)
        let «%53» = (g, «%52»)
        let «%54» = (is, «%53»)
        let «%55» = (im, «%54»)
        let «%56» = (tp, «%55»)
        let «%57» = (dv, «%56»)
        tail phyId{d}(«%57»)
      else
        let «%45» = (dv, 6)
        tail sFail{d}(«%45»)
    else
      let «%44» = (dv, 5)
      tail sFail{d}(«%44»)

def txRegs{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * Reg[d, 32, rw] * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int))) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (im, «%2») = «%1»
  let (is, «%3») = «%2»
  let (g, «%4») = «%3»
  let (cmd, «%5») = «%4»
  let (cfg, «%6») = «%5»
  let (tlo, «%7») = «%6»
  let (thi, «%8») = «%7»
  let (txc, «%9») = «%8»
  let (mtx, «%10») = «%9»
  let (m0, «%11») = «%10»
  let (m4, «%12») = «%11»
  let (dr, «%13») = «%12»
  let (ar, «%14») = «%13»
  let (cal, «%15») = «%14»
  let (cah, «%16») = «%15»
  let (tl, «%17») = «%16»
  let (tx, «%18») = «%17»
  let (bs, «%19») = «%18»
  let (bd, «%20») = «%19»
  let (rxc, rq) = «%20»
  let «%21» = cvt U8 192
  let «%22» = (cfg, «%21»)
  let «%23» = (dv, «%22»)
  let cfg1 = mmioWriteD[d, 8, rw, rel] «%23»
  let «%24» = cvt U8 63
  let «%25» = (mtx, «%24»)
  let «%26» = (dv, «%25»)
  let mtx1 = mmioWriteD[d, 8, rw, rel] «%26»
  let «%27» = bits shr bd 32
  let «%28» = cvt U32 «%27»
  let «%29» = (thi, «%28»)
  let «%30» = (dv, «%29»)
  let thi1 = mmioWriteD[d, 32, rw, rel] «%30»
  let «%31» = bits and bd 4294967295
  let «%32» = cvt U32 «%31»
  let «%33» = (tlo, «%32»)
  let «%34» = (dv, «%33»)
  let tlo1 = mmioWriteD[d, 32, rw, rel] «%34»
  let «%35» = cvt U8 0
  let «%36» = (cfg1, «%35»)
  let «%37» = (dv, «%36»)
  let cfg2 = mmioWriteD[d, 8, rw, rel] «%37»
  let «%38» = cvt U8 12
  let «%39» = (cmd, «%38»)
  let «%40» = (dv, «%39»)
  let cmd1 = mmioWriteD[d, 8, rw, rel] «%40»
  let «%41» = (dv, cmd1)
  let rr20 = mmioReadD[d, 8, rw, acq] «%41»
  let (cmd2, x) = rr20
  let «%42» = toInt x
  let «%43» = bits and «%42» 12
  if «%43» = 12 then
    let «%44» = cvt U32 50333440
    let «%45» = (txc, «%44»)
    let «%46» = (dv, «%45»)
    let txc1 = mmioWriteD[d, 32, rw, rel] «%46»
    let «%47» = (dv, txc1)
    let rr25 = mmioReadD[d, 32, rw, acq] «%47»
    let (txc2, xt) = rr25
    let «%48» = toInt xt
    let «%49» = (0, 0)
    let «%50» = (8, «%49»)
    let «%51» = («%48», «%50»)
    let «%52» = (444099426420, «%51»)
    let «%53» = pLine(«%52»)
    let «%54» = (dv, rxc)
    let rr44 = mmioReadD[d, 32, rw, acq] «%54»
    let (rxc1, xr) = rr44
    let «%55» = toInt xr
    let «%56» = bits and «%55» 4294967280
    let «%57» = bits or «%56» 10
    let «%58» = cvt U32 «%57»
    let «%59» = (rxc1, «%58»)
    let «%60» = (dv, «%59»)
    let rxc2 = mmioWriteD[d, 32, rw, rel] «%60»
    let «%61» = (dv, rxc2)
    let rr45 = mmioReadD[d, 32, rw, acq] «%61»
    let (rxc3, xs) = rr45
    let «%62» = toInt xs
    let «%63» = (0, 0)
    let «%64» = (8, «%63»)
    let «%65» = («%62», «%64»)
    let «%66» = (54320169187442, «%65»)
    let «%67» = pLine(«%66»)
    let «%68» = (tl, rq)
    let «%69» = (bs, «%68»)
    let «%70» = (tx, «%69»)
    let «%71» = (ar, «%70»)
    let «%72» = (dr, «%71»)
    let «%73» = (m4, «%72»)
    let «%74» = (m0, «%73»)
    let «%75» = (cah, «%74»)
    let «%76» = (cal, «%75»)
    let «%77» = (txc2, «%76»)
    let «%78» = (cmd2, «%77»)
    let «%79» = (g, «%78»)
    let «%80» = (is, «%79»)
    let «%81» = (im, «%80»)
    let «%82» = (tp, «%81»)
    let «%83» = (dv, «%82»)
    tail macs{d}(«%83»)
  else
    let «%44» = (dv, 40)
    tail sFail{d}(«%44»)

def txBuf{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * Int * Reg[d, 32, rw] * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int))) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (im, «%2») = «%1»
  let (is, «%3») = «%2»
  let (g, «%4») = «%3»
  let (cmd, «%5») = «%4»
  let (cfg, «%6») = «%5»
  let (tlo, «%7») = «%6»
  let (thi, «%8») = «%7»
  let (txc, «%9») = «%8»
  let (mtx, «%10») = «%9»
  let (m0, «%11») = «%10»
  let (m4, «%12») = «%11»
  let (dr, «%13») = «%12»
  let (ar, «%14») = «%13»
  let (cal, «%15») = «%14»
  let (cah, «%16») = «%15»
  let (tl, «%17») = «%16»
  let (tx, «%18») = «%17»
  let (bd, «%19») = «%18»
  let (rxc, rq) = «%19»
  let nb = nameI 8192
  let qb = devNew[U8] dv nb
  ifnull qb then
    let «%20» = (dv, 35)
    tail sFail{d}(«%20»)
  else b =>
    let «%20» = (dv, b)
    let «%21» = devMap[d, U8, nb] «%20»
    let bb = toInt «%21»
    if bb = 0 then
      let «%22» = (dv, 36)
      tail sFail{d}(«%22»)
    else
      let «%22» = (nb, bb)
      let «%23» = (b, «%22»)
      let «%24» = pack «%23» at nb : exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int
      let «%25» = (rxc, rq)
      let «%26» = (bd, «%25»)
      let «%27» = («%24», «%26»)
      let «%28» = (tx, «%27»)
      let «%29» = (tl, «%28»)
      let «%30» = (cah, «%29»)
      let «%31» = (cal, «%30»)
      let «%32» = (ar, «%31»)
      let «%33» = (dr, «%32»)
      let «%34» = (m4, «%33»)
      let «%35» = (m0, «%34»)
      let «%36» = (mtx, «%35»)
      let «%37» = (txc, «%36»)
      let «%38» = (thi, «%37»)
      let «%39» = (tlo, «%38»)
      let «%40» = (cfg, «%39»)
      let «%41» = (cmd, «%40»)
      let «%42» = (g, «%41»)
      let «%43» = (is, «%42»)
      let «%44» = (im, «%43»)
      let «%45» = (tp, «%44»)
      let «%46» = (dv, «%45»)
      tail txRegs{d}(«%46»)

def txInit{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * Reg[d, 32, rw] * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int))) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (im, «%2») = «%1»
  let (is, «%3») = «%2»
  let (g, «%4») = «%3»
  let (cmd, «%5») = «%4»
  let (cfg, «%6») = «%5»
  let (tlo, «%7») = «%6»
  let (thi, «%8») = «%7»
  let (txc, «%9») = «%8»
  let (mtx, «%10») = «%9»
  let (m0, «%11») = «%10»
  let (m4, «%12») = «%11»
  let (dr, «%13») = «%12»
  let (ar, «%14») = «%13»
  let (cal, «%15») = «%14»
  let (cah, «%16») = «%15»
  let (tl, «%17») = «%16»
  let (rxc, rq) = «%17»
  let «%18» = txRing(())
  let n = nameI «%18»
  let sv = n + 1
  let s2 = sv + sv
  let s4 = s2 + s2
  let qd = devNew[U32] dv s4
  ifnull qd then
    let «%19» = (dv, 32)
    tail sFail{d}(«%19»)
  else dd =>
    let «%19» = (dv, dd)
    let «%20» = devMap[d, U32, 4*n + 4] «%19»
    let bd = toInt «%20»
    if bd = 0 then
      let «%21» = (dv, 33)
      tail sFail{d}(«%21»)
    else
      let «%21» = bits and bd 255
      if «%21» = 0 then
        let «%22» = txRing(())
        let «%23» = (sv, «%22»)
        let «%24» = (dd, «%23»)
        let re = ringEnd{n}(«%24»)
        if re = 0 then
          let «%25» = (sv, bd)
          let «%26» = (dd, «%25»)
          let «%27» = pack «%26» at n : exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int
          let «%28» = (rxc, rq)
          let «%29» = (bd, «%28»)
          let «%30» = («%27», «%29»)
          let «%31» = (tl, «%30»)
          let «%32» = (cah, «%31»)
          let «%33» = (cal, «%32»)
          let «%34» = (ar, «%33»)
          let «%35» = (dr, «%34»)
          let «%36» = (m4, «%35»)
          let «%37» = (m0, «%36»)
          let «%38» = (mtx, «%37»)
          let «%39» = (txc, «%38»)
          let «%40» = (thi, «%39»)
          let «%41» = (tlo, «%40»)
          let «%42» = (cfg, «%41»)
          let «%43» = (cmd, «%42»)
          let «%44» = (g, «%43»)
          let «%45» = (is, «%44»)
          let «%46» = (im, «%45»)
          let «%47» = (tp, «%46»)
          let «%48» = (dv, «%47»)
          tail txBuf{d}(«%48»)
        else
          let «%25» = (dv, re)
          tail sFail{d}(«%25»)
      else
        let «%22» = (0, 0)
        let «%23» = (16, «%22»)
        let «%24» = (bd, «%23»)
        let «%25» = (113723913173108, «%24»)
        let «%26» = pLine(«%25»)
        let «%27» = (dv, 34)
        tail sFail{d}(«%27»)

def tlInit{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int))) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (im, «%2») = «%1»
  let (is, «%3») = «%2»
  let (g, «%4») = «%3»
  let (cmd, «%5») = «%4»
  let (cfg, «%6») = «%5»
  let (tlo, «%7») = «%6»
  let (thi, «%8») = «%7»
  let (txc, «%9») = «%8»
  let (mtx, «%10») = «%9»
  let (m0, «%11») = «%10»
  let (m4, «%12») = «%11»
  let (dr, «%13») = «%12»
  let (ar, «%14») = «%13»
  let (cal, «%15») = «%14»
  let (cah, «%16») = «%15»
  let (rxc, rq) = «%16»
  let nt = nameI 8
  let qt = devNew[U64] dv nt
  ifnull qt then
    let «%17» = (dv, 46)
    tail sFail{d}(«%17»)
  else t =>
    let «%17» = (dv, t)
    let «%18» = devMap[d, U64, nt] «%17»
    let ta = toInt «%18»
    if ta = 0 then
      let «%19» = (dv, 47)
      tail sFail{d}(«%19»)
    else
      let «%19» = bits and ta 63
      if «%19» = 0 then
        let «%20» = (nt, ta)
        let «%21» = (t, «%20»)
        let «%22» = pack «%21» at nt : exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int
        let «%23» = (rxc, rq)
        let «%24» = («%22», «%23»)
        let «%25» = (cah, «%24»)
        let «%26» = (cal, «%25»)
        let «%27» = (ar, «%26»)
        let «%28» = (dr, «%27»)
        let «%29» = (m4, «%28»)
        let «%30» = (m0, «%29»)
        let «%31» = (mtx, «%30»)
        let «%32» = (txc, «%31»)
        let «%33» = (thi, «%32»)
        let «%34» = (tlo, «%33»)
        let «%35» = (cfg, «%34»)
        let «%36» = (cmd, «%35»)
        let «%37» = (g, «%36»)
        let «%38» = (is, «%37»)
        let «%39» = (im, «%38»)
        let «%40» = (tp, «%39»)
        let «%41» = (dv, «%40»)
        tail txInit{d}(«%41»)
      else
        let «%20» = (dv, 48)
        tail sFail{d}(«%20»)

def rxSet{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 16, rw] * Reg[d, 16, rw]) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (im, «%2») = «%1»
  let (is, «%3») = «%2»
  let (g, «%4») = «%3»
  let (cmd, «%5») = «%4»
  let (cfg, «%6») = «%5»
  let (tlo, «%7») = «%6»
  let (thi, «%8») = «%7»
  let (txc, «%9») = «%8»
  let (mtx, «%10») = «%9»
  let (m0, «%11») = «%10»
  let (m4, «%12») = «%11»
  let (dr, «%13») = «%12»
  let (ar, «%14») = «%13»
  let (cal, «%15») = «%14»
  let (cah, «%16») = «%15»
  let (rxc, «%17») = «%16»
  let (rlo, «%18») = «%17»
  let (rhi, «%19») = «%18»
  let (misc, «%20») = «%19»
  let (cpcmd, rxm) = «%20»
  let «%21» = (dv, misc)
  let rr21 = mmioReadD[d, 32, rw, acq] «%21»
  let (misc0, xm) = rr21
  let «%22» = toInt xm
  let «%23» = (0, 0)
  let «%24» = (8, «%23»)
  let «%25» = («%22», «%24»)
  let «%26» = (1668508013, «%25»)
  let «%27» = pLine(«%26»)
  let «%28» = (dv, misc0)
  let misc1 = gateOff{d}(«%28»)
  let «%29» = (dv, cpcmd)
  let rr22 = mmioReadD[d, 16, rw, acq] «%29»
  let (cpc1, xc) = rr22
  let «%30» = toInt xc
  let «%31» = (0, 0)
  let «%32» = (4, «%31»)
  let «%33» = («%30», «%32»)
  let «%34» = (431331962979, «%33»)
  let «%35» = pLine(«%34»)
  let «%36» = rxRing(())
  let «%37» = (dv, «%36»)
  let «%38» = rxNew{d}(«%37»)
  let (q, «%39») = «%38»
  let (rs, rb) = «%39»
  ifnull q then
    let «%40» = rs + 48
    let «%41» = (dv, «%40»)
    tail sFail{d}(«%41»)
  else rq =>
    let «%40» = cvt U8 192
    let «%41» = (cfg, «%40»)
    let «%42» = (dv, «%41»)
    let cfg1 = mmioWriteD[d, 8, rw, rel] «%42»
    let «%43» = cvt U16 1536
    let «%44» = (rxm, «%43»)
    let «%45» = (dv, «%44»)
    let rxm1 = mmioWriteD[d, 16, rw, rel] «%45»
    let «%46» = bits shr rb 32
    let «%47» = cvt U32 «%46»
    let «%48» = (rhi, «%47»)
    let «%49» = (dv, «%48»)
    let rhi1 = mmioWriteD[d, 32, rw, rel] «%49»
    let «%50» = bits and rb 4294967295
    let «%51» = cvt U32 «%50»
    let «%52» = (rlo, «%51»)
    let «%53» = (dv, «%52»)
    let rlo1 = mmioWriteD[d, 32, rw, rel] «%53»
    let «%54» = cvt U32 52992
    let «%55» = (rxc, «%54»)
    let «%56» = (dv, «%55»)
    let rxc1 = mmioWriteD[d, 32, rw, rel] «%56»
    let «%57» = cvt U8 0
    let «%58» = (cfg1, «%57»)
    let «%59» = (dv, «%58»)
    let cfg2 = mmioWriteD[d, 8, rw, rel] «%59»
    let «%60» = (dv, rxc1)
    let rr23 = mmioReadD[d, 32, rw, acq] «%60»
    let (rxc2, xr) = rr23
    let «%61» = toInt xr
    let «%62» = (0, 0)
    let «%63» = (8, «%62»)
    let «%64» = («%61», «%63»)
    let «%65» = (444099426418, «%64»)
    let «%66» = pLine(«%65»)
    let «%67» = (rxc2, rq)
    let «%68» = (cah, «%67»)
    let «%69» = (cal, «%68»)
    let «%70» = (ar, «%69»)
    let «%71» = (dr, «%70»)
    let «%72» = (m4, «%71»)
    let «%73» = (m0, «%72»)
    let «%74» = (mtx, «%73»)
    let «%75» = (txc, «%74»)
    let «%76» = (thi, «%75»)
    let «%77» = (tlo, «%76»)
    let «%78» = (cfg2, «%77»)
    let «%79» = (cmd, «%78»)
    let «%80» = (g, «%79»)
    let «%81» = (is, «%80»)
    let «%82» = (im, «%81»)
    let «%83» = (tp, «%82»)
    let «%84» = (dv, «%83»)
    tail tlInit{d}(«%84»)

def chip{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 16, rw] * Reg[d, 16, rw]) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (im, «%2») = «%1»
  let (is, «%3») = «%2»
  let (g, «%4») = «%3»
  let (cmd, «%5») = «%4»
  let (cfg, «%6») = «%5»
  let (tlo, «%7») = «%6»
  let (thi, «%8») = «%7»
  let (txc, «%9») = «%8»
  let (mtx, «%10») = «%9»
  let (m0, «%11») = «%10»
  let (m4, «%12») = «%11»
  let (dr, «%13») = «%12»
  let (ar, «%14») = «%13»
  let (cal, «%15») = «%14»
  let (cah, «%16») = «%15»
  let (rxc, «%17») = «%16»
  let (rlo, «%18») = «%17»
  let (rhi, «%19») = «%18»
  let (misc, «%20») = «%19»
  let (cpcmd, rxm) = «%20»
  let «%21» = cvt U8 16
  let «%22» = (cmd, «%21»)
  let «%23» = (dv, «%22»)
  let cmd1 = mmioWriteD[d, 8, rw, rel] «%23»
  let «%24» = (cmd1, 1000)
  let «%25» = (dv, «%24»)
  let «%26» = waitReset{d}(«%25»)
  let (cmd2, rs) = «%26»
  if rs = 1 then
    let «%27» = (dv, txc)
    let rr6 = mmioReadD[d, 32, rw, acq] «%27»
    let (txc1, x) = rr6
    let tc = toInt x
    if tc = 4294967295 then
      let «%28» = (dv, 2)
      tail sFail{d}(«%28»)
    else
      let xid = xidOf(tc)
      let «%28» = (0, 0)
      let «%29» = (3, «%28»)
      let «%30» = (xid, «%29»)
      let «%31» = (6580600, «%30»)
      let «%32» = pLine(«%31»)
      if xid = 1345 then
        let «%33» = cvt U16 0
        let «%34» = (im, «%33»)
        let «%35» = (dv, «%34»)
        let im1 = mmioWriteD[d, 16, rw, rel] «%35»
        let «%36» = cvt U16 65535
        let «%37» = (is, «%36»)
        let «%38» = (dv, «%37»)
        let is1 = mmioWriteD[d, 16, rw, rel] «%38»
        let «%39» = (cpcmd, rxm)
        let «%40» = (misc, «%39»)
        let «%41» = (rhi, «%40»)
        let «%42» = (rlo, «%41»)
        let «%43» = (rxc, «%42»)
        let «%44» = (cah, «%43»)
        let «%45» = (cal, «%44»)
        let «%46» = (ar, «%45»)
        let «%47» = (dr, «%46»)
        let «%48» = (m4, «%47»)
        let «%49» = (m0, «%48»)
        let «%50» = (mtx, «%49»)
        let «%51» = (txc1, «%50»)
        let «%52» = (thi, «%51»)
        let «%53» = (tlo, «%52»)
        let «%54» = (cfg, «%53»)
        let «%55» = (cmd2, «%54»)
        let «%56» = (g, «%55»)
        let «%57» = (is1, «%56»)
        let «%58» = (im1, «%57»)
        let «%59» = (tp, «%58»)
        let «%60» = (dv, «%59»)
        tail rxSet{d}(«%60»)
      else
        let «%33» = (dv, 3)
        tail sFail{d}(«%33»)
  else
    if rs = 2 then
      let «%27» = (dv, 2)
      tail sFail{d}(«%27»)
    else
      let «%27» = (dv, 1)
      tail sFail{d}(«%27»)

def runW(a : exists a. Dev[a] * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64)) : (exists a. Dev[a] * Int) * Unit =
  let <d, p> = unpack a
  let (dv, q) = p
  let <n, s> = unpack q
  let (wl, boff) = s
  let (w, len) = wl
  let bo = toInt boff
  if bo = 0 then
    iflt 243 < len as z then
      if z = 243 then
        let sp = (w, 244)
        let t = winSplit[d, 244, z_d, 3, rw, 64] sp
        let (s0, rest) = t
        let «%0» = (dv, s0)
        tail carve{d}(«%0»)
      else
        let «%0» = (dv, 71)
        tail sFail{d}(«%0»)
    else
      let «%0» = (dv, 71)
      tail sFail{d}(«%0»)
  else
    let «%0» = (dv, 70)
    tail sFail{d}(«%0»)

def carve{d}(a : Dev[d] * Win[d, 244, align 3, rw, 64]) : (exists a. Dev[a] * Int) * Unit =
  let (dv, s0) = a
  let c00s1p = (s0, 8)
  let c00s1s = winSplit[d, 8, 236, 3, rw, 64] c00s1p
  let (c00, s1) = c00s1s
  let g1s2p = (s1, 8)
  let g1s2s = winSplit[d, 8, 228, 3, rw, 64] g1s2p
  let (g1, s2) = g1s2s
  let c10s3p = (s2, 8)
  let c10s3s = winSplit[d, 8, 220, 3, rw, 64] c10s3p
  let (c10, s3) = c10s3s
  let g2s4p = (s3, 8)
  let g2s4s = winSplit[d, 8, 212, 3, rw, 64] g2s4p
  let (g2, s4) = g2s4s
  let c20s5p = (s4, 8)
  let c20s5s = winSplit[d, 8, 204, 3, rw, 64] c20s5p
  let (c20, s5) = c20s5s
  let g3s6p = (s5, 8)
  let g3s6s = winSplit[d, 8, 196, 3, rw, 64] g3s6p
  let (g3, s6) = g3s6s
  let c30s7p = (s6, 8)
  let c30s7s = winSplit[d, 8, 188, 3, rw, 64] c30s7p
  let (c30, s7) = c30s7s
  let c38s8p = (s7, 8)
  let c38s8s = winSplit[d, 8, 180, 3, rw, 64] c38s8p
  let (c38, s8) = c38s8s
  let c40s9p = (s8, 8)
  let c40s9s = winSplit[d, 8, 172, 3, rw, 64] c40s9p
  let (c40, s9) = c40s9s
  let g4s10p = (s9, 8)
  let g4s10s = winSplit[d, 8, 164, 3, rw, 64] g4s10p
  let (g4, s10) = g4s10s
  let c50s11p = (s10, 8)
  let c50s11s = winSplit[d, 8, 156, 3, rw, 64] c50s11p
  let (c50, s11) = c50s11s
  let g5s12p = (s11, 16)
  let g5s12s = winSplit[d, 16, 140, 3, rw, 64] g5s12p
  let (g5, s12) = g5s12s
  let c68s13p = (s12, 8)
  let c68s13s = winSplit[d, 8, 132, 3, rw, 64] c68s13p
  let (c68, s13) = c68s13s
  let c70s14p = (s13, 8)
  let c70s14s = winSplit[d, 8, 124, 3, rw, 64] c70s14p
  let (c70, s14) = c70s14s
  let g6s15p = (s14, 56)
  let g6s15s = winSplit[d, 56, 68, 3, rw, 64] g6s15p
  let (g6, s15) = g6s15s
  let cb0s16p = (s15, 8)
  let cb0s16s = winSplit[d, 8, 60, 3, rw, 64] cb0s16p
  let (cb0, s16) = cb0s16s
  let cb8s17p = (s16, 8)
  let cb8s17s = winSplit[d, 8, 52, 3, rw, 64] cb8s17p
  let (cb8, s17) = cb8s17s
  let g7s18p = (s17, 24)
  let g7s18s = winSplit[d, 24, 28, 3, rw, 64] g7s18p
  let (g7, s18) = g7s18s
  let cd8s19p = (s18, 8)
  let cd8s19s = winSplit[d, 8, 20, 3, rw, 64] cd8s19p
  let (cd8, s19) = cd8s19s
  let ce0s20p = (s19, 8)
  let ce0s20s = winSplit[d, 8, 12, 3, rw, 64] ce0s20p
  let (ce0, s20) = ce0s20s
  let ce8s21p = (s20, 8)
  let ce8s21s = winSplit[d, 8, 4, 3, rw, 64] ce8s21p
  let (ce8, s21) = ce8s21s
  let m0wm4wp = (c00, 4)
  let m0wm4ws = winSplit[d, 4, 4, 3, rw, 64] m0wm4wp
  let (m0w, m4w) = m0wm4ws
  let m0 = winReg[d, 4, 3, rw, 64, 32, rw] m0w
  let m4 = winReg[d, 4, 2, rw, 64, 32, rw] m4w
  let calwcahwp = (c10, 4)
  let calwcahws = winSplit[d, 4, 4, 3, rw, 64] calwcahwp
  let (calw, cahw) = calwcahws
  let cal = winReg[d, 4, 3, rw, 64, 32, rw] calw
  let cah = winReg[d, 4, 2, rw, 64, 32, rw] cahw
  let tlowthiwp = (c20, 4)
  let tlowthiws = winSplit[d, 4, 4, 3, rw, 64] tlowthiwp
  let (tlow, thiw) = tlowthiws
  let tlo = winReg[d, 4, 3, rw, 64, 32, rw] tlow
  let thi = winReg[d, 4, 2, rw, 64, 32, rw] thiw
  let x30cmdwp = (c30, 7)
  let x30cmdws = winSplit[d, 7, 1, 3, rw, 64] x30cmdwp
  let (x30, cmdw) = x30cmdws
  let cmd = winReg[d, 1, 0, rw, 64, 8, rw] cmdw
  let c38ac38bp = (c38, 4)
  let c38ac38bs = winSplit[d, 4, 4, 3, rw, 64] c38ac38bp
  let (c38a, c38b) = c38ac38bs
  let tpwx38p = (c38a, 1)
  let tpwx38s = winSplit[d, 1, 3, 3, rw, 64] tpwx38p
  let (tpw, x38) = tpwx38s
  let tp = winReg[d, 1, 3, rw, 64, 8, rw] tpw
  let imwiswp = (c38b, 2)
  let imwisws = winSplit[d, 2, 2, 2, rw, 64] imwiswp
  let (imw, isw) = imwisws
  let im = winReg[d, 2, 2, rw, 64, 16, rw] imw
  let is = winReg[d, 2, 1, rw, 64, 16, rw] isw
  let txcwrxcwp = (c40, 4)
  let txcwrxcws = winSplit[d, 4, 4, 3, rw, 64] txcwrxcwp
  let (txcw, rxcw) = txcwrxcws
  let txc = winReg[d, 4, 3, rw, 64, 32, rw] txcw
  let rxc = winReg[d, 4, 2, rw, 64, 32, rw] rxcw
  let cfgwx50p = (c50, 1)
  let cfgwx50s = winSplit[d, 1, 7, 3, rw, 64] cfgwx50p
  let (cfgw, x50) = cfgwx50s
  let cfg = winReg[d, 1, 3, rw, 64, 8, rw] cfgw
  let x68c6cp = (c68, 4)
  let x68c6cs = winSplit[d, 4, 4, 3, rw, 64] x68c6cp
  let (x68, c6c) = x68c6cs
  let phswx6dp = (c6c, 1)
  let phswx6ds = winSplit[d, 1, 3, 2, rw, 64] phswx6dp
  let (phsw, x6d) = phswx6ds
  let phs = winReg[d, 1, 2, rw, 64, 8, ro] phsw
  let drwarwp = (c70, 4)
  let drwarws = winSplit[d, 4, 4, 3, rw, 64] drwarwp
  let (drw, arw) = drwarws
  let dr = winReg[d, 4, 3, rw, 64, 32, rw] drw
  let ar = winReg[d, 4, 2, rw, 64, 32, rw] arw
  let ocpwxb4p = (cb0, 4)
  let ocpwxb4s = winSplit[d, 4, 4, 3, rw, 64] ocpwxb4p
  let (ocpw, xb4) = ocpwxb4s
  let ocp = winReg[d, 4, 3, rw, 64, 32, rw] ocpw
  let gwxbcp = (cb8, 4)
  let gwxbcs = winSplit[d, 4, 4, 3, rw, 64] gwxbcp
  let (gw, xbc) = gwxbcs
  let g = winReg[d, 4, 3, rw, 64, 32, rw] gw
  let xd8cdap = (cd8, 2)
  let xd8cdas = winSplit[d, 2, 6, 3, rw, 64] xd8cdap
  let (xd8, cda) = xd8cdas
  let rxmwxdcp = (cda, 2)
  let rxmwxdcs = winSplit[d, 2, 4, 1, rw, 64] rxmwxdcp
  let (rxmw, xdc) = rxmwxdcs
  let rxm = winReg[d, 2, 1, rw, 64, 16, rw] rxmw
  let ce0arlowp = (ce0, 4)
  let ce0arlows = winSplit[d, 4, 4, 3, rw, 64] ce0arlowp
  let (ce0a, rlow) = ce0arlows
  let cpcwxe2p = (ce0a, 2)
  let cpcwxe2s = winSplit[d, 2, 2, 3, rw, 64] cpcwxe2p
  let (cpcw, xe2) = cpcwxe2s
  let cpcmd = winReg[d, 2, 3, rw, 64, 16, rw] cpcw
  let rlo = winReg[d, 4, 2, rw, 64, 32, rw] rlow
  let rhiwceCp = (ce8, 4)
  let rhiwceCs = winSplit[d, 4, 4, 3, rw, 64] rhiwceCp
  let (rhiw, ceC) = rhiwceCs
  let rhi = winReg[d, 4, 3, rw, 64, 32, rw] rhiw
  let mtxwxedp = (ceC, 1)
  let mtxwxeds = winSplit[d, 1, 3, 2, rw, 64] mtxwxedp
  let (mtxw, xed) = mtxwxeds
  let mtx = winReg[d, 1, 2, rw, 64, 8, rw] mtxw
  let misc = winReg[d, 4, 3, rw, 64, 32, rw] s21
  let «%0» = (cmd, phs)
  let «%1» = (g, «%0»)
  let «%2» = (dv, «%1»)
  let «%3» = startState{d}(«%2»)
  let (gs, «%4») = «%3»
  let (cmds, phs1) = «%4»
  let «%5» = (ocp, is)
  let «%6» = (cmds, «%5»)
  let «%7» = (misc, «%6»)
  let «%8» = (dv, «%7»)
  let «%9» = «takeBack»{d}(«%8»)
  let (miscT, «%10») = «%9»
  let (cmdT, «%11») = «%10»
  let (ocpT, isT) = «%11»
  let «%12» = (cpcmd, rxm)
  let «%13» = (miscT, «%12»)
  let «%14» = (rhi, «%13»)
  let «%15» = (rlo, «%14»)
  let «%16» = (rxc, «%15»)
  let «%17» = (cah, «%16»)
  let «%18» = (cal, «%17»)
  let «%19» = (ar, «%18»)
  let «%20» = (dr, «%19»)
  let «%21» = (m4, «%20»)
  let «%22» = (m0, «%21»)
  let «%23» = (mtx, «%22»)
  let «%24» = (txc, «%23»)
  let «%25» = (thi, «%24»)
  let «%26» = (tlo, «%25»)
  let «%27» = (cfg, «%26»)
  let «%28» = (cmdT, «%27»)
  let «%29» = (gs, «%28»)
  let «%30» = (isT, «%29»)
  let «%31» = (im, «%30»)
  let «%32» = (tp, «%31»)
  let «%33» = (dv, «%32»)
  tail chip{d}(«%33»)

device def nic(x : Int * ThreadId) : Unit =
  ret ()

def txPolls(u : Unit) : Int =
  ret 1000000

def takePolls(u : Unit) : Int =
  ret 600

def llPolls(u : Unit) : Int =
  ret 5400

def frameLen(u : Unit) : Int =
  ret 60

def txArmAt{n}(a : {Loc dev Array[4*n + 4] U32 | ini >= 4*n + 4} * Int[n + 1] * Int * Int * Int) : Int =
  let (d, «%0») = a
  let (sv, «%1») = «%0»
  let (k0, «%2») = «%1»
  let (ba, len) = «%2»
  let k = nameI k0
  iflt k < sv as e then
    let e2 = e + e
    let e4 = e2 + e2
    let j2 = e4 + 2
    let p2 = d[j2]
    let «%3» = bits and ba 4294967295
    let «%4» = cvt U32 «%3»
    let «%5» = store p2 «%4»
    let j3 = e4 + 3
    let p3 = d[j3]
    let «%6» = bits shr ba 32
    let «%7» = cvt U32 «%6»
    let «%8» = store p3 «%7»
    let j1 = e4 + 1
    let p1 = d[j1]
    let «%9» = cvt U32 0
    let «%10» = store p1 «%9»
    let p0 = d[e4]
    let o = bits or 2952790016 len
    let «%11» = k0 + 1
    if «%11» = sv then
      let «%12» = bits or o 1073741824
      let «%13» = cvt U32 «%12»
      let «%14» = store rel p0 «%13»
      ret 0
    else
      let «%12» = cvt U32 o
      let «%13» = store rel p0 «%12»
      ret 0
  else
    ret 39

def txWaitI{d, n}(a : Dev[d] * Reg[d, 16, rw] * {Loc dev Array[4*n + 4] U32 | ini >= 4*n + 4} * Int[n + 1] * Int * Int) : Reg[d, 16, rw] * Int * Int =
  let (dv, «%0») = a
  let (is, «%1») = «%0»
  let (dd, «%2») = «%1»
  let (sv, «%3») = «%2»
  let (k0, c) = «%3»
  let k = nameI k0
  iflt k < sv as e then
    let e2 = e + e
    let e4 = e2 + e2
    let p0 = dd[e4]
    let «%4» = load acq p0
    let v = toInt «%4»
    let «%5» = bits and v 2147483648
    if «%5» = 0 then
      let «%6» = bits and v 805306368
      if «%6» = 805306368 then
        let «%7» = bits and v 65011712
        if «%7» = 0 then
          let «%8» = (0, v)
          let «%9» = (is, «%8»)
          ret «%9»
        else
          let «%8» = (42, v)
          let «%9» = (is, «%8»)
          ret «%9»
      else
        let «%7» = (42, v)
        let «%8» = (is, «%7»)
        ret «%8»
    else
      if c = 0 then
        let «%6» = (41, v)
        let «%7» = (is, «%6»)
        ret «%7»
      else
        let p = park ()
        let «%6» = (dv, is)
        let rr = mmioReadD[d, 16, rw, acq] «%6»
        let (is1, x) = rr
        let «%7» = cvt U16 63
        let «%8» = (is1, «%7»)
        let «%9» = (dv, «%8»)
        let is2 = mmioWriteD[d, 16, rw, rel] «%9»
        let «%10» = bits wsub c 1
        let «%11» = (k0, «%10»)
        let «%12» = (sv, «%11»)
        let «%13» = (dd, «%12»)
        let «%14» = (is2, «%13»)
        let «%15» = (dv, «%14»)
        tail txWaitI{d, n}(«%15»)
  else
    let «%4» = (39, 0)
    let «%5» = (is, «%4»)
    ret «%5»

def toDev{m}(a : {Loc dev Array[m] U8 | ini >= m} * Int[m] * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (b, «%0») = a
  let (mv, «%1») = «%0»
  let (f, «%2») = «%1»
  let (ok, «%3») = «%2»
  let (k, e) = «%3»
  let «%4» = (k, e)
  let «%5» = below(«%4»)
  if «%5» = 1 then
    let «%6» = (f, k)
    let «%7» = rd8(«%6»)
    let (f1, «%8») = «%7»
    let (r, x) = «%8»
    let kn = nameI k
    iflt kn < mv as i then
      let p = b[i]
      let «%9» = bits and x 255
      let «%10» = cvt U8 «%9»
      let «%11» = store p «%10»
      let «%12» = bits and ok r
      let «%13» = k + 1
      let «%14» = («%13», e)
      let «%15» = («%12», «%14»)
      let «%16» = (f1, «%15»)
      let «%17» = (mv, «%16»)
      let «%18» = (b, «%17»)
      tail toDev{m}(«%18»)
    else
      let «%9» = (f1, 0)
      ret «%9»
  else
    let «%6» = (f, ok)
    ret «%6»

def tlCell(a : (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * Int) : Int =
  let (tl, k0) = a
  let <t, r> = unpack tl
  let (tb, «%0») = r
  let (sv, ta) = «%0»
  let k = nameI k0
  iflt k < sv as i then
    let p = tb[i]
    let «%1» = load acq p
    let «%2» = toInt «%1»
    ret «%2»
  else
    ret 0

def tlAddr(tl : exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) : Int =
  let <t, r> = unpack tl
  let (tb, «%0») = r
  let (sv, ta) = «%0»
  ret ta

def pLine4(a : Int * Int * Int * Int * Int * Int * Int * Int * Int) : Unit =
  let (t, «%0») = a
  let (v1, «%1») = «%0»
  let (n1, «%2») = «%1»
  let (v2, «%3») = «%2»
  let (n2, «%4») = «%3»
  let (v3, «%5») = «%4»
  let (n3, «%6») = «%5»
  let (v4, n4) = «%6»
  let «%7» = newOut(64)
  let «%8» = (1, t)
  let «%9» = («%7», «%8»)
  let «%10» = oTag(«%9»)
  let (o, k) = «%10»
  let «%11» = (v1, n1)
  let «%12» = (k, «%11»)
  let «%13» = (o, «%12»)
  let «%14» = oField(«%13»)
  let (o1, k1) = «%14»
  let «%15» = (v2, n2)
  let «%16» = (k1, «%15»)
  let «%17» = (o1, «%16»)
  let «%18» = oField(«%17»)
  let (o2, k2) = «%18»
  let «%19» = (v3, n3)
  let «%20» = (k2, «%19»)
  let «%21» = (o2, «%20»)
  let «%22» = oField(«%21»)
  let (o3, k3) = «%22»
  let «%23» = (v4, n4)
  let «%24» = (k3, «%23»)
  let «%25» = (o3, «%24»)
  let «%26» = oField(«%25»)
  let (o4, k4) = «%26»
  let «%27» = (k4, 10)
  let «%28» = (o4, «%27»)
  let «%29» = oPut(«%28»)
  let (o5, k5) = «%29»
  let «%30» = (o5, k5)
  tail flushK(«%30»)

def tlPrint(a : (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * Int) : Unit =
  let (tl, t) = a
  let «%0» = (tl, 0)
  let ok = tlCell(«%0»)
  let «%1» = (tl, 2)
  let er = tlCell(«%1»)
  let «%2» = (tl, 7)
  let c7 = tlCell(«%2»)
  let «%3» = bits and ok 4294967295
  let «%4» = bits and er 4294967295
  let «%5» = bits shr c7 32
  let «%6» = bits and «%5» 65535
  let «%7» = bits shr c7 48
  let «%8» = («%7», 4)
  let «%9» = (4, «%8»)
  let «%10» = («%6», «%9»)
  let «%11» = (8, «%10»)
  let «%12» = («%4», «%11»)
  let «%13» = (8, «%12»)
  let «%14» = («%3», «%13»)
  let «%15» = (t, «%14»)
  tail pLine4(«%15»)

def dumpWait{d}(a : Dev[d] * Reg[d, 32, rw] * Int) : Reg[d, 32, rw] * Int =
  let (dv, «%0») = a
  let (cal, n) = «%0»
  let «%1» = (dv, cal)
  let rr30 = mmioReadD[d, 32, rw, acq] «%1»
  let (cal1, x) = rr30
  let «%2» = toInt x
  let «%3» = bits and «%2» 9
  if «%3» = 0 then
    let «%4» = (cal1, 1)
    ret «%4»
  else
    if n = 0 then
      let «%4» = (cal1, 0)
      ret «%4»
    else
      let «%4» = bits wsub n 1
      let «%5» = (cal1, «%4»)
      let «%6» = (dv, «%5»)
      tail dumpWait{d}(«%6»)

def gap{d}(a : Dev[d] * Reg[d, 16, rw] * Int) : Reg[d, 16, rw] =
  let (dv, «%0») = a
  let (is, n) = «%0»
  let «%1» = (dv, is)
  let rr32 = mmioReadD[d, 16, rw, acq] «%1»
  let (is1, x) = rr32
  if n = 0 then
    ret is1
  else
    let «%2» = bits wsub n 1
    let «%3» = (is1, «%2»)
    let «%4» = (dv, «%3»)
    tail gap{d}(«%4»)

def linkAb{d}(a : Dev[d] * Reg[d, 32, rw] * Int) : Reg[d, 32, rw] * Int =
  let (dv, «%0») = a
  let (g, t) = «%0»
  let «%1» = (g, 41986)
  let «%2» = (dv, «%1»)
  let «%3» = phyRead{d}(«%2»)
  let (g1, «%4») = «%3»
  let (b, ok1) = «%4»
  let «%5» = (g1, 41994)
  let «%6» = (dv, «%5»)
  let «%7» = phyRead{d}(«%6»)
  let (g2, «%8») = «%7»
  let (l, ok2) = «%8»
  let «%9» = (l, 4)
  let «%10» = (4, «%9»)
  let «%11» = (b, «%10»)
  let «%12» = (t, «%11»)
  let «%13» = pLine(«%12»)
  let «%14» = bits and ok1 ok2
  if «%14» = 1 then
    let «%15» = (g2, 0)
    ret «%15»
  else
    let «%15» = (g2, 7)
    ret «%15»

def ownAt{n}(a : {Loc dev Array[4*n + 4] U32 | ini >= 4*n + 4} * Int[n + 1] * Int) : Int =
  let (d, «%0») = a
  let (sv, k0) = «%0»
  let k = nameI k0
  iflt k < sv as e then
    let e2 = e + e
    let e4 = e2 + e2
    let p0 = d[e4]
    let «%1» = load acq p0
    let v = toInt «%1»
    let «%2» = bits shr v 31
    let «%3» = bits and «%2» 1
    ret «%3»
  else
    ret 1

def anyOwn{n}(a : {Loc dev Array[4*n + 4] U32 | ini >= 4*n + 4} * Int[n + 1] * Int * Int) : Int =
  let (d, «%0») = a
  let (sv, «%1») = «%0»
  let (j, acc) = «%1»
  let «%2» = (sv, j)
  let «%3» = (d, «%2»)
  let «%4» = ownAt{n}(«%3»)
  let o = bits or acc «%4»
  if j = 0 then
    ret o
  else
    let «%5» = bits wsub j 1
    let «%6» = («%5», o)
    let «%7» = (sv, «%6»)
    let «%8» = (d, «%7»)
    tail anyOwn{n}(«%8»)

def dump{d}(a : Dev[d] * Reg[d, 32, rw] * Reg[d, 32, rw] * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * Int * Int) : Reg[d, 32, rw] * Reg[d, 32, rw] * Int =
  let (dv, «%0») = a
  let (cal, «%1») = «%0»
  let (cah, «%2») = «%1»
  let (tl, «%3») = «%2»
  let (t, u) = «%3»
  let ta = tlAddr(tl)
  let «%4» = bits shr ta 32
  let «%5» = cvt U32 «%4»
  let «%6» = (cah, «%5»)
  let «%7» = (dv, «%6»)
  let cah1 = mmioWriteD[d, 32, rw, rel] «%7»
  let «%8» = bits and ta 4294967295
  let «%9» = cvt U32 «%8»
  let «%10» = (cal, «%9»)
  let «%11» = (dv, «%10»)
  let cal1 = mmioWriteD[d, 32, rw, rel] «%11»
  let «%12» = bits and ta 4294967295
  let «%13» = bits or «%12» 8
  let «%14» = cvt U32 «%13»
  let «%15» = (cal1, «%14»)
  let «%16» = (dv, «%15»)
  let cal2 = mmioWriteD[d, 32, rw, rel] «%16»
  let «%17» = txPolls(())
  let «%18» = (cal2, «%17»)
  let «%19» = (dv, «%18»)
  let «%20» = dumpWait{d}(«%19»)
  let (cal3, ok) = «%20»
  if ok = 1 then
    let «%21» = (tl, t)
    let «%22» = tlPrint(«%21»)
    let «%23» = (tl, u)
    let «%24» = rxPrint(«%23»)
    let «%25» = (cah1, 0)
    let «%26» = (cal3, «%25»)
    ret «%26»
  else
    let «%21» = (521510084980, 0)
    let «%22» = (2338623227815618932, «%21»)
    let «%23» = pText(«%22»)
    let «%24» = (cah1, 45)
    let «%25» = (cal3, «%24»)
    ret «%25»

def rxPrint(a : (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * Int) : Unit =
  let (tl, t) = a
  let «%0» = (tl, 1)
  let ok = tlCell(«%0»)
  let «%1» = (tl, 3)
  let c3 = tlCell(«%1»)
  let «%2» = bits and ok 4294967295
  let «%3» = bits and c3 4294967295
  let «%4» = bits shr c3 32
  let «%5» = bits and «%4» 65535
  let «%6» = (0, 0)
  let «%7» = (4, «%6»)
  let «%8» = («%5», «%7»)
  let «%9» = (8, «%8»)
  let «%10» = («%3», «%9»)
  let «%11» = (8, «%10»)
  let «%12» = («%2», «%11»)
  let «%13» = (t, «%12»)
  tail pLine4(«%13»)

def txBusy(st : (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int) : Int =
  let (tx, «%0») = st
  let (bs, mac) = «%0»
  let <n, r> = unpack tx
  let (d, «%1») = r
  let (sv, bd) = «%1»
  let «%2» = txRing(())
  let «%3» = («%2», 0)
  let «%4» = (sv, «%3»)
  let «%5» = (d, «%4»)
  tail anyOwn{n}(«%5»)

def txOwn(a : ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int) * Int) : Int =
  let (st, k) = a
  let (tx, «%0») = st
  let (bs, mac) = «%0»
  let <n, r> = unpack tx
  let (d, «%1») = r
  let (sv, bd) = «%1»
  let «%2» = (sv, k)
  let «%3» = (d, «%2»)
  tail ownAt{n}(«%3»)

def answer(g : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let «%0» = flen(g)
  let (g1, len) = «%0»
  let «%1» = (2048, len)
  let «%2» = below(«%1»)
  if «%2» = 1 then
    let «%3» = (g1, 36)
    ret «%3»
  else
    let «%3» = myIp(())
    let «%4» = (g1, «%3»)
    let «%5» = arpCheck(«%4»)
    let (g2, va) = «%5»
    if va = 1 then
      let «%6» = (22, 6)
      let «%7» = (g2, «%6»)
      let «%8» = rdBE(«%7»)
      let (g3, «%9») = «%8»
      let (k3, sha) = «%9»
      if k3 = 1 then
        let «%10» = bits or 72057594037927936 sha
        let «%11» = (g3, «%10»)
        ret «%11»
      else
        let «%10» = (g3, 50)
        ret «%10»
    else
      let «%6» = myIp(())
      let «%7» = (g2, «%6»)
      let «%8» = echoCheck(«%7»)
      let (g3, ve) = «%8»
      if ve = 0 then
        let «%9» = (40, 2)
        let «%10» = (g3, «%9»)
        let «%11» = rdBE(«%10»)
        let (g4, «%12») = «%11»
        let (k4, sq) = «%12»
        if k4 = 1 then
          let «%13» = bits or 144115188075855872 sq
          let «%14» = (g4, «%13»)
          ret «%14»
        else
          let «%13» = (g4, 50)
          ret «%13»
      else
        let «%9» = myIp(())
        let «%10» = (g3, «%9»)
        let «%11» = arpSender(«%10»)
        let (g4, «%12») = «%11»
        let (vp, smac) = «%12»
        if vp = 0 then
          let «%13» = bits or 216172782113783808 smac
          let «%14» = (g4, «%13»)
          ret «%14»
        else
          if va = 11 then
            let «%13» = (g4, ve)
            ret «%13»
          else
            let «%13» = (g4, va)
            ret «%13»

def devReply{m}(a : {Loc dev Array[m] U8 | ini >= m} * Int[m] * Int * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int =
  let (b, «%0») = a
  let (mv, «%1») = «%0»
  let (base, «%2») = «%1»
  let (g, «%3») = «%2»
  let (mac, kind) = «%3»
  if kind = 1 then
    let «%4» = myIp(())
    let «%5» = (mac, «%4»)
    let «%6» = (g, «%5»)
    let «%7» = (base, «%6»)
    let «%8» = (mv, «%7»)
    let «%9» = (b, «%8»)
    tail devArp{m}(«%9»)
  else
    let «%4» = myIp(())
    let «%5» = (mac, «%4»)
    let «%6» = (g, «%5»)
    let «%7» = (base, «%6»)
    let «%8» = (mv, «%7»)
    let «%9» = (b, «%8»)
    tail devEcho{m}(«%9»)

def txSend(a : ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int) : (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int =
  let (st, «%0») = a
  let (g, «%1») = «%0»
  let (k, kind) = «%1»
  let (tx, «%2») = st
  let (bs, mac) = «%2»
  let <n, r> = unpack tx
  let (d, «%3») = r
  let (sv, bd) = «%3»
  let <m, bt> = unpack bs
  let (b, «%4») = bt
  let (mv, bw) = «%4»
  let «%5» = (sv, k)
  let «%6» = (d, «%5»)
  let «%7» = ownAt{n}(«%6»)
  if «%7» = 0 then
    let base = bits shl k 11
    let «%8» = (mac, kind)
    let «%9» = (g, «%8»)
    let «%10» = (base, «%9»)
    let «%11» = (mv, «%10»)
    let «%12» = (b, «%11»)
    let «%13» = devReply{m}(«%12»)
    let (g1, «%14») = «%13»
    let (s, len) = «%14»
    if s = 0 then
      let «%15» = bw + base
      let «%16» = («%15», len)
      let «%17» = (k, «%16»)
      let «%18» = (sv, «%17»)
      let «%19» = (d, «%18»)
      let sa = txArmAt{n}(«%19»)
      let «%20» = (g1, sa)
      ret «%20»
    else
      let «%15» = (g1, s)
      ret «%15»
  else
    let «%8» = (g, 41)
    ret «%8»

def kindLine(a : Int * Int) : Unit =
  let (kind, val) = a
  if kind = 1 then
    let «%0» = (0, 0)
    let «%1» = (12, «%0»)
    let «%2» = (val, «%1»)
    let «%3» = (123636558100596, «%2»)
    tail pLine(«%3»)
  else
    if kind = 2 then
      let «%0» = (0, 0)
      let «%1» = (4, «%0»)
      let «%2» = (val, «%1»)
      let «%3» = (31358498522560628, «%2»)
      tail pLine(«%3»)
    else
      let «%0» = (0, 0)
      let «%1» = (12, «%0»)
      let «%2» = (val, «%1»)
      let «%3» = (32199633692293234, «%2»)
      tail pLine(«%3»)

def cTake(c : Int) : Int =
  let «%0» = c + 1
  ret «%0»

def cKind(a : Int * Int) : Int =
  let (c, kind) = a
  if kind = 1 then
    let «%0» = c + 65536
    ret «%0»
  else
    if kind = 2 then
      let «%0» = c + 4294967296
      ret «%0»
    else
      ret c

def cDrop(c : Int) : Int =
  let «%0» = c + 281474976710656
  ret «%0»

def serve{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int) * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int) : Reg[d, 8, rw] * Reg[d, 16, rw] * Int * Int =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (st, «%3») = «%2»
  let (r, «%4») = «%3»
  let (f, «%5») = «%4»
  let (k, «%6») = «%5»
  let (cnt, «%7») = «%6»
  let (n, c) = «%7»
  let «%8» = (dv, is)
  let rr46 = mmioReadD[d, 16, rw, acq] «%8»
  let (is1, x) = rr46
  let v = toInt x
  if v = 65535 then
    let «%9» = (44, c)
    let «%10» = (is1, «%9»)
    let «%11» = (tp, «%10»)
    ret «%11»
  else
    let y = txBusy(st)
    let «%9» = cvt U16 63
    let «%10» = (is1, «%9»)
    let «%11» = (dv, «%10»)
    let is2 = mmioWriteD[d, 16, rw, rel] «%11»
    if y = 1 then
      let «%12» = cvt U8 64
      let «%13» = (tp, «%12»)
      let «%14» = (dv, «%13»)
      let tp1 = mmioWriteD[d, 8, rw, rel] «%14»
      let «%15» = (c, y)
      let «%16» = (n, «%15»)
      let «%17» = (cnt, «%16»)
      let «%18» = (k, «%17»)
      let «%19» = (f, «%18»)
      let «%20» = (r, «%19»)
      let «%21» = (st, «%20»)
      let «%22» = (is2, «%21»)
      let «%23» = (tp1, «%22»)
      let «%24» = (dv, «%23»)
      tail serve2{d}(«%24»)
    else
      let «%12» = (c, y)
      let «%13» = (n, «%12»)
      let «%14» = (cnt, «%13»)
      let «%15» = (k, «%14»)
      let «%16» = (f, «%15»)
      let «%17» = (r, «%16»)
      let «%18» = (st, «%17»)
      let «%19» = (is2, «%18»)
      let «%20» = (tp, «%19»)
      let «%21» = (dv, «%20»)
      tail serve2{d}(«%21»)

def serve2{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int) * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int * Int) : Reg[d, 8, rw] * Reg[d, 16, rw] * Int * Int =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (st, «%3») = «%2»
  let (r, «%4») = «%3»
  let (f, «%5») = «%4»
  let (k, «%6») = «%5»
  let (cnt, «%7») = «%6»
  let (n, «%8») = «%7»
  let (c, y) = «%8»
  let «%9» = maxReplies(())
  if cnt = «%9» then
    if y = 0 then
      let «%10» = servePolls(())
      let «%11» = bits wsub «%10» n
      let «%12» = (0, 0)
      let «%13» = (8, «%12»)
      let «%14» = («%11», «%13»)
      let «%15» = (28550397348051060, «%14»)
      let «%16» = pLine(«%15»)
      let «%17» = (0, c)
      let «%18» = (is, «%17»)
      let «%19» = (tp, «%18»)
      ret «%19»
    else
      let «%10» = (c, 1)
      let «%11» = (n, «%10»)
      let «%12» = (cnt, «%11»)
      let «%13» = (k, «%12»)
      let «%14» = (f, «%13»)
      let «%15» = (r, «%14»)
      let «%16» = (st, «%15»)
      let «%17» = (is, «%16»)
      let «%18» = (tp, «%17»)
      let «%19» = (dv, «%18»)
      tail serveIdle{d}(«%19»)
  else
    let «%10» = (st, k)
    let «%11» = txOwn(«%10»)
    if «%11» = 1 then
      let «%12» = (c, 1)
      let «%13» = (n, «%12»)
      let «%14» = (cnt, «%13»)
      let «%15» = (k, «%14»)
      let «%16» = (f, «%15»)
      let «%17» = (r, «%16»)
      let «%18» = (st, «%17»)
      let «%19» = (is, «%18»)
      let «%20» = (tp, «%19»)
      let «%21» = (dv, «%20»)
      tail serveIdle{d}(«%21»)
    else
      let «%12» = (r, f)
      let «%13» = rxTake(«%12»)
      let (r1, «%14») = «%13»
      let (g, v) = «%14»
      if v = 0 then
        let «%15» = answer(g)
        let (g1, kv) = «%15»
        let kind = bits shr kv 56
        let val = bits and kv 72057594037927935
        if kind = 0 then
          let «%16» = (0, 0)
          let «%17» = (2, «%16»)
          let «%18» = (val, «%17»)
          let «%19» = (31641107605518450, «%18»)
          let «%20» = pLine(«%19»)
          let «%21» = cTake(c)
          let «%22» = cDrop(«%21»)
          let «%23» = («%22», 0)
          let «%24» = (n, «%23»)
          let «%25» = (cnt, «%24»)
          let «%26» = (k, «%25»)
          let «%27» = (g1, «%26»)
          let «%28» = (r1, «%27»)
          let «%29» = (st, «%28»)
          let «%30» = (is, «%29»)
          let «%31» = (tp, «%30»)
          let «%32» = (dv, «%31»)
          tail serveNext{d}(«%32»)
        else
          if kind = 3 then
            let «%16» = (kind, val)
            let «%17» = kindLine(«%16»)
            let «%18» = cTake(c)
            let «%19» = («%18», 0)
            let «%20» = (n, «%19»)
            let «%21» = (cnt, «%20»)
            let «%22» = (k, «%21»)
            let «%23» = (g1, «%22»)
            let «%24» = (r1, «%23»)
            let «%25» = (st, «%24»)
            let «%26» = (is, «%25»)
            let «%27» = (tp, «%26»)
            let «%28» = (dv, «%27»)
            tail serveNext{d}(«%28»)
          else
            let «%16» = cTake(c)
            let «%17» = (kind, val)
            let «%18» = («%16», «%17»)
            let «%19» = (n, «%18»)
            let «%20» = (cnt, «%19»)
            let «%21» = (k, «%20»)
            let «%22» = (g1, «%21»)
            let «%23» = (r1, «%22»)
            let «%24» = (st, «%23»)
            let «%25» = (is, «%24»)
            let «%26» = (tp, «%25»)
            let «%27» = (dv, «%26»)
            tail serveTx{d}(«%27»)
      else
        if v = 1 then
          let «%15» = (c, 0)
          let «%16» = (n, «%15»)
          let «%17» = (cnt, «%16»)
          let «%18» = (k, «%17»)
          let «%19» = (g, «%18»)
          let «%20» = (r1, «%19»)
          let «%21» = (st, «%20»)
          let «%22» = (is, «%21»)
          let «%23» = (tp, «%22»)
          let «%24» = (dv, «%23»)
          tail serveIdle{d}(«%24»)
        else
          let «%15» = (v, 63)
          let «%16» = below(«%15»)
          if «%16» = 1 then
            let «%17» = (0, 0)
            let «%18» = (2, «%17»)
            let «%19» = (v, «%18»)
            let «%20» = (31647734488397938, «%19»)
            let «%21» = pLine(«%20»)
            let «%22» = cTake(c)
            let «%23» = cDrop(«%22»)
            let «%24» = («%23», 0)
            let «%25» = (n, «%24»)
            let «%26» = (cnt, «%25»)
            let «%27» = (k, «%26»)
            let «%28» = (g, «%27»)
            let «%29» = (r1, «%28»)
            let «%30» = (st, «%29»)
            let «%31» = (is, «%30»)
            let «%32» = (tp, «%31»)
            let «%33» = (dv, «%32»)
            tail serveNext{d}(«%33»)
          else
            let «%17» = (v, c)
            let «%18» = (is, «%17»)
            let «%19» = (tp, «%18»)
            ret «%19»

def serveTx{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int) * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int * Int * Int) : Reg[d, 8, rw] * Reg[d, 16, rw] * Int * Int =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (st, «%3») = «%2»
  let (r, «%4») = «%3»
  let (f, «%5») = «%4»
  let (k, «%6») = «%5»
  let (cnt, «%7») = «%6»
  let (n, «%8») = «%7»
  let (c, «%9») = «%8»
  let (kind, val) = «%9»
  let «%10» = (k, kind)
  let «%11» = (f, «%10»)
  let «%12» = (st, «%11»)
  let «%13» = txSend(«%12»)
  let (g, s) = «%13»
  if s = 0 then
    let «%14» = cvt U8 64
    let «%15» = (tp, «%14»)
    let «%16» = (dv, «%15»)
    let tp1 = mmioWriteD[d, 8, rw, rel] «%16»
    let «%17» = (kind, val)
    let «%18» = kindLine(«%17»)
    let «%19» = txRing(())
    if k = «%19» then
      let «%20» = cnt + 1
      let «%21» = (c, kind)
      let «%22» = cKind(«%21»)
      let «%23» = («%22», 0)
      let «%24» = (n, «%23»)
      let «%25» = («%20», «%24»)
      let «%26» = (0, «%25»)
      let «%27» = (g, «%26»)
      let «%28» = (r, «%27»)
      let «%29» = (st, «%28»)
      let «%30» = (is, «%29»)
      let «%31» = (tp1, «%30»)
      let «%32» = (dv, «%31»)
      tail serveNext{d}(«%32»)
    else
      let «%20» = k + 1
      let «%21» = cnt + 1
      let «%22» = (c, kind)
      let «%23» = cKind(«%22»)
      let «%24» = («%23», 0)
      let «%25» = (n, «%24»)
      let «%26» = («%21», «%25»)
      let «%27» = («%20», «%26»)
      let «%28» = (g, «%27»)
      let «%29» = (r, «%28»)
      let «%30» = (st, «%29»)
      let «%31» = (is, «%30»)
      let «%32» = (tp1, «%31»)
      let «%33» = (dv, «%32»)
      tail serveNext{d}(«%33»)
  else
    if s = 41 then
      let «%14» = (121459244562548, 0)
      let «%15» = (2338623227815618932, «%14»)
      let «%16» = pText(«%15»)
      let «%17» = (41, c)
      let «%18» = (is, «%17»)
      let «%19» = (tp, «%18»)
      ret «%19»
    else
      let «%14» = (s, c)
      let «%15» = (is, «%14»)
      let «%16» = (tp, «%15»)
      ret «%16»

def serveIdle{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int) * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int * Int) : Reg[d, 8, rw] * Reg[d, 16, rw] * Int * Int =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (st, «%3») = «%2»
  let (r, «%4») = «%3»
  let (f, «%5») = «%4»
  let (k, «%6») = «%5»
  let (cnt, «%7») = «%6»
  let (n, «%8») = «%7»
  let (c, w) = «%8»
  let p = park ()
  let «%9» = (c, w)
  let «%10» = (n, «%9»)
  let «%11» = (cnt, «%10»)
  let «%12» = (k, «%11»)
  let «%13» = (f, «%12»)
  let «%14» = (r, «%13»)
  let «%15» = (st, «%14»)
  let «%16» = (is, «%15»)
  let «%17» = (tp, «%16»)
  let «%18» = (dv, «%17»)
  tail serveNext{d}(«%18»)

def serveNext{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int) * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int * Int) : Reg[d, 8, rw] * Reg[d, 16, rw] * Int * Int =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (st, «%3») = «%2»
  let (r, «%4») = «%3»
  let (f, «%5») = «%4»
  let (k, «%6») = «%5»
  let (cnt, «%7») = «%6»
  let (n, «%8») = «%7»
  let (c, w) = «%8»
  if n = 0 then
    let «%9» = (c, 0)
    let «%10» = (n, «%9»)
    let «%11» = (cnt, «%10»)
    let «%12» = (k, «%11»)
    let «%13» = (f, «%12»)
    let «%14» = (r, «%13»)
    let «%15» = (st, «%14»)
    let «%16» = (is, «%15»)
    let «%17» = (tp, «%16»)
    let «%18» = (dv, «%17»)
    tail serveDrain{d}(«%18»)
  else
    let «%9» = bits wsub n 1
    let «%10» = («%9», c)
    let «%11» = (cnt, «%10»)
    let «%12» = (k, «%11»)
    let «%13» = (f, «%12»)
    let «%14» = (r, «%13»)
    let «%15» = (st, «%14»)
    let «%16» = (is, «%15»)
    let «%17» = (tp, «%16»)
    let «%18» = (dv, «%17»)
    tail serve{d}(«%18»)

def serveDrain{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int) * Ptr own ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * (exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Int * Int * Int * Int * Int) : Reg[d, 8, rw] * Reg[d, 16, rw] * Int * Int =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (st, «%3») = «%2»
  let (r, «%4») = «%3»
  let (f, «%5») = «%4»
  let (k, «%6») = «%5»
  let (cnt, «%7») = «%6»
  let (n, «%8») = «%7»
  let (c, w) = «%8»
  let «%9» = cvt U16 63
  let «%10» = (is, «%9»)
  let «%11» = (dv, «%10»)
  let is1 = mmioWriteD[d, 16, rw, rel] «%11»
  let y = txBusy(st)
  if y = 1 then
    let «%12» = cvt U8 64
    let «%13» = (tp, «%12»)
    let «%14» = (dv, «%13»)
    let tp1 = mmioWriteD[d, 8, rw, rel] «%14»
    let p = park ()
    let «%15» = w + 1
    let «%16» = (c, «%15»)
    let «%17» = (n, «%16»)
    let «%18» = (cnt, «%17»)
    let «%19» = (k, «%18»)
    let «%20» = (f, «%19»)
    let «%21» = (r, «%20»)
    let «%22» = (st, «%21»)
    let «%23» = (is1, «%22»)
    let «%24» = (tp1, «%23»)
    let «%25» = (dv, «%24»)
    tail serveDrain{d}(«%25»)
  else
    if w = 0 then
      let «%12» = (0, 0)
      let «%13» = (8, «%12»)
      let «%14» = (0, «%13»)
      let «%15» = (435778905459, «%14»)
      let «%16» = pLine(«%15»)
      let «%17» = (0, c)
      let «%18» = (is1, «%17»)
      let «%19» = (tp, «%18»)
      ret «%19»
    else
      let «%12» = (0, 0)
      let «%13» = (8, «%12»)
      let «%14» = (w, «%13»)
      let «%15» = (474214396516, «%14»)
      let «%16» = pLine(«%15»)
      let «%17» = (0, 0)
      let «%18» = (8, «%17»)
      let «%19» = (0, «%18»)
      let «%20» = (435778905459, «%19»)
      let «%21» = pLine(«%20»)
      let «%22» = (0, c)
      let «%23» = (is1, «%22»)
      let «%24» = (tp, «%23»)
      ret «%24»

def arpReq{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) : Reg[d, 8, rw] * Reg[d, 16, rw] * Int =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, st) = «%1»
  let (tx, «%2») = st
  let (bs, «%3») = «%2»
  let (mac, «%4») = «%3»
  let (tl, rx) = «%4»
  let «%5» = frameLen(())
  let «%6» = newFrm(«%5»)
  let «%7» = myIp(())
  let «%8» = peerIp(())
  let «%9» = («%7», «%8»)
  let «%10» = (mac, «%9»)
  let «%11» = («%6», «%10»)
  let «%12» = arpRequest(«%11»)
  let (f, ea) = «%12»
  if ea = 0 then
    let <m, bt> = unpack bs
    let (b, «%13») = bt
    let (mv, bw) = «%13»
    let «%14» = flen(f)
    let (f1, len) = «%14»
    let «%15» = (0, len)
    let «%16» = (1, «%15»)
    let «%17» = (f1, «%16»)
    let «%18» = (mv, «%17»)
    let «%19» = (b, «%18»)
    let «%20» = toDev{m}(«%19»)
    let (f2, ok) = «%20»
    if ok = 1 then
      let <n, rt> = unpack tx
      let (d0, «%21») = rt
      let (sv, bd) = «%21»
      let «%22» = (bw, len)
      let «%23» = (0, «%22»)
      let «%24» = (sv, «%23»)
      let «%25» = (d0, «%24»)
      let sa = txArmAt{n}(«%25»)
      if sa = 0 then
        let «%26» = cvt U8 64
        let «%27» = (tp, «%26»)
        let «%28» = (dv, «%27»)
        let tp1 = mmioWriteD[d, 8, rw, rel] «%28»
        let «%29» = servePolls(())
        let «%30» = (0, «%29»)
        let «%31» = (sv, «%30»)
        let «%32» = (d0, «%31»)
        let «%33» = (is, «%32»)
        let «%34» = (dv, «%33»)
        let «%35» = txWaitI{d, n}(«%34»)
        let (is1, «%36») = «%35»
        let (sw, v) = «%36»
        let «%37» = (v, 8)
        let «%38» = (2, «%37»)
        let «%39» = (0, «%38»)
        let «%40» = (30836, «%39»)
        let «%41» = pLine(«%40»)
        let «%42» = (is1, sw)
        let «%43» = (tp1, «%42»)
        ret «%43»
      else
        let «%26» = (is, sa)
        let «%27» = (tp, «%26»)
        ret «%27»
    else
      let «%21» = (is, 38)
      let «%22» = (tp, «%21»)
      ret «%22»
  else
    let «%13» = (is, 37)
    let «%14» = (tp, «%13»)
    ret «%14»

def serveAll{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) : Reg[d, 8, rw] * Reg[d, 16, rw] * Int * Int =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, st) = «%1»
  let (tx, «%2») = st
  let (bs, «%3») = «%2»
  let (mac, «%4») = «%3»
  let (tl, rs) = «%4»
  let «%5» = rxOpen(rs)
  let «%6» = rxBuf(«%5»)
  let (r1, f) = «%6»
  let «%7» = (bs, mac)
  let «%8» = (tx, «%7»)
  let «%9» = servePolls(())
  let «%10» = («%9», 0)
  let «%11» = (0, «%10»)
  let «%12» = (1, «%11»)
  let «%13» = (f, «%12»)
  let «%14» = (r1, «%13»)
  let «%15» = («%8», «%14»)
  let «%16» = (is, «%15»)
  let «%17» = (tp, «%16»)
  let «%18» = (dv, «%17»)
  tail serve{d}(«%18»)

def diag{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (g, «%3») = «%2»
  let (cmd, «%4») = «%3»
  let (txc, «%5») = «%4»
  let (cal, «%6») = «%5»
  let (cah, st) = «%6»
  let (tx, «%7») = st
  let (bs, «%8») = «%7»
  let (mac, «%9») = «%8»
  let (tl, rx) = «%9»
  let «%10» = myIp(())
  let «%11» = peerIp(())
  let «%12» = («%11», 8)
  let «%13» = (8, «%12»)
  let «%14» = («%10», «%13»)
  let «%15» = (28777, «%14»)
  let «%16» = pLine(«%15»)
  let «%17» = (g, 207960828268)
  let «%18» = (dv, «%17»)
  let «%19» = linkAb{d}(«%18»)
  let (g1, sl0) = «%19»
  let «%20» = (53298068218228, 207978002546)
  let «%21» = (tl, «%20»)
  let «%22» = (cah, «%21»)
  let «%23» = (cal, «%22»)
  let «%24» = (dv, «%23»)
  let «%25» = dump{d}(«%24»)
  let (cal1, «%26») = «%25»
  let (cah1, s0) = «%26»
  let is1 = is
  let «%27» = (g1, 212255795564)
  let «%28» = (dv, «%27»)
  let «%29» = linkAb{d}(«%28»)
  let (g2, sl1) = «%29»
  let «%30» = (is1, st)
  let «%31» = (tp, «%30»)
  let «%32» = (dv, «%31»)
  let «%33» = arpReq{d}(«%32»)
  let (tp1, «%34») = «%33»
  let (is3, sq) = «%34»
  let «%35» = (is3, st)
  let «%36» = (tp1, «%35»)
  let «%37» = (dv, «%36»)
  let «%38» = serveAll{d}(«%37»)
  let (tp2, «%39») = «%38»
  let (is2, «%40») = «%39»
  let (ss, c) = «%40»
  let «%41» = bits and c 65535
  let «%42» = bits shr c 16
  let «%43» = bits and «%42» 65535
  let «%44» = bits shr c 32
  let «%45» = bits and «%44» 65535
  let «%46» = bits shr c 48
  let «%47» = («%46», 4)
  let «%48» = (4, «%47»)
  let «%49» = («%45», «%48»)
  let «%50» = (4, «%49»)
  let «%51» = («%43», «%50»)
  let «%52» = (4, «%51»)
  let «%53» = («%41», «%52»)
  let «%54» = (500069396323, «%53»)
  let «%55» = pLine4(«%54»)
  let «%56» = (54397579846004, 212272969842)
  let «%57» = (tl, «%56»)
  let «%58» = (cah1, «%57»)
  let «%59» = (cal1, «%58»)
  let «%60» = (dv, «%59»)
  let «%61» = dump{d}(«%60»)
  let (cal2, «%62») = «%61»
  let (cah2, s1) = «%62»
  let «%63» = (sl0, s0)
  let «%64» = first(«%63»)
  let «%65» = (sl1, sq)
  let «%66» = first(«%65»)
  let «%67» = («%64», «%66»)
  let «%68» = first(«%67»)
  let «%69» = (ss, s1)
  let «%70» = first(«%69»)
  let «%71» = («%68», «%70»)
  let «%72» = first(«%71»)
  let «%73» = (dv, «%72»)
  tail sFail{d}(«%73»)

def linkPolls(u : Unit) : Int =
  ret 30000000

def linkUp{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (g, «%3») = «%2»
  let (cmd, «%4») = «%3»
  let (txc, «%5») = «%4»
  let (cal, «%6») = «%5»
  let (cah, st) = «%6»
  let «%7» = (g, 42036)
  let «%8» = (dv, «%7»)
  let «%9» = phyRead{d}(«%8»)
  let (g1, «%10») = «%9»
  let (s, ok) = «%10»
  if ok = 0 then
    let «%11» = (dv, 7)
    tail sFail{d}(«%11»)
  else
    let sp = speedOf(s)
    let «%11» = bits and s 4
    if «%11» = 0 then
      let «%12» = (dv, 17)
      tail sFail{d}(«%12»)
    else
      if sp = 0 then
        let «%12» = (dv, 17)
        tail sFail{d}(«%12»)
      else
        let «%12» = speedText(sp)
        let «%13» = duplexText(s)
        let «%14» = («%12», «%13»)
        let «%15» = (2337496988707088748, «%14»)
        let «%16» = pText(«%15»)
        let «%17» = (cah, st)
        let «%18» = (cal, «%17»)
        let «%19» = (txc, «%18»)
        let «%20» = (cmd, «%19»)
        let «%21» = (g1, «%20»)
        let «%22» = (is, «%21»)
        let «%23» = (tp, «%22»)
        let «%24» = (dv, «%23»)
        tail diag{d}(«%24»)

def loop{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * Int * Int) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (g, «%3») = «%2»
  let (cmd, «%4») = «%3»
  let (txc, «%5») = «%4»
  let (cal, «%6») = «%5»
  let (cah, «%7») = «%6»
  let (st, «%8») = «%7»
  let (n, k) = «%8»
  let «%9» = (dv, is)
  let rr16 = mmioReadD[d, 16, rw, acq] «%9»
  let (is1, x) = rr16
  let v = toInt x
  if v = 65535 then
    let «%10» = (dv, 18)
    tail sFail{d}(«%10»)
  else
    let «%10» = cvt U16 63
    let «%11» = (is1, «%10»)
    let «%12» = (dv, «%11»)
    let is2 = mmioWriteD[d, 16, rw, rel] «%12»
    let «%13» = (st, n)
    let «%14» = (cah, «%13»)
    let «%15» = (cal, «%14»)
    let «%16» = (txc, «%15»)
    let «%17» = (cmd, «%16»)
    let «%18» = (g, «%17»)
    let «%19» = (is2, «%18»)
    let «%20» = (tp, «%19»)
    let «%21» = (dv, «%20»)
    tail bmsr{d}(«%21»)

def loopW{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * Int * Int) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (g, «%3») = «%2»
  let (cmd, «%4») = «%3»
  let (txc, «%5») = «%4»
  let (cal, «%6») = «%5»
  let (cah, «%7») = «%6»
  let (st, «%8») = «%7»
  let (n, k) = «%8»
  let p = park ()
  let «%9» = (n, k)
  let «%10» = (st, «%9»)
  let «%11» = (cah, «%10»)
  let «%12» = (cal, «%11»)
  let «%13» = (txc, «%12»)
  let «%14» = (cmd, «%13»)
  let «%15» = (g, «%14»)
  let «%16» = (is, «%15»)
  let «%17» = (tp, «%16»)
  let «%18» = (dv, «%17»)
  tail loop{d}(«%18»)

def bmsr{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * Int) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (g, «%3») = «%2»
  let (cmd, «%4») = «%3»
  let (txc, «%5») = «%4»
  let (cal, «%6») = «%5»
  let (cah, «%7») = «%6»
  let (st, n) = «%7»
  let «%8» = linkWaitAn(())
  if «%8» = 1 then
    let «%9» = (st, n)
    let «%10» = (cah, «%9»)
    let «%11» = (cal, «%10»)
    let «%12» = (txc, «%11»)
    let «%13» = (cmd, «%12»)
    let «%14» = (g, «%13»)
    let «%15» = (is, «%14»)
    let «%16» = (tp, «%15»)
    let «%17» = (dv, «%16»)
    tail bmsrAn{d}(«%17»)
  else
    let «%9» = (g, 41986)
    let «%10» = (dv, «%9»)
    let «%11» = phyRead{d}(«%10»)
    let (g1, «%12») = «%11»
    let (b, ok) = «%12»
    if ok = 0 then
      let «%13» = (dv, 7)
      tail sFail{d}(«%13»)
    else
      let «%13» = bits and b 4
      if «%13» = 0 then
        if n = 0 then
          let «%14» = (1802398060, 0)
          let «%15» = (2338623227815618932, «%14»)
          let «%16» = pText(«%15»)
          let «%17» = (dv, 16)
          tail sFail{d}(«%17»)
        else
          let «%14» = bits wsub n 1
          let «%15» = («%14», 255)
          let «%16» = (st, «%15»)
          let «%17» = (cah, «%16»)
          let «%18» = (cal, «%17»)
          let «%19» = (txc, «%18»)
          let «%20» = (cmd, «%19»)
          let «%21» = (g1, «%20»)
          let «%22» = (is, «%21»)
          let «%23» = (tp, «%22»)
          let «%24» = (dv, «%23»)
          tail loopW{d}(«%24»)
      else
        let «%14» = (cah, st)
        let «%15» = (cal, «%14»)
        let «%16» = (txc, «%15»)
        let «%17» = (cmd, «%16»)
        let «%18» = (g1, «%17»)
        let «%19» = (is, «%18»)
        let «%20» = (tp, «%19»)
        let «%21» = (dv, «%20»)
        tail linkUp{d}(«%21»)

def bmsrAn{d}(a : Dev[d] * Reg[d, 8, rw] * Reg[d, 16, rw] * Reg[d, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * ((exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * Int[a + 1] * Int) * (exists a. {Loc dev Array[a] U8 | ini >= a} * Int[a] * Int) * Int * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int) * (exists a. {Loc dev Array[4*a + 4] U32 | ini >= 4*a + 4} * {Loc pub Array[a + 1] Int | ini >= a + 1} * Int[a + 1]) * (exists a. {Loc dev Array[a] U64 | ini >= a} * Int[a] * Int)) * Int) : (exists a. Dev[a] * Int) * Unit =
  let (dv, «%0») = a
  let (tp, «%1») = «%0»
  let (is, «%2») = «%1»
  let (g, «%3») = «%2»
  let (cmd, «%4») = «%3»
  let (txc, «%5») = «%4»
  let (cal, «%6») = «%5»
  let (cah, «%7») = «%6»
  let (st, n) = «%7»
  let «%8» = (g, 41986)
  let «%9» = (dv, «%8»)
  let «%10» = phyRead{d}(«%9»)
  let (g1, «%11») = «%10»
  let (b1, ok1) = «%11»
  let «%12» = (g1, 41986)
  let «%13» = (dv, «%12»)
  let «%14» = phyRead{d}(«%13»)
  let (g2, «%15») = «%14»
  let (b2, ok2) = «%15»
  if ok1 = 0 then
    let «%16» = (dv, 7)
    tail sFail{d}(«%16»)
  else
    if ok2 = 0 then
      let «%16» = (dv, 7)
      tail sFail{d}(«%16»)
    else
      let «%16» = bits and b2 36
      if «%16» = 36 then
        let lp = linkPolls(())
        let «%17» = bits shl b1 16
        let «%18» = bits or «%17» b2
        let «%19» = bits wsub lp n
        let «%20» = («%19», 8)
        let «%21» = (8, «%20»)
        let «%22» = («%18», «%21»)
        let «%23» = (1953063287, «%22»)
        let «%24» = pLine(«%23»)
        let «%25» = (cah, st)
        let «%26» = (cal, «%25»)
        let «%27» = (txc, «%26»)
        let «%28» = (cmd, «%27»)
        let «%29» = (g2, «%28»)
        let «%30» = (is, «%29»)
        let «%31» = (tp, «%30»)
        let «%32» = (dv, «%31»)
        tail linkUp{d}(«%32»)
      else
        if n = 0 then
          let «%17» = (1802398060, 0)
          let «%18» = (2338623227815618932, «%17»)
          let «%19» = pText(«%18»)
          let «%20» = (dv, 16)
          tail sFail{d}(«%20»)
        else
          let «%17» = bits wsub n 1
          let «%18» = («%17», 255)
          let «%19» = (st, «%18»)
          let «%20» = (cah, «%19»)
          let «%21» = (cal, «%20»)
          let «%22» = (txc, «%21»)
          let «%23» = (cmd, «%22»)
          let «%24» = (g2, «%23»)
          let «%25» = (is, «%24»)
          let «%26» = (tp, «%25»)
          let «%27» = (dv, «%26»)
          tail loopW{d}(«%27»)

restricted[fuel 8, stack 4] def wakeH(e : Ptr pub ThreadId) : Unit =
  let t = load acq e
  let w = unpark t
  ret ()

def setup(a : Unit * (exists a. Dev[a] * ((exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64)) * (exists b. Win[a, b, align 12, ro, 32] * Int[b]))) : (exists a. Dev[a] * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64)) * Int =
  let (u0, pk) = a
  let <d, p> = unpack pk
  let (dv, ps) = p
  let (pcs, cw) = ps
  let (q0, «%0») = pcs
  let (q1, «%1») = «%0»
  let (q2, «%2») = «%1»
  let (q3, «%3») = «%2»
  let (q4, «%4») = «%3»
  let (q5, «%5») = «%4»
  let (q6, «%6») = «%5»
  let (q7, «%7») = «%6»
  let (q8, «%8») = «%7»
  let (q9, «%9») = «%8»
  let (q10, «%10») = «%9»
  let (q11, «%11») = «%10»
  let (q12, «%12») = «%11»
  let (q13, «%13») = «%12»
  let (q14, «%14») = «%13»
  let (q15, «%15») = «%14»
  let (q16, q17) = «%15»
  let c = (dv, q6)
  let r = pack c at d : exists a. Dev[a] * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64)
  let z = 0
  let «%16» = (r, z)
  ret «%16»

def main(m : (exists a. Dev[a] * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64)) * ThreadId * (exists a. (exists b. Ptr pub (Word[b, Mutex] * Ptr[b] (exists (α : {share, noOwn}). Code(Ptr pub α, Unit; restricted 8 4) * Ptr pub α) * Ptr pub ThreadId * Line[a])) * Line[a])) : Int =
  let (pk0, dl) = m
  let (dz, lp) = dl
  let t = current ()
  let <l, g> = unpack lp
  let (sp, ln) = g
  let <r, s> = unpack sp
  let c0 = new[ThreadId] t
  let e = publish c0
  let f = fnptr wakeH
  let c = (f, e)
  let hp = pack c at [ThreadId] : exists (α : {share, noOwn}). Code(Ptr pub α, Unit; restricted 8 4) * Ptr pub α
  let sg = (s, ln)
  let a2 = (sg, hp)
  let res = rebind{r, l}(a2)
  let «%0» = runW(pk0)
  let (cb, u) = «%0»
  let <e2, p> = unpack cb
  let (dv, st) = p
  if st = 0 then
    ret 0
  else
    tail fail(st)
