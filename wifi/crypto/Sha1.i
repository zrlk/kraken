-- Interface of Sha1.u: SHA-1 over a caller-owned context, and the context type St.
-- Importers see the 13 blocks below and type St; the other 19 blocks of Sha1.u are private.

type St = U32 * U32 * U32 * U32 * U32

def rd{k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * Int) : {Loc own Array[k] U32 | ini >= k} * U32
def wr{k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * Int * U32) : {Loc own Array[k] U32 | ini >= k}
def mov5{k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * Int * Int * Int) : {Loc own Array[k] U32 | ini >= k}
def sha1Init{k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k]) : {Loc own Array[k] U32 | ini >= k}
def back(a : Int * Int) : Int
def sha1Compress{k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k]) : {Loc own Array[k] U32 | ini >= k}
def sha1P{n, k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : {Loc own Array[k] U32 | ini >= k}
def sha1O{n, k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * Int) : {Loc own Array[k] U32 | ini >= k} * {Loc own Array[n] U8 | ini >= n}
def take5{k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * Int) : St
def sha1{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n]) : St
def outSt{o, k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * Int * {Loc own Array[o] U8 | ini >= o} * Int[o] * Int * Int) : {Loc own Array[k] U32 | ini >= k} * {Loc own Array[o] U8 | ini >= o}
def getSt{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int) : St
def diffSt(a : St * St * Int) : Int
