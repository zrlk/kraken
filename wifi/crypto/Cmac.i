-- Interface of Cmac.u: AES-128-CMAC and the BIP-CMAC-128 MIC.
-- Importers see the 4 blocks below; the other 10 blocks of Cmac.u are private.

def cmacKey{k, n}(a : {Loc own Array[k] U8 | ini >= k} * Int[k] * {Loc own Array[n] U8 | ini >= n} * Int[n]) : {Loc own Array[k] U8 | ini >= k} * {Loc own Array[n] U8 | ini >= n}
def cmacP{n, k}(a : {Loc own Array[k] U8 | ini >= k} * Int[k] * {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : {Loc own Array[k] U8 | ini >= k}
def bipCheck{n, k}(a : {Loc own Array[k] U8 | ini >= k} * Int[k] * {Loc pub Array[n] U8 | ini >= n} * Int[n]) : {Loc own Array[k] U8 | ini >= k} * Int
def bipSet{n, k}(a : {Loc own Array[k] U8 | ini >= k} * Int[k] * {Loc pub Array[n] U8 | ini >= n} * Int[n]) : {Loc own Array[k] U8 | ini >= k} * Int
