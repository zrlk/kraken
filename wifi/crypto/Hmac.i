-- Interface of Hmac.u: HMAC-SHA1 on a SHA-1 context.
-- Importers see the 3 blocks below; the other 7 blocks of Hmac.u are private.

def hmacKey{n, k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc own Array[n] U8 | ini >= n} * Int[n]) : {Loc own Array[k] U32 | ini >= k} * {Loc own Array[n] U8 | ini >= n}
def hmacP{n, k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc pub Array[n] U8 | ini >= n} * Int[n]) : {Loc own Array[k] U32 | ini >= k}
def hmac20{k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k]) : {Loc own Array[k] U32 | ini >= k}
