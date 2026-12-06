-- Interface of KeyWrap.u: AES key wrap and unwrap with a 128-bit KEK.
-- Importers see the 2 blocks below; the other 9 blocks of KeyWrap.u are private.

def aesUnwrap{k, r, o}(a : {Loc own Array[k] U8 | ini >= k} * Int[k] * {Loc pub Array[r] U8 | ini >= r} * Int[r] * Int * Int * {Loc own Array[o] U8 | ini >= o} * Int[o]) : {Loc own Array[k] U8 | ini >= k} * {Loc own Array[o] U8 | ini >= o} * Int
def aesWrap{k, n, r}(a : {Loc own Array[k] U8 | ini >= k} * Int[k] * {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * {Loc pub Array[r] U8 | ini >= r} * Int[r]) : {Loc own Array[k] U8 | ini >= k} * {Loc own Array[n] U8 | ini >= n} * Int
