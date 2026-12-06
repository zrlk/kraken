-- Interface of Supp.u: the supplicant (4-way and group key handshakes).
-- Importers see the block below; the other 15 blocks of Supp.u are private.

def supp{k, q, s, r, t}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc own Array[q] U8 | ini >= q} * Int[q] * {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc pub Array[r] U8 | ini >= r} * Int[r] * {Loc pub Array[t] U8 | ini >= t} * Int[t]) : {Loc own Array[k] U32 | ini >= k} * {Loc own Array[q] U8 | ini >= q} * Int * Int
