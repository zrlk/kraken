-- Interface of Sta.u: the station: start and one received frame per call.
-- Importers see the 2 blocks below; the other 21 blocks of Sta.u are private.

def staStart{i, s, t}(a : {Loc pub Array[i] U8 | ini >= i} * Int[i] * {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc pub Array[t] U8 | ini >= t} * Int[t]) : Int
def sta{k, q, s, i, r, o, e, f, t}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc own Array[q] U8 | ini >= q} * Int[q] * {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc pub Array[i] U8 | ini >= i} * Int[i] * {Loc pub Array[r] U8 | ini >= r} * Int[r] * Int * {Loc pub Array[o] U32 | ini >= o} * Int[o] * {Loc pub Array[e] U8 | ini >= e} * Int[e] * {Loc pub Array[f] U8 | ini >= f} * Int[f] * {Loc pub Array[t] U8 | ini >= t} * Int[t]) : {Loc own Array[k] U32 | ini >= k} * {Loc own Array[q] U8 | ini >= q} * Int * Int
