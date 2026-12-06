-- Interface of Prf.u: the IEEE 802.11 PRF and the pairwise key derivation.
-- Importers see the 3 blocks below; the other 2 blocks of Prf.u are private.

def prf{n, a, b, o}(z : {Loc own Array[n] U8 | ini >= n} * Int[n] * {Loc pub Array[a] U8 | ini >= a} * Int[a] * {Loc pub Array[b] U8 | ini >= b} * Int[b] * {Loc own Array[o] U8 | ini >= o} * Int[o]) : {Loc own Array[n] U8 | ini >= n} * {Loc own Array[o] U8 | ini >= o}
def ptkS{p, s, o}(a : {Loc own Array[p] U8 | ini >= p} * Int[p] * {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc own Array[o] U8 | ini >= o} * Int[o]) : {Loc own Array[p] U8 | ini >= p} * {Loc own Array[o] U8 | ini >= o}
def ptk{p, x, y, s, t, o}(a : {Loc own Array[p] U8 | ini >= p} * Int[p] * {Loc pub Array[x] U8 | ini >= x} * Int[x] * {Loc pub Array[y] U8 | ini >= y} * Int[y] * {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc pub Array[t] U8 | ini >= t} * Int[t] * {Loc own Array[o] U8 | ini >= o} * Int[o]) : {Loc own Array[p] U8 | ini >= p} * {Loc own Array[o] U8 | ini >= o}
