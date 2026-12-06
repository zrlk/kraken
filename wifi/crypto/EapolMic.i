-- Interface of EapolMic.u: the EAPOL-Key MIC (HMAC-SHA1-128): set and check.
-- Importers see the 5 blocks below; the other 3 blocks of EapolMic.u are private.

def micKey{n, k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc own Array[n] U8 | ini >= n} * Int[n]) : {Loc own Array[k] U32 | ini >= k} * {Loc own Array[n] U8 | ini >= n}
def micSet{f, k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc pub Array[f] U8 | ini >= f} * Int[f]) : {Loc own Array[k] U32 | ini >= k} * Int
def micSetN{f, k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc pub Array[f] U8 | ini >= f} * Int[f] * Int) : {Loc own Array[k] U32 | ini >= k} * Int
def micCheck{f, k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc pub Array[f] U8 | ini >= f} * Int[f]) : {Loc own Array[k] U32 | ini >= k} * Int
def micCheckN{f, k}(a : {Loc own Array[k] U32 | ini >= k} * Int[k] * {Loc pub Array[f] U8 | ini >= f} * Int[f] * Int) : {Loc own Array[k] U32 | ini >= k} * Int
