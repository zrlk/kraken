-- Interface of Pbkdf2.u: PBKDF2-HMAC-SHA1 and the WPA2 PMK from a passphrase.
-- Importers see the 2 blocks below; the other 2 blocks of Pbkdf2.u are private.

def pbkdf2{p, s, o}(a : {Loc own Array[p] U8 | ini >= p} * Int[p] * {Loc pub Array[s] U8 | ini >= s} * Int[s] * Int * {Loc own Array[o] U8 | ini >= o} * Int[o]) : {Loc own Array[p] U8 | ini >= p} * {Loc own Array[o] U8 | ini >= o}
def wpaPmk{p, s, o}(a : {Loc own Array[p] U8 | ini >= p} * Int[p] * {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc own Array[o] U8 | ini >= o} * Int[o]) : {Loc own Array[p] U8 | ini >= p} * {Loc own Array[o] U8 | ini >= o}
