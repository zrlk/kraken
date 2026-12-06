-- Interface of Aes.u: AES-128 key expansion, block encryption and decryption, and the context buffer helpers.
-- Importers see the 9 blocks below; the other 14 blocks of Aes.u are private.

def aesFill{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * Int * U8) : {Loc own Array[n] U8 | ini >= n}
def aesMove{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * Int * Int) : {Loc own Array[n] U8 | ini >= n}
def aesXor{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * Int * Int) : {Loc own Array[n] U8 | ini >= n}
def aesSub(a : Int * Int) : Int
def aesInit{k}(a : {Loc own Array[k] U8 | ini >= k} * Int[k]) : {Loc own Array[k] U8 | ini >= k}
def aesKey{k, n}(a : {Loc own Array[k] U8 | ini >= k} * Int[k] * {Loc own Array[n] U8 | ini >= n} * Int[n]) : {Loc own Array[k] U8 | ini >= k} * {Loc own Array[n] U8 | ini >= n}
def aesEnc{k}(a : {Loc own Array[k] U8 | ini >= k} * Int[k]) : {Loc own Array[k] U8 | ini >= k}
def aesDec{k}(a : {Loc own Array[k] U8 | ini >= k} * Int[k]) : {Loc own Array[k] U8 | ini >= k}
def aesWipe{k}(a : {Loc own Array[k] U8 | ini >= k} * Int[k]) : {Loc own Array[k] U8 | ini >= k}
