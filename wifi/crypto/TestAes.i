-- Interface of TestAes.u: helpers shared by the AES-based tests.
-- Importers see the 3 blocks below; nothing is private.

def put4P{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * U32) : Int
def set4P{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * U32 * U32 * U32 * U32) : Int
def set4{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * U32 * U32 * U32 * U32) : {Loc own Array[n] U8 | ini >= n} * Int
