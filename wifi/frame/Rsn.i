-- Interface of Rsn.u: the RSN element: parse, policy check, build, compare.
-- Importers see the 4 blocks below; the other 11 blocks of Rsn.u are private.

def rsnParse{n, o}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int * {Loc pub Array[o] U32 | ini >= o} * Int[o]) : Int
def rsnPolicy{o}(a : {Loc pub Array[o] U32 | ini >= o} * Int[o]) : Int * Int
def rsnBuild{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Int
def rsnSame{m, n}(a : {Loc pub Array[m] U8 | ini >= m} * Int[m] * Int * {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int) : Int
