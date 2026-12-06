-- Interface of Tcheck.u: test helpers for the frame tests (exit codes).
-- Importers see the 5 blocks below; nothing is private.

def tCode(a : Int * Int) : Int
def tFirst(a : Int * Int) : Int
def tEq(a : Int * Int * Int) : Int
def tPair(a : Int * Int * Int * Int) : Int
def tBytes{m, n}(a : {Loc pub Array[m] U8 | ini >= m} * Int[m] * {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Int
