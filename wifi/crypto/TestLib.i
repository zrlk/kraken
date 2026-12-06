-- Interface of TestLib.u: helpers shared by the Wi-Fi library tests.
-- Importers see the 2 blocks below; the other 1 block of TestLib.u is private.

def code(a : Int * Int) : Int
def ramp{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int * Int) : Int
