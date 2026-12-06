-- Interface of Ie.u: IEEE 802.11 elements: find, check, vendor element.
-- Importers see the 3 blocks below; the other 1 block of Ie.u is private.

def ieFind{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int * Int) : Int * Int
def ieOk{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Int
def ieVendor{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int * Int * Int) : Int * Int
