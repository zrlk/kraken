-- Interface of Print.u: the output extern print.
-- Importers see the block below; the other 1 block of Print.u is private.

def print{m}(a : ({Loc pub Array[m] LanesU8 | ini >= m} * Int[m]) * Int) : Unit
