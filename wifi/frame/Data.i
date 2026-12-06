-- Interface of Data.u: EAPOL in IEEE 802.11 data frames: wrap and find.
-- Importers see the 2 blocks below; the other 2 blocks of Data.u are private.

def dEapolWrap{s, e, t}(a : {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc pub Array[e] U8 | ini >= e} * Int[e] * Int * {Loc pub Array[t] U8 | ini >= t} * Int[t] * Int) : Int
def dEapolFind{r, s}(a : {Loc pub Array[r] U8 | ini >= r} * Int[r] * Int * {Loc pub Array[s] U8 | ini >= s} * Int[s]) : Int * Int * Int
