-- Interface of Fb.u: frame field helpers over published byte buffers.
-- Importers see the 11 blocks below; the other 3 blocks of Fb.u are private.

def fLe(a : Int * Int) : Int
def fSub(a : Int * Int) : Int
def fTimes4(x : Int) : Int
def fByte{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int) : Int
def fLe16{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int) : Int
def fBe16{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int) : Int
def fGetW{n}(a : {Loc pub Array[n] U32 | ini >= n} * Int[n] * Int) : U32
def fPutW{n}(a : {Loc pub Array[n] U32 | ini >= n} * Int[n] * Int * U32) : Unit
def fPutc{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Int
def fPutLe16c{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Int
def fBcastc{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int) : Int
