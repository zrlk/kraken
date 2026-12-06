-- Interface of Bytes.u: helpers for published byte buffers of U8 with the length as an index.
-- Importers see the 19 blocks below; nothing is private.

def getB{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int) : U8
def putB{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * U8) : Unit
def put4{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * U32) : Unit
def get4{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int) : U32
def fillB{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int * U8) : Unit
def copyB{m, n}(a : {Loc pub Array[m] U8 | ini >= m} * Int[m] * Int * {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Unit
def diffB{m, n}(a : {Loc pub Array[m] U8 | ini >= m} * Int[m] * Int * {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Int
def lessB{m, n}(a : {Loc pub Array[m] U8 | ini >= m} * Int[m] * Int * {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Int
def bFits(a : Int * Int * Int) : Int
def putBc{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * U8) : Int
def put2c{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Int
def put4c{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * U32) : Int
def fillBc{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int * U8) : Int
def copyBc{m, n}(a : {Loc pub Array[m] U8 | ini >= m} * Int[m] * Int * {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Int
def bMust(s : Int) : Int
def putBx{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * U8) : Unit
def put2x{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : Unit
def put4x{n}(a : {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * U32) : Unit
def bFixed(a : Int * Int) : Int
