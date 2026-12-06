-- Interface of OBytes.u: own byte buffers for key material.
-- Importers see the 12 blocks below; the other block of OBytes.u is private.

def getO{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int) : {Loc own Array[n] U8 | ini >= n} * U8
def byteO{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int) : {Loc own Array[n] U8 | ini >= n} * Int
def putO{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * U8) : {Loc own Array[n] U8 | ini >= n}
def put4O{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * U32) : {Loc own Array[n] U8 | ini >= n}
def get4O{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int) : {Loc own Array[n] U8 | ini >= n} * U32
def fillO{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * Int * U8) : {Loc own Array[n] U8 | ini >= n}
def copyOO{m, n}(a : {Loc own Array[m] U8 | ini >= m} * Int[m] * Int * {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * Int) : {Loc own Array[m] U8 | ini >= m} * {Loc own Array[n] U8 | ini >= n}
def diffOP{m, n}(a : {Loc own Array[m] U8 | ini >= m} * Int[m] * Int * {Loc pub Array[n] U8 | ini >= n} * Int[n] * Int * Int) : {Loc own Array[m] U8 | ini >= m} * Int
def copyO{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * Int * Int) : {Loc own Array[n] U8 | ini >= n}
def put4Oc{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * U32) : {Loc own Array[n] U8 | ini >= n} * Int
def fillOc{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * Int * U8) : {Loc own Array[n] U8 | ini >= n} * Int
def putOc{n}(a : {Loc own Array[n] U8 | ini >= n} * Int[n] * Int * U8) : {Loc own Array[n] U8 | ini >= n} * Int
