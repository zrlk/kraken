-- Interface of Ring.u: one virtio split virtqueue, driver side, and its type Ring.
-- Importers see the 6 blocks below and type Ring; the other 4 blocks of Ring.u are private.

type Ring = exists a. {Loc pub Array[4*a+4] U64 | ini >= 4*a+4} * {Loc pub Array[a+4] U16 | ini >= a+4} * {Loc pub Array[4*a+7] U16 | ini >= 4*a+7} * {Loc pub Array[a+4] Int | ini >= a+4} * Int[a+1]

def ringNew(a : Int * Int * Int * Int * Int) : Ptr own Ring * Int
def ringSize(r : Ring) : Int
def ringState(r : Ring) : Int * Int * Int
def ringPost(a : Ring * Int * Int) : Int
def ringReap(r : Ring) : Int * Int * Int
def ringPoll(a : Ring * Int) : Int * Int * Int
