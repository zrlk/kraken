-- Interface of RingDev.u: the device side of the virtqueue, for the ring tests.
-- Importers see the 7 blocks below; the other 1 block of RingDev.u is private.

import Ring

def devAvail(a : Ring * Int) : Int * Int
def devElem(a : Ring * Int * Int * Int) : Unit
def devIdx(a : Ring * Int) : Unit
def devUsed(a : Ring * Int * Int * Int) : Unit
def pSVW(a : Int * Int * Int) : Unit
def pState(r : Ring) : Unit
def pDesc(a : Ring * Int) : Unit
