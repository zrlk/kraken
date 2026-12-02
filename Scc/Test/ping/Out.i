-- Interface of Out.u: text output and test support for the frame tests.
-- Importers see the 12 blocks below; the other 4 blocks of Out.u are private.

import Frame

def newOut(cap : Int) : Frm
def oPut(a : Frm * Int * Int) : Frm * Int
def oHex8(a : Frm * Int * Int) : Frm * Int
def oHexBE(a : Frm * Int * Int * Int) : Frm * Int
def pErr(u : Unit) : Unit
def flushK(a : Frm * Int) : Unit
def pVal(a : Int * Int) : Unit
def pRes(a : Int * Int * Int) : Unit
def pFrm(f : Frm) : Frm
def poke(a : Frm * Int * Int) : Frm
def pokeBE(a : Frm * Int * Int * Int) : Frm
def badFrm(a : Int * Int) : Frm
