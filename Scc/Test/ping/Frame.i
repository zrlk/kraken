-- Interface of Frame.u: Ethernet II, ARP, IPv4 and ICMP echo frames over a byte buffer, and the frame type Frm.
-- Importers see the 20 blocks below and type Frm; the other 15 blocks of Frame.u are private.

type Frm = exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int

def newFrm(n : Int) : Frm
def below(a : Int * Int) : Int
def flen(f : Frm) : Frm * Int
def rd8(a : Frm * Int) : Frm * Int * Int
def wr8(a : Frm * Int * Int) : Frm * Int
def rdBE(a : Frm * Int * Int) : Frm * Int * Int
def wrBE(a : Frm * Int * Int * Int) : Frm * Int
def csumR(a : Frm * Int * Int) : Frm * Int * Int
def csum(a : Frm * Int * Int) : Frm * Int * Int
def fill(a : Frm * Int * Int * Int) : Frm * Int
def ethWrite(a : Frm * Int * Int * Int) : Frm * Int
def arpRequest(a : Frm * Int * Int * Int) : Frm * Int
def arpCheck(a : Frm * Int) : Frm * Int
def arpReply(a : Frm * Int * Int) : Frm * Int
def arpSender(a : Frm * Int) : Frm * Int * Int
def ipWrite(a : Frm * Int * Int * Int * Int * Int * Int) : Frm * Int
def ipCheck(a : Frm * Int) : Frm * Int
def icmpEcho(a : Frm * Int * Int * Int * Int * Int * Int * Int) : Frm * Int
def icmpReply(f : Frm) : Frm * Int
def icmpIsReply(a : Frm * Int * Int) : Frm * Int
