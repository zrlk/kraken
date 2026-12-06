-- Interface of Mgmt.u: IEEE 802.11 management frames: build, classify, parse.
-- Importers see the 11 blocks below; the other 7 blocks of Mgmt.u are private.

def mProbeReq{i, s, t}(a : {Loc pub Array[i] U8 | ini >= i} * Int[i] * {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc pub Array[t] U8 | ini >= t} * Int[t] * Int) : Int
def mAuthReq{s, t}(a : {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc pub Array[t] U8 | ini >= t} * Int[t] * Int) : Int
def mAssocReq{i, s, t}(a : {Loc pub Array[i] U8 | ini >= i} * Int[i] * {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc pub Array[t] U8 | ini >= t} * Int[t] * Int) : Int
def mDeauth{s, t}(a : {Loc pub Array[s] U8 | ini >= s} * Int[s] * {Loc pub Array[t] U8 | ini >= t} * Int[t] * Int * Int) : Int
def mKind{r}(a : {Loc pub Array[r] U8 | ini >= r} * Int[r] * Int) : Int * Int
def tEqI(a : Int * Int) : Int
def mBssid{r, s}(a : {Loc pub Array[r] U8 | ini >= r} * Int[r] * {Loc pub Array[s] U8 | ini >= s} * Int[s]) : Int
def mBeacon{r, i}(a : {Loc pub Array[r] U8 | ini >= r} * Int[r] * Int * {Loc pub Array[i] U8 | ini >= i} * Int[i]) : Int * Int * Int
def mAuthResp{r, s}(a : {Loc pub Array[r] U8 | ini >= r} * Int[r] * Int * {Loc pub Array[s] U8 | ini >= s} * Int[s]) : Int * Int
def mAssocResp{r, s}(a : {Loc pub Array[r] U8 | ini >= r} * Int[r] * Int * {Loc pub Array[s] U8 | ini >= s} * Int[s]) : Int * Int * Int
def mDeauthRx{r, s}(a : {Loc pub Array[r] U8 | ini >= r} * Int[r] * Int * {Loc pub Array[s] U8 | ini >= s} * Int[s]) : Int * Int
