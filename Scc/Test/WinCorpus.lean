import WeakCore.Syntax

/-!
# Built-in window programs of the parser comparison

Core texts of programs that use windows, for `Scc/Test/ParserEquiv.lean` (which defines a `main`,
so the check against WeakCore's own programs, `Scc/Test/WinCorpusTest.lean`, imports this module
instead). Nothing here is trusted.
-/

namespace Scc.Test.WinCorpus

/-! ## Built-in window programs

The corpus of the tree holds no program that uses a window operation: the window start is not yet
compiled, so no `.w` source, certificate or `.u` file writes one. These core texts stand in for
them until such sources exist. They are the window programs of WeakCore's own tests, printed by
`Syntax.showProg`: the nine operations
(`USyntaxTest.WinDrop.winU`, elaborated), the device-register walk, the sum of two windows and the checked read
(`Q1Probe`), a restricted block that splits and reads a window (`WinDrop.winDecls`), and a window
start's `setup` over one function package (`WinStartBoard.winProg`, the 18 pieces and the
configuration window of `TermStartP.fnPkgTy`), and the same `setup` over two packages (printed
from its parse). `Scc/Test/WinCorpusTest.lean` checks the first three against WeakCore's
programs. The run (`Scc/Test/ParserEquiv.lean`) compares them as inputs of class `win`. -/

/-- The nine window operations, one block per group: WeakCore's `USyntaxTest.WinDrop.winU`, elaborated
and printed (the elaborator's temporaries `«%n»` included). -/
def winOpsSrc : String := "def sr{d}(a : Win[d, 16, align 3, rw, 64] * U64) : Unit =
  let (w, o) = a
  let «%0» = (w, 16)
  let s = winShare[d, 16, 3, rw, 64] «%0»
  let (sw, n) = s
  let «%1» = (sw, n)
  let «%2» = («%1», o)
  let r1 = winReadS[d, 16, 3, rw, 64, 32, ro, plain] «%2»
  ret ()

def rs{d}(w : Win[d, 8, align 3, rw, 64]) : Unit =
  let r = winReg[d, 8, 3, rw, 64, 32, rw] w
  let sr = regShare[d, 32, rw] r
  let v = mmioReadS[d, 32, rw, plain] sr
  let (sr2, x) = v
  let «%0» = (sr, x)
  let u = mmioWriteS[d, 32, rw, plain] «%0»
  ret ()

def rd{d, a}(x : (Win[d, a, align 3, ro, 64] * Int[a]) * U64) : Unit =
  let r = winReadAtD[d, a, 3, ro, 64, 32, ro, plain] x
  ret ()

def sp{d}(w : Win[d, 16, align 3, rw, 64]) : Unit =
  let «%0» = (w, 8)
  let t = winSplit[d, 8, 8, 3, rw, 64] «%0»
  ret ()

def sd{d, a}(q : (Win[d, a, align 12, ro, 32] * Int[a]) * U64) : Unit =
  let r = winSplitD[d, a, 12, ro, 32, 2] q
  ret ()"

/-- A device-register walk (`winSplitD`, a comparison on the window's length, `winSplit`, `winReg`),
a sum of two windows, a checked read, and a restricted block that splits and reads a window. -/
def winWalkSrc : String := "def walk{d}(a : (exists a. Win[d, a, align 12, ro, 32] * Int[a]) * U64) : Unit =
  let (pw, o64) = a
  let <n, w0> = unpack pw
  let oi = toInt o64
  let o = nameI oi
  let q = (w0, o64)
  let r1 = winSplitD[d, n, 12, ro, 32, 12] q
  let <s, r1b> = unpack r1
  let <r, pr> = unpack r1b
  let (hd, tl) = pr
  let (tw, tn) = tl
  iflt 3 < tn as z then
    if z = 3 then
      let q2 = (tw, 4)
      let sp = winSplit[d, 4, z_d, 12, ro, 32] q2
      let (rw, rest) = sp
      let reg = winReg[d, 4, 12, ro, 32, 32, ro] rw
      ret ()
    else
      ret ()
  else
    ret ()

def atLeast{d, a}(x : Win[d, a, align 3, rw, 64] * Int[a]) : Win[d, 8, align 3, rw, 64] + Win[d, a, align 3, rw, 64] =
  let (win, len) = x
  iflt 7 < len as z then
    if z = 7 then
      let q = (win, 8)
      let sp = winSplit[d, 8, z_d, 3, rw, 64] q
      let (h, t) = sp
      let v = inl[Win[d, a, align 3, rw, 64]] h
      ret v
    else
      let v = inr[Win[d, 8, align 3, rw, 64]] win
      ret v
  else
    let v = inr[Win[d, 8, align 3, rw, 64]] win
    ret v

def checkedRead{d, a}(x : (Win[d, a, align 3, ro, 64] * Int[a]) * U64) : U32 + Unit =
  let r = winReadAtD[d, a, 3, ro, 64, 32, ro, plain] x
  let (wb, fv) = r
  let (f, v) = fv
  if f = 0 then
    let u = inr[U32] ()
    ret u
  else
    let u = inl[Unit] v
    ret u

restricted[fuel 8, stack 4] def c{d}(a : (Win[d, 8 + 8, align 3, rw, 64] * Int[8]) * U64) : Unit =
  let (w, o) = a
  let t = winSplit[d, 8, 8, 3, rw, 64] w
  let (w1, w2) = t
  let p = (w1, 8)
  let q = (p, o)
  let r = winReadAtD[d, 8, 3, rw, 64, 32, rw, plain] q
  ret ()"

/-- A window start's `setup` over one function package (18 pieces and the configuration window),
reading the first piece, with its device block and `main`. -/
def winStartSrc : String := "def setup(a : Unit * (exists a. Dev[a] * ((exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64) * (exists b. (Win[a, b, align 3, rw, 64] * Int[b]) * U64)) * (exists b. Win[a, b, align 12, ro, 32] * Int[b]))) : Unit * Unit =
  let (l, p) = a
  let <i, x> = unpack p
  let (h, rest) = x
  let (pcs, cfg) = rest
  let (p0, pr) = pcs
  let <n, y> = unpack p0
  let (wl, off) = y
  let (win, len) = wl
  let q1 = (win, len)
  let o8 = cvt U64 8
  let q2 = (q1, o8)
  let r = winReadAtD[i, n, 3, rw, 64, 32, ro, plain] q2
  let u = ()
  let o = (u, u)
  ret o

device def devMain(u : Unit) : Unit =
  ret ()

def main(m : Unit * ThreadId) : Unit =
  let (a, d) = m
  ret ()"

/-- `winStartSrc`'s `setup` over two function packages (`TermStartP.pkgTy 2`), printed from its
parse; `""` if it does not parse. -/
def winStart2Src : String :=
  let fn := ((winStartSrc.splitOn "def setup(a : Unit * ").getD 1 "").splitOn ") : Unit * Unit ="
  let t := s!"def setup(a : Unit * ({fn.headD ""} * {fn.headD ""})) : Unit * Unit ={fn.getD 1 ""}"
  match Syntax.parseProg t with
  | .ok p => Syntax.showProg p
  | .error _ => ""

/-- The built-in window programs, by entry name. -/
def windowCorpus : List (String × String) :=
  [("WinCorpus#winOpsSrc", winOpsSrc), ("WinCorpus#winWalkSrc", winWalkSrc),
   ("WinCorpus#winStartSrc", winStartSrc), ("WinCorpus#winStart2Src", winStart2Src)]

end Scc.Test.WinCorpus
