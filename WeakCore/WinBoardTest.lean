import WeakCore.WinBoard
/-! # WinBoardTest: Kraken's alignment example, the §12 disjointness
guards and the §10 pkgWordsOK cases. -/
namespace WinBoardTest
open CoreLang CoreTerm WinBoard

/-! ### Kraken's alignment example: a BAR piece (al 3, rw, mw 64) of 16 bytes, a
static split at offset `o`, then a 32-bit read at run-time offset `o64` of the tail. The tail's alignment is
`splitAl 3 (lit o)` = `min 3 (tz o)`. The decl names the read's alignment `alR` explicitly. -/
def splitRead (o : Nat) (alR : Nat) (w : Wd) : Decl :=
  { name := "splitRead", idx := ["d"], arg := "a",
    argTy := .prod (.opq (.winD (.var 0) (.lit 16) 3 true .w64)) (.fix false .w64), retTy := .unit,
    body :=
      .split (.var "a") "w" "o64" <|
      .let_ "q" (.pair (.var "w") (.lit o)) <|
      .let_ "sp" (.ext (.winSplit (.var 0) (.lit o) (.lit (16 - o)) 3 true .w64) (.var "q")) <|
      .split (.var "sp") "h" "t" <|
      .let_ "q1" (.pair (.var "t") (.lit (16 - o))) <|
      .let_ "q2" (.pair (.var "q1") (.var "o64")) <|
      .let_ "r" (.ext (.winReadAtD (.var 0) (.lit (16 - o)) alR true .w64 w .ro .plain) (.var "q2")) <|
      .ret .unit }

def msg (d : Decl) : String := match checkProg [d] with | .ok _ => "OK" | .error e => e

#eval msg (splitRead 2 1 .w32)
#eval msg (splitRead 2 3 .w32)
#eval msg (splitRead 4 2 .w32)
#eval msg (splitRead 2 1 .w16)
-- split at 2: the tail has al = min 3 1 = 1. A 32-bit read naming al 1 is inadmissible (4 > 2^1) ...
#guard !accepts (checkProg [splitRead 2 1 .w32])
-- ... and naming al 3 does not match the tail's type (al 1).
#guard !accepts (checkProg [splitRead 2 3 .w32])
-- controls: split at 4 gives al 2, so a 32-bit read is accepted; at 2 a 16-bit read is accepted.
#guard accepts (checkProg [splitRead 4 2 .w32])
#guard accepts (checkProg [splitRead 2 1 .w16])

/-! ### §12 disjointness (start words by layout). `W` = a window value [base, length]; `R` = a 32-bit start register. -/
def W : Ty := .prod (.opq (.winD (.var 0) (.var 0) 3 true .w64)) (.intS (.var 0))
def R : Ty := .opq (.regD (.var 0) .w32 .rw)
def WW : Ty := .prod W W
def WR : Ty := .prod W R
/-- A package with a device handle in front: `∃d. Dev[d] × W × W`. -/
def PWW : Ty := .iex (.prod (.opq (.dev (.var 0))) WW)

-- (i) REFUSE: two non-empty windows overlapping by one byte.
#guard !winDisjOKT WW [0, 16, 15, 8]
-- (ii) REFUSE: a non-empty window over a start register.
#guard !winDisjOKT WR [0, 16, 8]
-- (iii) ACCEPT: an empty window strictly inside a non-empty one.
#guard winDisjOKT WW [0, 16, 4, 0]
-- (iv) ACCEPT: an empty window at the end b'+A' of a neighbour.
#guard winDisjOKT WW [0, 16, 16, 0]
-- (v) ACCEPT: two empty windows at the same base.
#guard winDisjOKT WW [4, 0, 4, 0]
-- (vi) ACCEPT: an empty window at a start register's address.
#guard winDisjOKT WR [8, 0, 8]
-- (vii) ACCEPT: adjacent non-empty windows.
#guard winDisjOKT WW [0, 16, 16, 8]
-- extra: a register right after a window is fine, one byte into it is not; the device word is skipped by layout.
#guard winDisjOKT WR [0, 16, 16]
#guard !winDisjOKT WR [0, 16, 15]
#guard winDisjOKT PWW [7, 0, 16, 16, 8]
#guard !winDisjOKT PWW [7, 0, 16, 8, 8]
-- the words must match the layout exactly.
#guard !winDisjOKT WW [0, 16, 16]
#guard !winDisjOKT WW [0, 16, 16, 8, 0]

/-! ### §10 pkgWordsOK: `b0 + A0 < 2^64` per window pair. -/
#guard pkgWordsOKT WW [0, 16, 2 ^ 64 - 17, 16]
#guard !pkgWordsOKT WW [0, 16, 2 ^ 64 - 16, 16]
#guard pkgWordsOKT WW [0, 16, 2 ^ 64 - 1, 0]
#guard !pkgWordsOKT WW [0, 16, 2 ^ 64, 0]
#guard pkgWordsOKT PWW [7, 0, 0, 2 ^ 63, 2 ^ 63 - 1]
-- registers are not bounded by this check.
#guard pkgWordsOKT WR [0, 16, 2 ^ 64 + 5]
#guard !pkgWordsOKT WW [0, 16]
end WinBoardTest
