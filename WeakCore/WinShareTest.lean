import WeakCore.TermWrapDefs
import WeakCore.TermRun
/-! # WinShareTest: the share step
Accepted: share a window and read it twice
(the SWin is copyable, so it is not consumed); share a carved register and read/write it through `mmioRS`/`mmioWS`.
Refused: a write through an `mmioRS` on a write-only register (ok), a carve from an SWin (`winSplit` wants a `WinD`),
a second use of the window after `winShare` (affine), and `winReadS` with `mo = rel`. Plus the handler kind: `Kind.admits`
accepts `SWin`/`SReg` at `share, noOwn, copy` (§2(b) S2) and refuses `WinD` at `copy`. Index terms are de Bruijn. -/
namespace WinShareTest
open CoreLang CoreTerm

/-- A static window `WinD[d, 16, 3, rw, 64]`, `d = var 0`. -/
def W16 : Ty := .opq (.winD (.var 0) (.lit 16) 3 true .w64)
def S16 : Ty := .opq (.swin (.var 0) (.lit 16) 3 true .w64)

/-- Share the window, then read it twice at run-time offset `o`. -/
def shareRead (twice : Bool) (mo : Mo) : Decl :=
  { name := "sr", idx := ["d"], arg := "a", argTy := .prod W16 (.fix false .w64), retTy := .unit,
    body :=
      .split (.var "a") "w" "o" <|
      .let_ "p" (.pair (.var "w") (.lit 16)) <|
      .let_ "s" (.ext (.winShare (.var 0) (.lit 16) 3 true .w64) (.var "p")) <|
      .split (.var "s") "sw" "n" <|
      .let_ "q1" (.pair (.var "sw") (.var "n")) <|
      .let_ "q" (.pair (.var "q1") (.var "o")) <|
      .let_ "r1" (.ext (.winReadS (.var 0) (.lit 16) 3 true .w64 .w32 .ro mo) (.var "q")) <|
      if twice then
        .let_ "r2" (.ext (.winReadS (.var 0) (.lit 16) 3 true .w64 .w32 .ro mo) (.var "q")) <| .ret .unit
      else .ret .unit }

/-- Use the window again after sharing it (it was consumed). -/
def reuseAfterShare : Decl :=
  { name := "ru", idx := ["d"], arg := "w", argTy := W16, retTy := .unit,
    body :=
      .let_ "p" (.pair (.var "w") (.lit 16)) <|
      .let_ "s" (.ext (.winShare (.var 0) (.lit 16) 3 true .w64) (.var "p")) <|
      .let_ "p2" (.pair (.var "w") (.lit 8)) <|
      .let_ "t" (.ext (.winSplit (.var 0) (.lit 8) (.lit 8) 3 true .w64) (.var "p2")) <|
      .ret .unit }

/-- Carve from an SWin: `winSplit` takes a `WinD`. -/
def carveShared : Decl :=
  { name := "cs", idx := ["d"], arg := "sw", argTy := S16, retTy := .unit,
    body :=
      .let_ "p" (.pair (.var "sw") (.lit 8)) <|
      .let_ "t" (.ext (.winSplit (.var 0) (.lit 8) (.lit 8) 3 true .w64) (.var "p")) <|
      .ret .unit }

/-- Carve a register, share it, read and write it through the shared handle (twice: copyable). -/
def regShareRW (acc : RegAcc) : Decl :=
  { name := "rs", idx := ["d"], arg := "w", argTy := .opq (.winD (.var 0) (.lit 8) 3 true .w64), retTy := .unit,
    body :=
      .let_ "r" (.ext (.winReg (.var 0) 8 3 true .w64 .w32 acc) (.var "w")) <|
      .let_ "sr" (.ext (.regShare (.var 0) .w32 acc) (.var "r")) <|
      .let_ "v" (.ext (.mmioRS (.var 0) .w32 acc .plain) (.var "sr")) <|
      .split (.var "v") "sr2" "x" <|
      .let_ "pw" (.pair (.var "sr") (.var "x")) <|
      .let_ "u" (.ext (.mmioWS (.var 0) .w32 acc .plain) (.var "pw")) <|
      .ret .unit }

def msg (d : Decl) : String := match checkProg [d] with | .ok _ => "OK" | .error e => e
#eval msg (shareRead true .plain)
#eval msg reuseAfterShare
#eval msg carveShared
#eval msg (regShareRW .rw)
#eval msg (regShareRW .ro)
#guard accepts (checkProg [shareRead true .plain])
#guard accepts (checkProg [shareRead false .acq])
#guard !accepts (checkProg [shareRead false .rel])   -- ok: a read is never `rel`
#guard !accepts (checkProg [reuseAfterShare])        -- the window is affine: consumed by `winShare`
#guard !accepts (checkProg [carveShared])            -- no carve from an SWin
#guard accepts (checkProg [regShareRW .rw])
#guard !accepts (checkProg [regShareRW .ro])         -- ok: `mmioWS` on a read-only register

/-- §2(b): handler kind `share, noOwn, copy` (`Kind.admits` takes closed types: device `lit 0`). -/
def hk : Kind := { share := true, noOwn := true, copy := true }
#guard hk.admits (.opq (.swin (.lit 0) (.lit 16) 3 true .w64))
#guard hk.admits (.opq (.sreg (.lit 0) .w32 .rw))
#guard (Kind.mk false false false false .none false false).admits (.opq (.winD (.lit 0) (.lit 16) 3 true .w64))  -- sanity: closed
#guard !hk.admits (.opq (.winD (.lit 0) (.lit 16) 3 true .w64))   -- an exclusive window is affine

/-- Run words: `winShare` keeps `[b, A]`; `winReadS` reads only when `winOk`. -/
def nw (n : Nat) : TermRun.Word := TermRun.cst (.num n)
#guard ((ExtName.winShare (.var 0) (.lit 16) 3 true .w64).resultsL 0 [nw 64, nw 16] []).map (·.map TermRun.wordNum)
  == [[64, 16]]
#guard ((ExtName.winReadS (.var 0) (.lit 16) 3 true .w64 .w32 .ro .plain).events [nw 64, nw 16, nw 4] [nw 1, nw 0]).length == 1
#guard ((ExtName.winReadS (.var 0) (.lit 16) 3 true .w64 .w32 .ro .plain).events [nw 64, nw 16, nw 14] [nw 0, nw 0]).length == 0
#guard ((ExtName.winReadS (.var 0) (.lit 16) 3 true .w64 .w32 .ro .plain).events [nw 64, nw 16, nw 2] [nw 0, nw 0]).length == 0

end WinShareTest
