import WeakCore.TermStartP
import WeakCore.DevBoard
import WeakCore.DmaRingLit
/-! # WinPkgTest — (Win) window-start package test rows
M2: `new` of a window is ACCEPTED (CoreTerm `.new` refuses only `secondClass`; `secondClass` is false on every `opq`) —
a stored window is still a package window: no op creates one. `pkgArgOK`/`noWin` refusals. -/
namespace WinPkgTest
open CoreLang CoreTerm TermStartD TermStartP

def W16 : Ty := .opq (.winD (.var 0) (.lit 16) 3 true .w64)
def msg (d : Decl) : String := match checkProg [d] with | .ok _ => "OK" | .error e => e

/-- M2: store a window in a fresh owned cell, then drop the pointer. -/
def newWin : Decl :=
  { name := "nw", idx := ["d"], arg := "w", argTy := W16, retTy := .unit,
    body := .let_ "p" (.new (.var "w") (some W16)) (.ret .unit) }
#eval msg newWin
#guard accepts (checkProg [newWin])              -- M2: expect ACCEPT (consequence stated in the notice)

-- Positive controls.
#guard pkgArgOK 1 (.prod .unit (pkgTy 1))
#guard pkgArgOK 2 (.prod .unit (pkgTy 2))
#guard pkgArgOK 1 (.prod (.fix false .w64) (pkgTy 1))     -- a window-free non-PCI part
#guard noWin DevBoard.A                                   -- today's boards are window-free (noWinArg := by decide)
#guard noWin DmaRingLit.ringBoardLit.argTy
-- noWin refusals in the non-PCI part (exclusive, shared, shared register; nested under ∃, Ptr, sum, code).
#guard !pkgArgOK 1 (.prod (.opq (.winD (.lit 3) (.lit 16) 3 true .w64)) (pkgTy 1))
#guard !pkgArgOK 1 (.prod (.opq (.swin (.lit 3) (.lit 16) 3 true .w64)) (pkgTy 1))
#guard !pkgArgOK 1 (.prod (.opq (.sreg (.lit 3) .w32 .ro)) (pkgTy 1))
#guard !pkgArgOK 1 (.prod (.iex (.prod (.opq (.dev (.var 0))) (.opq (.winD (.var 0) (.lit 8) 3 true .w64)))) (pkgTy 1))
#guard !pkgArgOK 1 (.prod (.ptr .own (.opq (.winD (.lit 3) (.lit 8) 3 true .w64))) (pkgTy 1))
#guard !pkgArgOK 1 (.prod (.sum .unit (.opq (.winD (.lit 3) (.lit 8) 3 true .w64))) (pkgTy 1))
#guard !noWin (.code (.opq (.winD (.lit 3) (.lit 8) 3 true .w64)) .unit .plain)  -- `code`'s third argument
-- Near-miss package parts (pkgArgOK's equality).
#guard !pkgArgOK 1 (.prod .unit (pkgTy 2))
#guard !pkgArgOK 2 (.prod .unit (pkgTy 1))
#guard !pkgArgOK 1 (pkgTy 1)                                 -- no non-PCI part
#guard !pkgArgOK 1 (.prod .unit (.iex (.prod (.opq (.dev (.var 0))) (.prod (prodN pieceTy 17) cfgTy))))   -- 17 pieces
#guard !pkgArgOK 1 (.prod .unit (.iex (.prod (.opq (.dev (.var 0))) (prodN pieceTy 18))))               -- no cfg
#guard !pkgArgOK 1 (.prod .unit (.iex (.prod (.opq (.dev (.var 0))) (.prod (prodN pieceTy 18)
    (.iex (.prod (.opq (.winD (.var 1) (.var 0) 12 true .w32)) (.intS (.var 0)))))))) -- cfg writable
#guard !pkgArgOK 1 (.prod .unit (.iex (.prod (.opq (.dev (.var 0))) (.prod (prodN
    (.iex (.prod (.prod (.opq (.winD (.var 1) (.var 0) 2 true .w64)) (.intS (.var 0))) (.fix false .w64))) 18) cfgTy)))) -- al 2
#guard !pkgArgOK 1 (.prod .unit (.iex (.prod (.opq (.dev (.var 0))) (.prod (prodN
    (.iex (.prod (.prod (.opq (.winD (.var 1) (.var 0) 3 true .w32)) (.intS (.var 0))) (.fix false .w64))) 18) cfgTy)))) -- mw 32

/-- The handler kind `share, noOwn, copy` admits the
*existential* shared handles, so no Dev word is needed outside the start. Both types are closed (the device and the
length are bound by `iex`), so `Kind.admits` applies. Inner `iex` passes `coupledOK` by `fitsGranule` (width 2). -/
def hk : Kind := { share := true, noOwn := true, copy := true }
#guard hk.admits (.iex (.opq (.sreg (.var 0) .w32 .rw)))
#guard hk.admits (.iex (.iex (.prod (.opq (.swin (.var 1) (.var 0) 3 true .w64)) (.intS (.var 0)))))
end WinPkgTest
