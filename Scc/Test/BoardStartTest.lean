import Scc.Frontend
import WeakCore.TermStartD

/-!
# The frontend's device-start checks are WeakCore's

`Scc.Frontend` cannot import `WeakCore.TermStartD` (its imports hold an executable's `main`,
`WeakCore.WeakMem`), so it restates the definitions of WeakCore's device start that its checks
need (`Frontend.board*`). This module proves each restatement equal to WeakCore's definition
at every argument, and that a device start whose checks pass (`Frontend.boardChecks … = []`) has the
decidable fields of `TermStartD.BoardOK` (`noWinArg` included) and the start condition's shape part
(`boardOK_of_boardChecks`).
-/

namespace Scc.Test.BoardStart
open CoreLang CoreTerm

theorem unRefine_eq : Frontend.boardUnRefine = TermStartW.unRefine := by
  funext t; induction t <;> simp_all [Frontend.boardUnRefine, TermStartW.unRefine]
theorem numWord_eq : Frontend.boardNumWord = TermStartW.numWord := by
  funext t; simp only [Frontend.boardNumWord, TermStartW.numWord, unRefine_eq]
theorem mainRet_eq : Frontend.boardMainRet = TermStartW.mainRet := rfl
theorem exitTail_eq : Frontend.boardExitTail = TermStartW.exitTail := by
  funext rt; cases rt <;> simp [Frontend.boardExitTail, TermStartW.exitTail, numWord_eq]
theorem boardTerm_eq (dev : String) (T : Ty) (rt : Option Ty) :
    Frontend.boardTerm dev T rt = TermStartD.boardTerm dev T rt := by
  simp [Frontend.boardTerm, TermStartD.boardTerm, exitTail_eq]
theorem boardCx_eq (b : TermStartD.Board) : Frontend.boardCx b.argTy = TermStartD.bcx b := rfl
theorem devCount_eq : Frontend.boardDevCount = TermStartD.devCount := by
  funext k t; induction t generalizing k <;> (try simp only [Frontend.boardDevCount, TermStartD.devCount, *])
  rename_i o; cases o <;> (try rename_i d; cases d) <;> rfl
theorem onlyDevPos_eq : Frontend.boardOnlyDevPos = TermStartD.onlyDevPos := by
  funext k t; induction t generalizing k <;> (try simp only [Frontend.boardOnlyDevPos, TermStartD.onlyDevPos, *])
  rename_i o; cases o <;> rfl
theorem pkgOK_eq : Frontend.boardPkgOK = TermStartD.pkgOK := by
  funext bs t; induction t generalizing bs <;>
    (try simp only [Frontend.boardPkgOK, TermStartD.pkgOK, devCount_eq, onlyDevPos_eq, *])
  rename_i o; cases o <;> rfl
theorem devPkgOK_eq : Frontend.boardDevPkgOK = TermStartD.DevPkgOK := by
  funext t; simp [Frontend.boardDevPkgOK, TermStartD.DevPkgOK, pkgOK_eq]
theorem noWinO_eq : Frontend.boardNoWinO = TermStartD.noWinO := by
  funext o; cases o <;> rfl
theorem noWin_eq : Frontend.boardNoWin = TermStartD.noWin := by
  funext t; induction t <;> simp only [Frontend.boardNoWin, TermStartD.noWin, noWinO_eq, *]

/-- **Passing device-start checks give WeakCore's decidable device-start facts**: for
`b := {dev, devTy := T, argTy := A, args := []}`, the fields `checked`, `scope`, `devKind`,
`wrap`, `wrapW`, `wrapScope`, `argDrf`, `argTv`, `noWinArg` of `TermStartD.BoardOK p b`, and
`TermStartD.DevPkgOK A`. -/
theorem boardOK_of_boardChecks {p : Prog} {dev : String} {T A : Ty}
    (h : Frontend.boardChecks p dev T A = []) :
    let b : TermStartD.Board := { dev, devTy := T, argTy := A, args := [] }
    checkProg p = .ok () ∧ TermScope.ProgScopeOKW p = true ∧
    ((p.find? (·.name == b.dev)).map (·.kind == .device)).getD false = true ∧
    check p (TermStartD.bcx b) (TermStartD.boardTerm b.dev b.devTy (TermStartW.mainRet p)) = .ok () ∧
    TermScope.checkW p (TermStartD.bcx b) (TermStartD.boardTerm b.dev b.devTy (TermStartW.mainRet p)) = .ok () ∧
    TermScope.allOK (TermStartD.boardTerm b.dev b.devTy (TermStartW.mainRet p)) = true ∧
    TermScope.drf b.argTy = true ∧
    (TermClose.tb 0 b.argTy && TermTv.mg b.argTy && TermScope.wrapOK b.argTy) = true ∧
    TermStartD.DevPkgOK b.argTy = true ∧ TermStartD.noWin b.argTy = true := by
  intro b
  simp only [Frontend.boardChecks, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have e : ∀ {r : M Unit} {f : String → List String},
      (match r with | .ok () => [] | .error x => f x) = ([] : List String) → (∀ x, f x ≠ []) → r = .ok () := by
    intro r f h hf; cases r with
    | ok u => cases u; rfl
    | error x => exact absurd h (hf x)
  rw [← boardTerm_eq, ← boardCx_eq, ← mainRet_eq, ← devPkgOK_eq, ← noWin_eq]
  have c : ∀ {o : Bool} {m : String}, (if o = true then [] else [m]) = ([] : List String) → o = true := by
    intro o m h; cases o <;> simp_all
  exact ⟨e h1 (by simp), c h2, c h3, e h4 (by simp), e h5 (by simp), c h6, c h7, c h8, c h9, c h10⟩

end Scc.Test.BoardStart
