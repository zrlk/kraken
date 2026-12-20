import Scc.Frontend
import WeakCore.TermStartD
import WeakCore.TermStartL
import WeakCore.TermStartLP

/-!
# The frontend's device-start checks are WeakCore's

`Scc.Frontend` cannot import `WeakCore.TermStartD` (its imports hold an executable's `main`,
`WeakCore.WeakMem`), so it restates the definitions of WeakCore's device start that its checks
need (`Frontend.board*`). This module proves each restatement equal to WeakCore's definition
at every argument, and that a device start whose checks pass (`Frontend.boardChecks … = []`) has the
decidable fields of `TermStartD.BoardOK` (`noWinArg` included) and the start condition's shape part
(`boardOK_of_boardChecks`); likewise for the binding start (`boardOKL_of_bindChecks`) and the binding
start with window packages (`boardOKLP_of_bindChecksP`, WeakCore's `TermStartLP.BoardOKLP`).

This module is trusted (its path matches `TRUSTED_RE`'s `Frontend`) and is a target of the release
gate's axiom audit (`gen_semall.py` takes every `Scc/*.lean` module whose name has no `Test`). It was
`Scc/Test/BoardStartTest.lean`.
-/

namespace Scc.FrontendBoardEq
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
/-- Handler binding's slot protocol and handler package (`Frontend.slotTy`, `Frontend.handlerPkg`)
are the binding start's. -/
theorem bindProto_eq : Frontend.bindProto = TermStartL.slProto := rfl
theorem bindHTy_eq : Frontend.bindHTy = TermStartL.slHTy := rfl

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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, _⟩ := h
  have e : ∀ {r : M Unit} {f : String → List String},
      (match r with | .ok () => [] | .error x => f x) = ([] : List String) → (∀ x, f x ≠ []) → r = .ok () := by
    intro r f h hf; cases r with
    | ok u => cases u; rfl
    | error x => exact absurd h (hf x)
  rw [← boardTerm_eq, ← boardCx_eq, ← mainRet_eq, ← devPkgOK_eq, ← noWin_eq]
  have c : ∀ {o : Bool} {m : String}, (if o = true then [] else [m]) = ([] : List String) → o = true := by
    intro o m h; cases o <;> simp_all
  exact ⟨e h1 (by simp), c h2, c h3, e h4 (by simp), e h5 (by simp), c h6, c h7, c h8, c h9, c h10⟩

/-! ## The binding start's checks are WeakCore's (`Frontend.bindChecks`) -/

theorem bindSlTy_eq : Frontend.bindSlTy = TermStartL.slTy := by
  funext F S; simp [Frontend.bindSlTy, TermStartL.slTy, bindProto_eq, bindHTy_eq]
theorem bindLinePkgTy_eq : Frontend.bindLinePkgTy = TermStartL.linePkgTy := by
  funext F S; simp [Frontend.bindLinePkgTy, TermStartL.linePkgTy, bindSlTy_eq]
theorem bindProgL_eq : Frontend.bindProgL = TermStartL.progL := rfl
theorem bindLineTy_eq : Frontend.bindLineTy = TermStartL.lineTy := by
  funext n; induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => simp [Frontend.bindLineTy, TermStartL.lineTy, Frontend.bindLineP, TermStartL.lineP, ih (n + 1) (by omega)]
theorem bindBlN_eq : Frontend.bindBlN = TermStartL.blN := rfl
theorem bindLineSeg_eq : Frontend.bindLineSeg = TermStartL.lineSeg := by
  funext F S k pk rest; simp [Frontend.bindLineSeg, TermStartL.lineSeg, bindBlN_eq, bindSlTy_eq, bindLinePkgTy_eq]
theorem bindLinesGo_eq : Frontend.bindLinesGo = TermStartL.linesGo := by
  funext F S body k n cur
  induction n using Nat.strongRecOn generalizing k cur with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => simp [Frontend.bindLinesGo, TermStartL.linesGo, bindLineSeg_eq]
    | n + 2 => simp [Frontend.bindLinesGo, TermStartL.linesGo, bindLineSeg_eq, bindBlN_eq, ih (n + 1) (by omega)]
theorem bindZLets_eq : Frontend.bindZLets = TermStartL.zLets := by
  funext L e; simp [Frontend.bindZLets, TermStartL.zLets, Frontend.bindZName, TermStartL.zName, bindBlN_eq]
theorem bindIdLets_eq : Frontend.bindIdLets = TermStartL.idLets := by
  funext L e; simp [Frontend.bindIdLets, TermStartL.idLets, Frontend.bindIdName, TermStartL.idName, bindBlN_eq]
theorem bindTermL_eq (dev : String) (T : Ty) (rt : Option Ty) (L F S : Nat) :
    Frontend.bindTermL dev T rt L F S = TermStartL.boardTermL dev T rt L F S := by
  simp [Frontend.bindTermL, TermStartL.boardTermL, exitTail_eq, bindLinesGo_eq, bindIdLets_eq, bindZLets_eq,
    Frontend.bindIdName, TermStartL.idName, Frontend.bindZName, TermStartL.zName, bindBlN_eq]
theorem bindCxL_eq (bl : TermStartL.BoardL) : Frontend.bindCxL bl.b.argTy bl.nLines = TermStartL.bcxL bl := by
  simp [Frontend.bindCxL, TermStartL.bcxL, bindLineTy_eq]

/-- **Passing binding-start checks give WeakCore's decidable binding-start facts**: for
`bl := {b := {dev, devTy := T, argTy := A, args := []}, nLines := L, lineArgs := ws}` (any line
words), the fields `checked`, `scope`, `devKind`, `wrap`, `wrapW`, `wrapScope`, `wrapScan`,
`argDrf`, `argTv`, `reserved`, `noLineArg`, `devCells`, `lineDrf`, `lineTv` and `noWinArg` of
`TermStartL.BoardOKL p bl F S`. -/
theorem boardOKL_of_bindChecks {p : Prog} {dev : String} {T A : Ty} {L F S : Nat} {ws : List TermRun.Word}
    (h : Frontend.bindChecks p dev T A L F S = []) :
    let bl : TermStartL.BoardL := { b := { dev, devTy := T, argTy := A, args := [] }, nLines := L, lineArgs := ws }
    checkProg (TermStartL.progL p F S) = .ok () ∧ TermScope.ProgScopeOKW (TermStartL.progL p F S) = true ∧
    (((TermStartL.progL p F S).find? (·.name == bl.b.dev)).map (·.kind == .device)).getD false = true ∧
    check (TermStartL.progL p F S) (TermStartL.bcxL bl)
      (TermStartL.boardTermL bl.b.dev bl.b.devTy (TermStartW.mainRet (TermStartL.progL p F S)) bl.nLines F S) = .ok () ∧
    TermScope.checkW (TermStartL.progL p F S) (TermStartL.bcxL bl)
      (TermStartL.boardTermL bl.b.dev bl.b.devTy (TermStartW.mainRet (TermStartL.progL p F S)) bl.nLines F S) = .ok () ∧
    TermScope.allOK
      (TermStartL.boardTermL bl.b.dev bl.b.devTy (TermStartW.mainRet (TermStartL.progL p F S)) bl.nLines F S) = true ∧
    ((scan annNew (progTgts (TermStartL.progL p F S)) []
        (TermStartL.boardTermL bl.b.dev bl.b.devTy (TermStartW.mainRet (TermStartL.progL p F S)) bl.nLines F S)).1 = [] ∧
      ∀ c ∈ (scan annNew (progTgts (TermStartL.progL p F S)) []
        (TermStartL.boardTermL bl.b.dev bl.b.devTy (TermStartW.mainRet (TermStartL.progL p F S)) bl.nLines F S)).2,
        c.2 = []) ∧
    TermScope.drf bl.b.argTy = true ∧
    (TermClose.tb 0 bl.b.argTy && TermTv.mg bl.b.argTy && TermScope.wrapOK bl.b.argTy) = true ∧
    BindRules.bindReservedOK p = true ∧
    (BindRules.noLine bl.b.argTy && BindRules.noLine bl.b.devTy) = true ∧
    (CoreTerm.devCells bl.b.devTy).all devCellOK = true ∧
    TermScope.drf (TermStartL.lineTy bl.nLines) = true ∧
    (TermClose.tb 0 (TermStartL.lineTy bl.nLines) && TermTv.mg (TermStartL.lineTy bl.nLines) &&
      TermScope.wrapOK (TermStartL.lineTy bl.nLines)) = true ∧
    TermStartD.noWin bl.b.argTy = true := by
  intro bl
  simp only [Frontend.bindChecks, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, _⟩ := h
  have e : ∀ {r : M Unit} {f : String → List String},
      (match r with | .ok () => [] | .error x => f x) = ([] : List String) → (∀ x, f x ≠ []) → r = .ok () := by
    intro r f h hf; cases r with
    | ok u => cases u; rfl
    | error x => exact absurd h (hf x)
  have c : ∀ {o : Bool} {m : String}, (if o = true then [] else [m]) = ([] : List String) → o = true := by
    intro o m h; cases o <;> simp_all
  rw [← bindTermL_eq, ← bindCxL_eq, ← mainRet_eq, ← bindProgL_eq, ← bindLineTy_eq, ← noWin_eq]
  have h7' := c h7
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h7'
  exact ⟨e h1 (by simp), c h2, c h3, e h4 (by simp), e h5 (by simp), c h6, h7', c h8, c h9, c h10, c h11,
    c h12, c h13, c h14, c h15⟩

/-! ## The binding start with window packages (`Frontend.bindChecksP`) -/

theorem pieceTy_eq : Frontend.boardPieceTy = TermStartP.pieceTy := rfl
theorem cfgTy_eq : Frontend.boardCfgTy = TermStartP.cfgTy := rfl
theorem prodN_eq : Frontend.boardProdN = TermStartP.prodN := by
  funext t k; induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => simp [Frontend.boardProdN, TermStartP.prodN, ih (k + 1) (by omega)]
theorem fnPkgTy_eq : Frontend.boardFnPkgTy = TermStartP.fnPkgTy := by
  simp [Frontend.boardFnPkgTy, TermStartP.fnPkgTy, prodN_eq, pieceTy_eq, cfgTy_eq]
theorem pkgTy_eq : Frontend.boardPkgTy = TermStartP.pkgTy := by
  funext k; simp [Frontend.boardPkgTy, TermStartP.pkgTy, prodN_eq, fnPkgTy_eq]
theorem pkgArgOK_eq : Frontend.boardPkgArgOK = TermStartP.pkgArgOK := by
  funext k t; cases t <;> simp [Frontend.boardPkgArgOK, TermStartP.pkgArgOK, pkgTy_eq, noWin_eq]

/-- **Passing window-start binding checks give WeakCore's decidable facts**: for
`bl := {b := {dev, devTy := T, argTy := A, args := []}, nLines := L, lineArgs := ws}` (any line
words) and any `nFn`, the fields `checked`, `scope`, `devKind`, `wrap`, `wrapW`, `wrapScope`,
`wrapScan`, `argDrf`, `argTv`, `reserved`, `noLineArg`, `devCells`, `lineDrf`, `lineTv`, `pkg` and
`pkgDev` of `TermStartLP.BoardOKLP p bl nFn F S`. -/
theorem boardOKLP_of_bindChecksP {p : Prog} {dev : String} {T A : Ty} {nFn L F S : Nat}
    {ws : List TermRun.Word} (h : Frontend.bindChecksP p dev T A nFn L F S = []) :
    let bl : TermStartL.BoardL := { b := { dev, devTy := T, argTy := A, args := [] }, nLines := L, lineArgs := ws }
    checkProg (TermStartL.progL p F S) = .ok () ∧ TermScope.ProgScopeOKW (TermStartL.progL p F S) = true ∧
    (((TermStartL.progL p F S).find? (·.name == bl.b.dev)).map (·.kind == .device)).getD false = true ∧
    check (TermStartL.progL p F S) (TermStartL.bcxL bl)
      (TermStartL.boardTermL bl.b.dev bl.b.devTy (TermStartW.mainRet (TermStartL.progL p F S)) bl.nLines F S) = .ok () ∧
    TermScope.checkW (TermStartL.progL p F S) (TermStartL.bcxL bl)
      (TermStartL.boardTermL bl.b.dev bl.b.devTy (TermStartW.mainRet (TermStartL.progL p F S)) bl.nLines F S) = .ok () ∧
    TermScope.allOK
      (TermStartL.boardTermL bl.b.dev bl.b.devTy (TermStartW.mainRet (TermStartL.progL p F S)) bl.nLines F S) = true ∧
    ((scan annNew (progTgts (TermStartL.progL p F S)) []
        (TermStartL.boardTermL bl.b.dev bl.b.devTy (TermStartW.mainRet (TermStartL.progL p F S)) bl.nLines F S)).1 = [] ∧
      ∀ c ∈ (scan annNew (progTgts (TermStartL.progL p F S)) []
        (TermStartL.boardTermL bl.b.dev bl.b.devTy (TermStartW.mainRet (TermStartL.progL p F S)) bl.nLines F S)).2,
        c.2 = []) ∧
    TermScope.drf bl.b.argTy = true ∧
    (TermClose.tb 0 bl.b.argTy && TermTv.mg bl.b.argTy && TermScope.wrapOK bl.b.argTy) = true ∧
    BindRules.bindReservedOK p = true ∧
    (BindRules.noLine bl.b.argTy && BindRules.noLine bl.b.devTy) = true ∧
    (CoreTerm.devCells bl.b.devTy).all devCellOK = true ∧
    TermScope.drf (TermStartL.lineTy bl.nLines) = true ∧
    (TermClose.tb 0 (TermStartL.lineTy bl.nLines) && TermTv.mg (TermStartL.lineTy bl.nLines) &&
      TermScope.wrapOK (TermStartL.lineTy bl.nLines)) = true ∧
    TermStartP.pkgArgOK nFn bl.b.argTy = true ∧ TermStartD.noWin bl.b.devTy = true := by
  intro bl
  simp only [Frontend.bindChecksP, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, _⟩ := h
  have e : ∀ {r : M Unit} {f : String → List String},
      (match r with | .ok () => [] | .error x => f x) = ([] : List String) → (∀ x, f x ≠ []) → r = .ok () := by
    intro r f h hf; cases r with
    | ok u => cases u; rfl
    | error x => exact absurd h (hf x)
  have c : ∀ {o : Bool} {m : String}, (if o = true then [] else [m]) = ([] : List String) → o = true := by
    intro o m h; cases o <;> simp_all
  rw [← bindTermL_eq, ← bindCxL_eq, ← mainRet_eq, ← bindProgL_eq, ← bindLineTy_eq, ← noWin_eq, ← pkgArgOK_eq]
  have h7' := c h7
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h7'
  exact ⟨e h1 (by simp), c h2, c h3, e h4 (by simp), e h5 (by simp), c h6, h7', c h8, c h9, c h10, c h11,
    c h12, c h13, c h14, c h15, c h16⟩

/-- **The window start's program-side facts, whole**: the passing checks (`boardOKLP_of_bindChecksP`)
and the six premises about the start's words and registers, which the platform supplies at run
time (`arg`, `regsIn`, `regsNodup`, `devCode`, `lines`, `lineArg`), give
`TermStartLP.BoardOKLP p bl nFn F S` for any start `bl` with this device, device type, argument
type and line count. -/
theorem boardOKLP_of_bindChecksP_whole {p : Prog} {bl : TermStartL.BoardL} {nFn F S : Nat}
    (h : Frontend.bindChecksP p bl.b.dev bl.b.devTy bl.b.argTy nFn bl.nLines F S = [])
    (arg : TermStartD.BoardArgOK (TermStartL.progL p F S) bl.b)
    (regsIn : ∀ r v, bl.b.devOf r = some v → bl.b.devLo ≤ v ∧ v < bl.b.devLo + bl.b.nDev)
    (regsNodup : (bl.b.regs.map Prod.fst).Nodup)
    (devCode : bl.b.nDev = 0 ∨ (TermStartL.progL p F S).length ≤ bl.b.devLo)
    (lines : bl.lineArgs.length = 2 * bl.nLines ∧
      bl.lineArgs.all (fun w => w.view == 0 && w.rts == 0 && TermStartL.isNumW w) = true)
    (lineArg : (∀ i, TermSound.VRR (fun _ => 0)
        (TermCut.Cut (TermInit.Eg0 (TermStartL.progL p F S) bl.b.devLo bl.b.nDev bl.b.devOf) i TermInit.S0)
        (TermStartL.lineTy bl.nLines) (TermSound.shp (TermStartL.lineTy bl.nLines)) bl.lineArgs .zero) ∧
      TermSound.Lay [] (TermStartL.lineTy bl.nLines) (TermStartL.lineTy bl.nLines) bl.lineArgs) :
    TermStartLP.BoardOKLP p bl nFn F S := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    boardOKLP_of_bindChecksP (ws := bl.lineArgs) h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, arg, regsIn, regsNodup, devCode, h10, lines, h11, h12, h13, h14,
    lineArg, h15, h16⟩

end Scc.FrontendBoardEq
