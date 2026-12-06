import WeakCore.WinStartBoardK
import WeakCore.WinShareBoard
/-! # WinShareBoardK — the kernel-checked facts, `f_okP`/`g_okP` and the witnesses of `WinShareBoard`

Moved here unchanged from WinShareBoard (same namespace, same names).
-/
namespace WinShareBoard
open CoreLang CoreTerm TermRun TermSound TermCut TermScope TermStartW TermStartD TermStartDI TermStartP WinAlign
  WinStartBoard

theorem f_checked : accepts (checkProg progF) = true := by decide +kernel
theorem f_scope : ProgScopeOKW progF = true := by decide +kernel
theorem f_devKind : ((progF.find? (·.name == winBoard.dev)).map (·.kind == .device)).getD false = true := by
  decide +kernel
theorem f_wrap : accepts (check progF (bcx winBoard) (boardTermI winBoard.dev winBoard.devTy (mainRet progF))) = true := by
  decide +kernel
theorem f_wrapW : accepts (checkW progF (bcx winBoard) (boardTermI winBoard.dev winBoard.devTy (mainRet progF))) = true := by
  decide +kernel
theorem f_wrapScope : allOK (boardTermI winBoard.dev winBoard.devTy (mainRet progF)) = true := by decide +kernel

theorem f_okP : BoardOKP progF winBP where
  checked := CoreTyping.ok_of_accepts f_checked
  scope := f_scope
  devKind := f_devKind
  wrap := CoreTyping.ok_of_accepts f_wrap
  wrapW := CoreTyping.ok_of_accepts f_wrapW
  wrapScope := f_wrapScope
  argDrf := z_argDrf
  argTv := z_argTv
  arg := z_argP progF
  regsIn := winBoard_okP.regsIn
  regsNodup := winBoard_okP.regsNodup
  devCode := .inr (by decide)
  pkg := z_pkg
  pkgDev := z_pkgDev

theorem sizeF : cF.ths.size = 1 := by decide +kernel
def thF : TTh := cF.ths[0]'(by rw [sizeF]; decide)
theorem getF : cF.ths[0]? = some thF := Array.getElem?_eq_getElem _
theorem termF : thF.term = .let_ "r" (.ext (.winReadS (.var 1) (.var 0) 3 true .w64 .w32 .ro .plain) (.var "q2")) readTail := by
  decide +kernel
theorem evF : ∃ rt, evalAt thF.env (.var "q2") = some (rt, [cst (.num 4096), cst (.num 16), cst (.num 8)]) := by
  -- decide the `.map (·.2)` form (no witness metavariable), then recover `rt`.
  have h : (evalAt thF.env (.var "q2")).map (·.2) = some [cst (.num 4096), cst (.num 16), cst (.num 8)] := by decide +kernel
  revert h
  cases evalAt thF.env (.var "q2") with
  | none => intro h; cases h
  | some p =>
    intro h
    obtain ⟨rt, ws⟩ := p
    exact ⟨rt, congrArg (fun w => some (rt, w)) (Option.some.inj h)⟩

/-- **(f) witness**: the shared read at 4104 touches only device 3's registers. -/
theorem witnessF_own : ∃ l, ∀ j < 32 / 8, winBoard.devOf (4096 + 8 + j) = some l := by
  obtain ⟨rt, hev⟩ := evF
  obtain ⟨l, bw, Aw, ow, hws, -, h⟩ := WinShareOwn.winReadS_own_deviceP (Init := Res.zero) f_okP rfl runF getF termF hev
  simp [cst, Promises.TVal.mk0] at hws; obtain ⟨rfl, rfl, rfl⟩ := hws
  exact ⟨l, h 8 rfl (by decide)⟩

/-- **(f) witness, per-byte shared form.** -/
theorem witnessF_own52 : WinOwn52.Own52 progF winBoard .w32 [cst (.num 4096), cst (.num 16), cst (.num 8)] := by
  obtain ⟨rt, hev⟩ := evF
  exact WinOwn52.winReadS_own52P f_okP (hA progF) (hR progF) rfl runF getF termF hev

theorem g_checked : accepts (checkProg progG) = true := by decide +kernel
theorem g_scope : ProgScopeOKW progG = true := by decide +kernel
theorem g_devKind : ((progG.find? (·.name == gBoard.dev)).map (·.kind == .device)).getD false = true := by decide +kernel
theorem g_wrap : accepts (check progG (bcx gBoard) (boardTermI gBoard.dev gBoard.devTy (mainRet progG))) = true := by
  decide +kernel
theorem g_wrapW : accepts (checkW progG (bcx gBoard) (boardTermI gBoard.dev gBoard.devTy (mainRet progG))) = true := by
  decide +kernel
theorem g_wrapScope : allOK (boardTermI gBoard.dev gBoard.devTy (mainRet progG)) = true := by decide +kernel
theorem g_argDrf : drf gBoard.argTy = true := by decide +kernel
theorem g_argTv : (TermClose.tb 0 gBoard.argTy && TermTv.mg gBoard.argTy && wrapOK gBoard.argTy) = true := by
  decide +kernel

theorem g_okP : BoardOKP progG gBP where
  checked := CoreTyping.ok_of_accepts g_checked
  scope := g_scope
  devKind := g_devKind
  wrap := CoreTyping.ok_of_accepts g_wrap
  wrapW := CoreTyping.ok_of_accepts g_wrapW
  wrapScope := g_wrapScope
  argDrf := g_argDrf
  argTv := g_argTv
  arg := z_argG
  regsIn := fun r v h => by   -- as winBoard_okP (lookup_three; `decide` on the ball over gBP.b.regs)
    have := lookup_three _ (by decide) r v h
    subst this; decide
  regsNodup := by decide
  devCode := .inr (by decide)
  pkg := by decide +kernel
  pkgDev := by decide

theorem sizeG : cG.ths.size = 1 := by decide +kernel
def thG : TTh := cG.ths[0]'(by rw [sizeG]; decide)
theorem getG : cG.ths[0]? = some thG := Array.getElem?_eq_getElem _
theorem termG : thG.term = .let_ "v" (.ext (.mmioRS (.var 0) .w32 .ro .plain) (.var "s")) readTail := by decide +kernel
theorem evG : ∃ rt, evalAt thG.env (.var "s") = some (rt, [cst (.num 8192)]) := by
  -- decide the `.map (·.2)` form (no witness metavariable), then recover `rt`.
  have h : (evalAt thG.env (.var "s")).map (·.2) = some [cst (.num 8192)] := by decide +kernel
  revert h
  cases evalAt thG.env (.var "s") with
  | none => intro h; cases h
  | some p =>
    intro h
    obtain ⟨rt, ws⟩ := p
    exact ⟨rt, congrArg (fun w => some (rt, w)) (Option.some.inj h)⟩

/-- **(g) witness**: the shared-register read touches register 8192, which belongs to a device. -/
theorem witnessG_own : ∃ l, gBoard.devOf 8192 = some l := by
  obtain ⟨rt, hev⟩ := evG
  obtain ⟨l, r, rest, hws, h⟩ := WinShareOwn.mmioS_own_deviceP (Init := Res.zero) g_okP rfl runG getG (.inl termG) hev
  simp [cst, Promises.TVal.mk0] at hws; obtain ⟨rfl, -⟩ := hws
  exact ⟨l, h⟩

end WinShareBoard
#print axioms WinShareBoard.witnessF_own
#print axioms WinShareBoard.witnessF_own52
#print axioms WinShareBoard.witnessG_own
