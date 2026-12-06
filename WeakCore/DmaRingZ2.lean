import WeakCore.DmaRingLit
import WeakCore.TermZeroS
/-! # DmaRingZ2: `BoardOKI ringLit ringBoardLit` as a kernel-checked THEOREM.
`zero_decide` (`TermZeroS`) handles the `Op.zero` declarations. -/
namespace DmaRingZ2
open CoreLang CoreTerm TermRun TermSound TermScope TermStartW TermStartD TermStartDI DmaRingLit
theorem z_scope : ProgScopeOKW ringLit = true := by zero_decide
theorem z_checked : accepts (checkProg ringLit) = true := by zero_decide
theorem z_wrap : accepts (check ringLit (bcx ringBoardLit) (boardTermI ringBoardLit.dev ringBoardLit.devTy (mainRet ringLit))) = true := by zero_decide
theorem z_wrapW : accepts (checkW ringLit (bcx ringBoardLit) (boardTermI ringBoardLit.dev ringBoardLit.devTy (mainRet ringLit))) = true := by zero_decide
theorem ringLit_boardOKI : BoardOKI ringLit ringBoardLit where
  checked := ok_of_accepts z_checked
  scope := z_scope
  devKind := lit_devKind
  wrap := ok_of_accepts z_wrap
  wrapW := ok_of_accepts z_wrapW
  wrapScope := lit_wrapScopeI
  argDrf := lit_argDrf
  argTv := lit_argTv
  arg := lit_argOK
  regsIn := fun _ _ h => by cases h
  regsNodup := List.nodup_nil
  devCode := .inl rfl
  noWinArg := by decide
end DmaRingZ2
#print axioms DmaRingZ2.ringLit_boardOKI
