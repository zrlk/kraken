/-
# SceSyntax — an alias of the core text syntax

The windows release shipped this module as a copy of `Syntax`'s parser and printer with the
window forms added, so that `.u` source and the sce front end could read and print the window types and the nine
window operations while the core refused them.  This release adopts those forms in `Syntax` itself (see its
header), so there is one parser: every name below is `Syntax`'s, re-exported unchanged (`SceSyntax.parseProg` is
`Syntax.parseProg`, and so on).  It therefore reads every form the core reads, including those added since
(`counter`, `devMapR`, `devMapO`, `lnNew`, `lend`, `takeBack`, `lnTry`, `lendTry`).  Kept for one release
so that code written against the windows release still builds; new code should use `Syntax`.
-/
import WeakCore.Syntax

namespace SceSyntax

export Syntax (winOpNames pWr showWr pIdxC pShape showShape pWAcc pMoC)
export Syntax (pWinTyBr pWinExt winAhead showWinExt pTy pTySum pTyProd pTyApp)
export Syntax (pTyAtom pTyName pAt atStartsAt pBrTy pBrAt pPath pCallRest)
export Syntax (pWordOf fopNames fcmpNames fop1Names bitNames bit1Names fenceNames fetchNames)
export Syntax (pFix pAfterAtom pOp afterOp pExpr pDecl pProg runP)
export Syntax (parseTy parseOp parseExpr parseDecl parseProto parseProto2 parseProg parseProgEnv)
export Syntax (showOp showExprLines render declSc showDecl showProg showType showExpr)
export Syntax (sameExpr sameOp sameDecl roundTrips roundTripReport)

end SceSyntax
