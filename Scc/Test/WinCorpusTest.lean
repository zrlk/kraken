import Scc.Test.WinCorpus
import WeakCore.USyntaxTest
import WeakCore.WinStartBoard

/-!
# The parser comparison's built-in window programs are WeakCore's

`Scc.Test.WinCorpus`' texts are printed from WeakCore's window programs: each equals
`Syntax.showProg` of its source, so a change on either side fails here. (Not in
`Scc/Test/ParserEquiv.lean`: that module defines a `main`, and so does a module these import.)
-/

namespace Scc.Test.WinCorpusTest
open CoreTerm

#guard Syntax.showProg (USyntaxTest.progU USyntaxTest.WinDrop.winU) == WinCorpus.winOpsSrc
#guard Syntax.showProg WinStartBoard.winProg == WinCorpus.winStartSrc
-- the walk at alignment 12, the sum of two windows, the checked read and the restricted block
#guard Syntax.showProg ([0, 2, 3, 8].filterMap (USyntaxTest.WinDrop.winDecls[·]?)) == WinCorpus.winWalkSrc

end Scc.Test.WinCorpusTest
