/-
The device windows of the AArch64 device litmus tests (`DevLitmusA64.lean`) are
well formed (`DevWin.WF`), so the hypotheses of the placement theorems
(`DevPlaceA64.lean`, `DevPlaceX64.lean`) are satisfiable: with no initial memory
and with the one initialised location the tests use.
-/
import Kraken.Promising.DevLitmusA64

namespace DevLitmusWF
open Kraken Kraken.Promising DevLitmusA64

example : DevWin.WF [P, Q] {} [] := by
  constructor <;> decide

example : DevWin.WF [P, Q] (Decls.ofInit [(⟨0x1000, 4⟩, 1)]) [(⟨0x1000, 4⟩, 1)] := by
  constructor <;> decide

end DevLitmusWF
