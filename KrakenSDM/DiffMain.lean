module

import KrakenSDM.Diff

/-! `lake exe kraken_sdm_diff [seed] [count]`: run the differential test and print a report.
`lake exe kraken_sdm_diff encodings [seed] [count]`: print random instructions and their encodings.
`lake exe kraken_sdm_diff hw [seed] [count]`: print random tests for `tool/hw-diff.py`. -/

public def main (args : List String) : IO UInt32 := do
  if args[0]? == some "hw" then
    let seed := (args[1]? >>= String.toNat?).getD 1
    let n := (args[2]? >>= String.toNat?).getD 1000
    for l in KrakenSDM.Diff.hwLines seed n do IO.println l
    return 0
  if args[0]? == some "encodings" then
    let seed := (args[1]? >>= String.toNat?).getD 1
    let n := (args[2]? >>= String.toNat?).getD 1000
    for l in KrakenSDM.Diff.encodingLines seed n do IO.println l
    return 0
  let seed := (args[0]? >>= String.toNat?).getD 1
  let n := (args[1]? >>= String.toNat?).getD 1000
  let st := KrakenSDM.Diff.runTests seed n
  IO.println st.report
  return if st.failed then 1 else 0
