import Scc.Cert.MapsRtConstX64
import Scc.Cert.MapsRtConstA64

/-!
# Thread trampolines are not constant routines

scc emits one thread trampoline `scc_rt_thr_<mangled block name>` per spawned
block (`Scc.Lower.Names.thread`), so their tables are computed per program, like
the user functions' (`Scc.Cert.Maps.constRoutine`). Here: every routine with
constant tables, on both architectures, is a constant routine, and none is a
trampoline. The end-to-end case (two spawned blocks named `aworker` and
`_4Ring_worker`, certified and run on both architectures) is
`Scc/Test/thrname.w`, picked up by `Scc/Test/run.sh`.
-/

namespace Scc.Test.ThrName
open Scc.Cert.Maps

#guard Scc.Cert.MapsRtX64.rtConstX64.routines.all constRoutine
#guard Scc.Cert.MapsRtA64.rtConstA64.routines.all constRoutine
#guard !(Scc.Cert.MapsRtX64.rtConstX64.routines.any (startsK · "scc_rt_thr_"))
#guard !(Scc.Cert.MapsRtA64.rtConstA64.routines.any (startsK · "scc_rt_thr_"))
#guard !constRoutine "scc_rt_thr_aworker" && !constRoutine "scc_rt_thr__4Ring_worker"

end Scc.Test.ThrName
