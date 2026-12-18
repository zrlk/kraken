import Binman.CexF5
import Binman.Theorems
import Binman.Witness
import Binman.Ragged
import Binman.WitnessFS
import Binman.WitnessSp
import Binman.WitnessTh
import Binman.CexTid
import Binman.Tid
import Binman.Derived
import Binman.CexDer
import Binman.StackCopy
import Binman.CexStk
import Binman.Large
import Binman.CexLarge
import Binman.CexLive
import Binman.CexOverlap
import Binman.HandshakeB

#print axioms Binman.CexF4.lost_object
#print axioms Binman.CexF4.freed_reachable
#print axioms Binman.CexF5.lost_object
#print axioms Binman.CexF5.use_after_free
#print axioms Binman.Inv.ofReach
#print axioms Binman.T1
#print axioms Binman.T2
#print axioms Binman.T3
#print axioms Binman.T4
#print axioms Binman.T5
#print axioms Binman.T6
#print axioms Binman.F6_noent
#print axioms Binman.held_current
#print axioms Binman.Witness.witnessA
#print axioms Binman.Witness.witnessB
#print axioms Binman.ragged
#print axioms Binman.clean_step
#print axioms Binman.Inv.ofReachS
#print axioms Binman.WitnessFS.witnessS
#print axioms Binman.CexSp.lost_object
#print axioms Binman.CexSp.use_after_free
#print axioms Binman.WitnessSp.witnessSp
#print axioms Binman.TInv.ofReach
#print axioms Binman.WitnessTh.witnessTh
#print axioms Binman.CexTid.stale_tid
#print axioms Binman.sp_needs_free
#print axioms Binman.sp_fresh
#print axioms Binman.tid_cur
#print axioms Binman.reachD_inv
#print axioms Binman.derived_T1
#print axioms Binman.rebuild_pinned
#print axioms Binman.CexDer.stale_derived
#print axioms Binman.reachK_inv
#print axioms Binman.stack_T1
#print axioms Binman.frC_blocked
#print axioms Binman.CexStk.stale_frame
#print axioms Binman.reachL_reach
#print axioms Binman.LInv.ofReach
#print axioms Binman.large_keep
#print axioms Binman.large_rch
#print axioms Binman.large_T1
#print axioms Binman.large_noev
#print axioms Binman.CexLarge.tail_freed
#print axioms Binman.CexLive.livelock
#print axioms Binman.CexLive.fixed
#print axioms Binman.CexStarve.starve
#print axioms Binman.tr_push
#print axioms Binman.mark_ends
#print axioms Binman.hs_ends
#print axioms Binman.hs3_ends
#print axioms Binman.CexOverlap.overlap
#print axioms Binman.bprio_of_prio
#print axioms Binman.fprio_of_bprio
#print axioms Binman.hsF_ends
#print axioms Binman.hs3F_ends
#print axioms Binman.hsB_ends
#print axioms Binman.hs3B_ends
