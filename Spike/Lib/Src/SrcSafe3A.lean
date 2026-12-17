import Spike.Lib.Src.SrcSafe3
import Spike.Lib.Src.SrcSafe2A

/-!
**The source safety of an `Accepted3a` program** (A64): `srcSafeS_of_initB_A3`, `srcSafeS_srcP1oA3`.
-/

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm A9NoSpawn TermRun Scc.Sem
open Scc.Lower (Accepted3a)

/-- **`SrcSafeS` from starts with the invariant and their boxes counted**
(A64), at `Accepted3a`. -/
theorem srcSafeS_of_initB_A3 {P : SrcSem.SrcParams} {p : Prog} (hacc : Accepted3a p = true)
    (hH : P.hooks = SrcSem.SrcHooks.none ∨ SrcOutProto.UsesWc P p)
    (hinit : ∀ c, P.init c → CfgB c ∧ CfgNoS AcqOp c) (hbox : ∀ c, P.init c → boxCount c ≤ allocCount c)
    (I : A64ConsumerS.InvS) : A64ConsumerS.SrcSafeS P p I where
  cell := fun _ _ _ hr h0 _ _ _ _ _ _ _ _ _ _ _ ht _ _ =>
    (noAcq_cell (progNoS_acq_of_accepted3a hacc) hH (fun c hc => (hinit c hc).2) hr h0 ht).elim
  xchg := fun _ _ _ hr h0 _ _ _ _ _ _ _ _ _ _ hs =>
    (reach_cfgB (blocksB_of_accepted3a hacc) (progNoS_acq_of_accepted3a hacc) hH hinit hr).1.xchg h0 hs
  box := fun _ _ hr => BoxCount.reach_boxLe hH hbox hr

/-- **The source safety of an `Accepted3a` program at WeakCore's output
hooks** (A64), at every start, for every frame invariant. -/
theorem srcSafeS_srcP1oA3 {p : Prog} (hacc : Accepted3a p = true) (arch : WeakMem.Arch)
    (I : A64ConsumerS.InvS) : A64ConsumerS.SrcSafeS (SrcSem.srcP1o arch p) p I :=
  srcSafeS_of_initB_A3 hacc (.inr (usesWc_srcP1o arch p)) (fun _ hc => progInit_cfgB3 hacc hc)
    (fun _ hc => BoxCount.progInit_boxLe hc) I

/--
info: 'Spike.Lib.LowerNode.srcSafeS_srcP1oA3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms srcSafeS_srcP1oA3

end Spike.Lib.LowerNode
