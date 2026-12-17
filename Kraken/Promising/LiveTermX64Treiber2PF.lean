/-
**Stage 4: no fault is reachable for the x64 `treiber2.kl` worker on the
semantic machine** (`Config.FaultFreeSem`, `Arch.tso`), and the public
termination theorem `x64_treiber2_termBoundSem_of_noEmptyRead` concluding
termination together with fault freedom.

The cells of `LiveTermX64Treiber2Trees.lean` fault on a misaligned access
(rule H). The addresses are `top` (positions `2`, `4`, `7`, `11`), the
thread's node `%rbx` (position `3`) and the node read `%rax` (position
`10`), which comes from a load of `top`. Fault freedom therefore needs a value
invariant (`LiveTreiberPtrG.lean`):

- every message to an 8-byte location carries a null or 8-aligned value
  (`MGood`), and so does every 8-byte initial value (`InitG`);
- per thread (`TG`): `Static`, a pc in `tPcs` and the pointer facts `PcG`
  (`%rbx` 8-aligned up to position `12`; `%rax` a pointer after a load of
  `top`, with `ZF` iff it is null after `testq`, and 8-aligned at `10`;
  `%rcx` a pointer after the link load);
- promises: a promised message is a future write of the promising thread's
  own solo run (`promGood_of_runM`), and every write is `MGood`.

With `top` 8-aligned every cell's rule-H check passes, so each cell's tree is
fault-free (`noFault`).
-/
import Kraken.Promising.LiveTermX64Treiber2
import Kraken.Promising.LiveTreiberPtrG
import Kraken.Promising.SLR.ChainK.FaultFree
import Kraken.Promising.SLR.Sim.NoFault
import Kraken.Promising.LiveNoStuck

namespace Kraken.Promising.Live.TermX64Treiber2

set_option linter.unusedSectionVars false

open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Live Kraken.Promising.Live.Sem
open Kraken.Promising.Live.Term Kraken.Promising.Live.Bridge
open Kraken.Promising.Live.TermX64Treiber2Trees Kraken.Promising.Live.TermX64Treiber2Step
open Kraken.Promising.Live.TreiberPtrG
open Kraken.Promising.X64.EnvG.Treiber2X (treiber2ImageV symT2 labT2 StartWV)

variable [layout : _root_.Layout] [hv : Executable.ValidLayout (layout treiber2ImageV)]

set_option hygiene false in
local notation "pcT" => (layout treiber2ImageV).addrOf

/-! ## The per-thread pointer facts -/

/-- The thread's node `%rbx` is 8-aligned. -/
abbrev RA (s : MachineData) : Prop := EvTree.naturallyAligned 8 (s.regs.get64 .rbx) = true

/-- The pointer facts at each position: `%rbx` 8-aligned up to `12`; `%rax`
(loaded from `top`) a pointer where it is stored (`3`) or tested (`8`, `9`,
with `ZF` iff null at `9`) and 8-aligned at the link load (`10`); `%rcx`
(loaded from a link) a pointer at its `cmpxchg` (`11`). -/
def PcG (s : MachineData) : Nat → Prop
  | 2 => RA s
  | 3 => RA s ∧ G (s.regs.get64 .rax)
  | 4 => RA s
  | 5 => RA s
  | 7 => RA s
  | 8 => RA s ∧ G (s.regs.get64 .rax)
  | 9 => RA s ∧ G (s.regs.get64 .rax) ∧ (s.status.zf = true ↔ s.regs.get64 .rax = 0#64)
  | 10 => RA s ∧ EvTree.naturallyAligned 8 (s.regs.get64 .rax) = true
  | 11 => RA s ∧ G (s.regs.get64 .rcx)
  | 12 => RA s
  | _ => True

/-- **The per-thread state facts for fault freedom**: `Static` and a
position in `tPcs` with its `PcG` facts. -/
structure TG (s : isa.State) : Prop where
  st : Static s
  pc : ∃ i ∈ tPcs, s.st.2 = pcT i ∧ PcG s.st.1 i

/-- The result of one step for fault freedom: the facts kept, and no write
or one `MGood` write. -/
def Res (u : Thread isa) (mem : Memory) (o : Outcome isa) : Prop :=
  TG o.thread.st ∧
    ((o.mem = mem ∧ o.thread.prom = u.prom) ∨ ∃ w, WEff mem o.mem u.prom o.thread.prom w ∧ MGood w)

/-! ## One step keeps the facts -/

section Steps

variable {u : Thread isa} {tid : Nat} {mem : Memory} {outs : List (Except String (Outcome isa))}
  {o : Outcome isa}
  (hat : EvTree.naturallyAligned 8 (symT2 "top") = true) (hT : TG u.st) (hM : MsgG u.prom mem)
  (hI0 : InitG mem) (hs : stepOne Arch.tso u tid mem = some outs) (ho : .ok o ∈ outs)

include hat hT hM hI0 hs ho

/-- The loads of `top` (positions `2` and `7`): `%rax` becomes a pointer. -/
theorem gLd {i : Nat} (hi : i = 2 ∨ i = 7) (hpc : u.st.st.2 = pcT i) (hG : PcG u.st.st.1 i) :
    Res u mem o := by
  have hm : i ∈ tPcs ∧ i ≠ 16 := by rcases hi with rfl | rfl <;> decide
  have hA := hT.st.at hm.1 hm.2 hpc
  obtain ⟨g, hg, hex⟩ := exec_ldtop _ hi hA (hT.st.d8 _) hat
  obtain ⟨ts, v, hst, hrd, hnp, -, hm', hp, -⟩ := TicketLoopCert.spec_load_np _ _ hex hs ho
  have hv : G (v.setWidth 64) := readG hM hI0 rfl hrd hnp
  have hra : RA u.st.st.1 := by rcases hi with rfl | rfl <;> exact hG
  have h1 : RA (g v) := by unfold RA; rw [(hg v).2.2]; exact hra
  have h2 : G ((g v).regs.get64 .rax) := by rw [(hg v).2.1]; exact hv
  have hS' : Static o.thread.st := by rw [hst]; exact hT.st.goto _ _ (hg v).1
  refine ⟨?_, .inl ⟨hm', hp⟩⟩
  rcases hi with rfl | rfl
  · exact ⟨hS', 3, by decide, by rw [hst], by rw [hst]; exact ⟨h1, h2⟩⟩
  · exact ⟨hS', 8, by decide, by rw [hst], by rw [hst]; exact ⟨h1, h2⟩⟩

/-- `movq %rax,(%rbx)` (position `3`): writes the pointer `%rax`. -/
theorem g3 (hpc : u.st.st.2 = pcT 3) (hG : PcG u.st.st.1 3) : Res u mem o := by
  have hG' := (show RA u.st.st.1 ∧ G (u.st.st.1.regs.get64 .rax) from hG)
  obtain ⟨hst, hw⟩ := q3 hT.st hs ho hpc
  refine ⟨⟨by rw [hst]; exact hT.st.goto _ _ rfl, 4, by decide, by rw [hst], by rw [hst]; exact hG'.1⟩,
    .inr ⟨_, WriteP.weff hw, fun _ => ?_⟩⟩
  show G ((BitVec.setWidth 128 (u.st.st.1.regs.get64 .rax)).setWidth 64)
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  exact hG'.2

/-- `lock cmpxchgq %R,(top)` (positions `4` with `%rbx`, `11` with `%rcx`):
writes the node or the link read, both pointers. -/
theorem gCas {i : Nat} {r : Reg64} (hi : (i = 4 ∧ r = .rbx) ∨ (i = 11 ∧ r = .rcx)) (hpc : u.st.st.2 = pcT i)
    (hG : PcG u.st.st.1 i) : Res u mem o := by
  obtain ⟨tr, old, md, hd, -, -, hrbx, hst, -, -, hc⟩ := qcas hT.st hs ho hi hpc
  have hra : RA u.st.st.1 ∧ G (u.st.st.1.regs.get64 r) := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hG, .inr hG⟩
    · exact (show RA u.st.st.1 ∧ G (u.st.st.1.regs.get64 .rcx) from hG)
  have hra' : RA md := by unfold RA; rw [hrbx]; exact hra.1
  have hS' : Static o.thread.st := by rw [hst]; exact hT.st.goto _ _ hd
  have hT' : TG o.thread.st := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hS', 5, by decide, by rw [hst], by rw [hst]; exact hra'⟩
    · exact ⟨hS', 12, by decide, by rw [hst], by rw [hst]; exact hra'⟩
  refine ⟨hT', ?_⟩
  rcases hc with ⟨-, hm, hp, -⟩ | ⟨-, hw, -⟩
  · exact .inl ⟨hm, hp⟩
  · refine .inr ⟨_, WriteP.weff hw, fun _ => ?_⟩
    show G ((BitVec.setWidth 128 (u.st.st.1.regs.get64 r)).setWidth 64)
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    exact hra.2

/-- `jne push` (position `5`). -/
theorem g5 (hpc : u.st.st.2 = pcT 5) (hG : PcG u.st.st.1 5) : Res u mem o := by
  obtain ⟨⟨hm, hp, -⟩, hst, -⟩ := q5 hT.st hs ho hpc
  have hra : RA u.st.st.1 := hG
  refine ⟨?_, .inl ⟨hm, hp⟩⟩
  cases hz : u.st.st.1.status.zf
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hst
    exact ⟨by rw [hst]; exact hT.st.goto _ _ rfl, 2, by decide, by rw [hst], by rw [hst]; exact hra⟩
  · simp only [hz, ↓reduceIte] at hst
    exact ⟨by rw [hst]; exact hT.st.goto _ _ rfl, 7, by decide, by rw [hst], by rw [hst]; exact hra⟩

/-- `testq %rax,%rax` (position `8`): `ZF` iff `%rax` is null. -/
theorem g8 (hpc : u.st.st.2 = pcT 8) (hG : PcG u.st.st.1 8) : Res u mem o := by
  have hG' := (show RA u.st.st.1 ∧ G (u.st.st.1.regs.get64 .rax) from hG)
  obtain ⟨⟨hm, hp, -⟩, md, hd, hr, hz, hst, -⟩ := q8 hT.st hs ho hpc
  refine ⟨⟨by rw [hst]; exact hT.st.goto _ _ hd, 9, by decide, by rw [hst], ?_⟩, .inl ⟨hm, hp⟩⟩
  rw [hst]
  show RA md ∧ G (md.regs.get64 .rax) ∧ (md.status.zf = true ↔ md.regs.get64 .rax = 0#64)
  unfold RA
  rw [hr]
  exact ⟨hG'.1, hG'.2, hz⟩

/-- `je pop` (position `9`): to `10` only with `%rax` nonzero, hence 8-aligned. -/
theorem g9 (hpc : u.st.st.2 = pcT 9) (hG : PcG u.st.st.1 9) : Res u mem o := by
  have hG' := (show RA u.st.st.1 ∧ G (u.st.st.1.regs.get64 .rax) ∧
    (u.st.st.1.status.zf = true ↔ u.st.st.1.regs.get64 .rax = 0#64) from hG)
  obtain ⟨⟨hm, hp, -⟩, hst, -⟩ := q9 hT.st hs ho hpc
  refine ⟨?_, .inl ⟨hm, hp⟩⟩
  cases hz : u.st.st.1.status.zf
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hst
    have hn : ¬ u.st.st.1.regs.get64 .rax = 0#64 := fun e => by
      have := hG'.2.2.mpr e
      rw [hz] at this
      exact Bool.false_ne_true this
    exact ⟨by rw [hst]; exact hT.st.goto _ _ rfl, 10, by decide, by rw [hst],
      by rw [hst]; exact ⟨hG'.1, al_of_G hG'.2.1 hn⟩⟩
  · simp only [hz, ↓reduceIte] at hst
    exact ⟨by rw [hst]; exact hT.st.goto _ _ rfl, 7, by decide, by rw [hst], by rw [hst]; exact hG'.1⟩

/-- `movq (%rax),%rcx` (position `10`): `%rcx` becomes a pointer. -/
theorem g10 (hpc : u.st.st.2 = pcT 10) (hG : PcG u.st.st.1 10) : Res u mem o := by
  have hG' := (show RA u.st.st.1 ∧ EvTree.naturallyAligned 8 (u.st.st.1.regs.get64 .rax) = true from hG)
  have hA := hT.st.at (by decide) (by decide) hpc
  obtain ⟨g, hg, hex⟩ := exec_ldlink _ hA (hT.st.d8 _) hG'.2
  obtain ⟨ts, v, hst, hrd, hnp, -, hm', hp, -⟩ := TicketLoopCert.spec_load_np _ _ hex hs ho
  have hv : G (v.setWidth 64) := readG hM hI0 rfl hrd hnp
  refine ⟨⟨by rw [hst]; exact hT.st.goto _ _ (hg v).1, 11, by decide, by rw [hst], ?_⟩, .inl ⟨hm', hp⟩⟩
  rw [hst]
  show RA (g v) ∧ G ((g v).regs.get64 .rcx)
  unfold RA
  rw [(hg v).2.2.1, (hg v).2.2.2]
  exact ⟨hG'.1, hv⟩

/-- `jne pop` (position `12`). -/
theorem g12 (hpc : u.st.st.2 = pcT 12) (hG : PcG u.st.st.1 12) : Res u mem o := by
  obtain ⟨⟨hm, hp, -⟩, hst, -⟩ := q12 hT.st hs ho hpc
  have hra : RA u.st.st.1 := hG
  refine ⟨?_, .inl ⟨hm, hp⟩⟩
  cases hz : u.st.st.1.status.zf
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hst
    exact ⟨by rw [hst]; exact hT.st.goto _ _ rfl, 7, by decide, by rw [hst], by rw [hst]; exact hra⟩
  · simp only [hz, ↓reduceIte] at hst
    exact ⟨by rw [hst]; exact hT.st.goto _ _ rfl, 13, by decide, by rw [hst], by rw [hst]; trivial⟩

/-- `movq %rax,%r12` (position `13`). -/
theorem g13 (hpc : u.st.st.2 = pcT 13) : Res u mem o := by
  obtain ⟨⟨hm, hp, -⟩, md, hd, -, hst, -⟩ := q13 hT.st hs ho hpc
  exact ⟨⟨by rw [hst]; exact hT.st.goto _ _ hd, 14, by decide, by rw [hst], by rw [hst]; trivial⟩,
    .inl ⟨hm, hp⟩⟩

/-- `jmp done` (position `14`). -/
theorem g14 (hpc : u.st.st.2 = pcT 14) : Res u mem o := by
  obtain ⟨⟨hm, hp, -⟩, hst, -⟩ := q14 hT.st hs ho hpc
  exact ⟨⟨by rw [hst]; exact hT.st.goto _ _ rfl, 16, by decide, by rw [hst], by rw [hst]; trivial⟩,
    .inl ⟨hm, hp⟩⟩

/-- **One instruction step keeps the pointer facts, and its write (if any)
is `MGood`.** -/
theorem stepG : Res u mem o := by
  obtain ⟨i, hi, hpc, hG⟩ := hT.pc
  simp only [tPcs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gLd hat hT hM hI0 hs ho (.inl rfl) hpc hG
  · exact g3 hat hT hM hI0 hs ho hpc hG
  · exact gCas hat hT hM hI0 hs ho (.inl ⟨rfl, rfl⟩) hpc hG
  · exact g5 hat hT hM hI0 hs ho hpc hG
  · exact gLd hat hT hM hI0 hs ho (.inr rfl) hpc hG
  · exact g8 hat hT hM hI0 hs ho hpc hG
  · exact g9 hat hT hM hI0 hs ho hpc hG
  · exact g10 hat hT hM hI0 hs ho hpc hG
  · exact gCas hat hT hM hI0 hs ho (.inr ⟨rfl, rfl⟩) hpc hG
  · exact g12 hat hT hM hI0 hs ho hpc hG
  · exact g13 hat hT hM hI0 hs ho hpc
  · exact g14 hat hT hM hI0 hs ho hpc
  · rw [stepOne_end hT.st hpc] at hs; cases hs

end Steps

/-! ## No faulting tree -/

/-- At the end address the worker has no instruction. -/
theorem exec_end {s : isa.State} (h : Static s) (hpc : s.st.2 = pcT 16) : isa.exec s = none := by
  show X64.exec s = none
  unfold X64.exec
  rw [hpc, h.endPc]
  simp

/-- Close `tree.NoFault` for a concrete cell tree. -/
local macro "nf" : tactic => `(tactic|
  first | trivial | exact fun _ => trivial | exact ⟨by decide, fun _ => trivial⟩)

/-- **With the pointer facts and `top` 8-aligned, the next instruction's tree
has no fault leaf.** -/
theorem noFault (hat : EvTree.naturallyAligned 8 (symT2 "top") = true) {s : isa.State} (hT : TG s) :
    ∀ tree, isa.exec s = some tree → tree.NoFault := by
  intro tree htr
  obtain ⟨i, hi, hpc, hG⟩ := hT.pc
  have hS := hT.st
  simp only [tPcs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨g, -, he⟩ := exec_ldtop _ (.inl rfl) (hS.at (by decide) (by decide) hpc) (hS.d8 _) hat
    rw [he] at htr; cases htr; nf
  · rw [exec_stlink _ (hS.at (by decide) (by decide) hpc) (hS.d8 _)
      (show RA s.st.1 ∧ G (s.st.1.regs.get64 .rax) from hG).1] at htr
    cases htr; nf
  · obtain ⟨g, -, he⟩ := exec_cas _ (.inl ⟨rfl, rfl⟩) (hS.at (by decide) (by decide) hpc) (hS.d8 _)
      (atomicOK_locked8 hat)
    rw [he] at htr; cases htr; nf
  · rw [exec_jne5 _ (hS.at (by decide) (by decide) hpc)] at htr; cases htr; nf
  · obtain ⟨g, -, he⟩ := exec_ldtop _ (.inr rfl) (hS.at (by decide) (by decide) hpc) (hS.d8 _) hat
    rw [he] at htr; cases htr; nf
  · rw [exec_test _ (hS.at (by decide) (by decide) hpc)] at htr; cases htr; nf
  · rw [exec_je _ (hS.at (by decide) (by decide) hpc)] at htr; cases htr; nf
  · obtain ⟨g, -, he⟩ := exec_ldlink _ (hS.at (by decide) (by decide) hpc) (hS.d8 _)
      (show RA s.st.1 ∧ EvTree.naturallyAligned 8 (s.st.1.regs.get64 .rax) = true from hG).2
    rw [he] at htr; cases htr; nf
  · obtain ⟨g, -, he⟩ := exec_cas _ (.inr ⟨rfl, rfl⟩) (hS.at (by decide) (by decide) hpc) (hS.d8 _)
      (atomicOK_locked8 hat)
    rw [he] at htr; cases htr; nf
  · rw [exec_jne12 _ (hS.at (by decide) (by decide) hpc)] at htr; cases htr; nf
  · obtain ⟨md, -, -, he⟩ := exec_mov13 _ (hS.at (by decide) (by decide) hpc)
    rw [he] at htr; cases htr; nf
  · rw [exec_jmp _ (hS.at (by decide) (by decide) hpc)] at htr; cases htr; nf
  · rw [exec_end hS hpc] at htr; cases htr

/-! ## The global invariant -/

section Global

/-- **The fault-freedom invariant of a configuration**: every message is
`MGood`, every 8-byte initial value a pointer, every thread `TG`. -/
structure GI (c : Config isa) : Prop where
  msg : MsgG [] c.mem
  init : InitG c.mem
  thr : ∀ (i : Nat) (u : Thread isa), c.threads[i]? = some u → TG u.st

/-- The solo-run step facts (memory outside the promise set). -/
theorem soloStep (hat : EvTree.naturallyAligned 8 (symT2 "top") = true) {tid : Nat} {u : Thread isa}
    {mem : Memory} {outs : List (Except String (Outcome isa))} {o : Outcome isa}
    (h : TG u.st ∧ MsgG u.prom mem ∧ InitG mem)
    (hs : stepOne Arch.tso u tid mem = some outs) (ho : .ok o ∈ outs) :
    (TG o.thread.st ∧ MsgG o.thread.prom o.mem ∧ InitG o.mem) ∧
      ((o.mem = mem ∧ o.thread.prom = u.prom) ∨ ∃ w, WEff mem o.mem u.prom o.thread.prom w ∧ MGood w) := by
  obtain ⟨hT', he⟩ := stepG hat h.1 h.2.1 h.2.2 hs ho
  refine ⟨⟨hT', ?_, initG_prefix h.2.2 (stepOne_dord _ hs ho).2.2.1⟩, he⟩
  rcases he with ⟨hm, hp⟩ | ⟨w, hw, hq⟩
  · rw [hm, hp]; exact h.2.1
  · exact msgG_weff h.2.1 hw hq

/-- **A semantic step keeps the fault-freedom invariant.** -/
theorem GI.step (hat : EvTree.naturallyAligned 8 (symT2 "top") = true) {fuel tid : Nat} {c c' : Config isa}
    (h : GI c) (hst : StepSem Arch.tso fuel tid c c') : GI c' := by
  rcases hst with ⟨u, outs, o, ht, hs, ho, -, rfl⟩ | ⟨u, w, ht, -, hc, rfl⟩
  · obtain ⟨hT', he⟩ := stepG hat (h.thr tid u ht) (msgG_of_nil h.msg) h.init hs ho
    refine ⟨?_, initG_prefix h.init (stepOne_dord _ hs ho).2.2.1, fun i v hv => ?_⟩
    · rcases he with ⟨hm, -⟩ | ⟨w, hw, hq⟩
      · show MsgG [] o.mem; rw [hm]; exact h.msg
      · exact msgNil_weff h.msg hw hq
    · rcases SpinStep.wt_get ht hv with ⟨-, rfl⟩ | ⟨-, hv⟩
      · exact hT'
      · exact h.thr i v hv
  · have hlast : (c.mem.append w).2 = c.mem.last + 1 := rfl
    have hSI : TG (promThread u c.mem w).st ∧ MsgG (promThread u c.mem w).prom (c.mem.append w).1 ∧
        InitG (c.mem.append w).1 := by
      refine ⟨h.thr tid u ht, fun ts w' hg hn => ?_, initG_prefix h.init (Memory.Prefix.append _ _)⟩
      rcases Memory.get?_append_eq_some _ _ hg with ⟨-, hg'⟩ | ⟨rfl, -⟩
      · exact h.msg ts w' hg' (by simp)
      · exact absurd (List.mem_append_right _ (List.mem_singleton.mpr hlast.symm)) hn
    have hw : MGood w := by
      obtain ⟨t', mem', hr, hp⟩ := hc
      exact promGood_of_runM (fun v m => TG v.st ∧ MsgG v.prom m ∧ InitG m) MGood
        (fun h hs ho => soloStep hat h hs ho) hr hp hSI _
        (List.mem_append_right _ (List.mem_singleton.mpr hlast)) w (Memory.get?_append_last _ _)
    refine ⟨msgNil_weff (p := []) (p' := []) h.msg (.inl ⟨rfl, by simp⟩) hw, hSI.2.2, fun i v hv => ?_⟩
    rcases SpinStep.wt_get ht hv with ⟨-, rfl⟩ | ⟨-, hv⟩
    · exact hSI.1
    · exact h.thr i v hv

end Global

/-! ## Termination and fault freedom -/

/-- **Termination and fault freedom of the x64 `treiber2.kl` worker on the
semantic machine, under every schedule, given `NoEmptyRead`**: any number of
threads, each a `StartWV` state (`treiber2ImageV`, at `worker`, no
declarations, empty private memory) whose node `%rbx` is 8-aligned and not
`top`; `top` 8-aligned; every 8-byte initial value null or 8-aligned. At
every fuel at which `NoEmptyRead` holds from the start, one bound on every
semantic trace (`TermBoundSem`), and no reachable configuration has a
faulting step (`Config.FaultFreeSem`). -/
theorem x64_treiber2_termBoundSem_of_noEmptyRead {fuel : Nat}
    (hat : EvTree.naturallyAligned 8 (symT2 "top") = true) {states : List isa.State}
    {initMem : List (Loc × Val)}
    (hI : ∀ p ∈ initMem, p.1.bytes = 8 →
      p.2.setWidth 64 = 0 ∨ EvTree.naturallyAligned 8 (p.2.setWidth 64) = true)
    (hs : ∀ s ∈ states, ∃ n, StartWV n s ∧ n ≠ symT2 "top" ∧ EvTree.naturallyAligned 8 n = true)
    (hne : NoEmptyRead fuel (Config.init states initMem)) :
    TermBoundSem Arch.tso fuel (Config.init states initMem : Config isa) ∧
      Config.FaultFreeSem Arch.tso fuel (Config.init states initMem : Config isa) := by
  refine ⟨termBoundSem_of_noEmptyRead (fun s hm => let ⟨n, h, hn, _⟩ := hs s hm; ⟨n, h, hn⟩) hne,
    fun c hc tid m => ?_⟩
  have h0 : GI (Config.init states initMem : Config isa) := by
    refine ⟨fun ts w hg _ => by simp [Config.init, Memory.get?] at hg, initG_of_list hI, fun i u hu => ?_⟩
    simp only [Config.init, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hu
    obtain ⟨s, hm, rfl⟩ := hu
    obtain ⟨n, hS, -, ha⟩ := hs s (List.mem_of_getElem? hm)
    refine ⟨⟨hS.exe, hS.decls, hS.endPc.trans label_done, hS.d8⟩, 2, by decide, hS.pc.trans label_worker, ?_⟩
    show RA s.st.1
    unfold RA
    rw [hS.rbx]
    exact ha
  have hg := NoStuck.reachableSem_inv GI (fun _ _ _ h hst => h.step hat hst) hc h0
  cases hu : c.threads[tid]? with
  | none => rintro ⟨outs, hso, -⟩; simp [stepThread, hu] at hso
  | some u =>
    exact Config.not_faultStep_of_noFaultRun _ hu
      (fun tree htr => (noFault hat (hg.thr tid u hu) tree htr).run _ _ _ _) m

end Kraken.Promising.Live.TermX64Treiber2
