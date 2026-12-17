/-
**Stage 4: no fault is reachable for `treiber2`-shaped workers on the
semantic machine** (`Config.FaultFreeSem`), position-parametric as
`LiveTermTreiber2P.lean`.

The cells of `Cells W σ data` fault on a misaligned access. The addresses of
`LDR X4,[X2,#8]` (position `12`) and `LDR W11,[X2]` (position `18`) come
from a pointer loaded from `top`, so fault freedom needs a value invariant:

- `G a`: `a` is `0` or 8-aligned (a null or node pointer);
- `MGood w`: a message to an 8-byte location carries a `G` value; every
  message in memory is `MGood`, and every 8-byte initial value is `G`
  (`InitG`);
- per thread (`TG`): `Static`, the position fact `PcI` and the pointer fact
  `PcG` (`X2` is `G` after a load of `top`, 8-aligned once `CBZ` has seen it
  nonzero; `X4` is `G` after the link load), and its node `X1` 8-aligned;
- promises: a promised message is a future write of the promising thread's
  own solo run (`promGood_of_runM`), and every write is `MGood`.

With `top` 8-aligned, every cell's alignment premise holds, so each cell's
tree is fault-free (`noFault`), and `term_faultFree_genP` gives termination
(`term_sem_genP`) together with fault freedom.
-/
import Kraken.Promising.LiveTermTreiber2P
import Kraken.Promising.LiveTreiberPtrG
import Kraken.Promising.SLR.ChainK.FaultFree
import Kraken.Promising.SLR.Sim.NoFault
import Kraken.Promising.LiveNoStuck

namespace Kraken.Promising.Live.TermTreiber2P

set_option linter.unusedSectionVars false

open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Live Kraken.Promising.Live.Sem
open Kraken.Promising.Live.Term Kraken.Promising.Live.Bridge
open Kraken.Promising.Live.TermTreiber2 (topL PcI)
open Kraken.Promising.SLR.A64Trees (At goto)
open Kraken.Promising.Live.TicketStep (spec_done)
open Kraken.Promising.Live.SemShape (spec_store_p)

/-! ## Pointer values (`LiveTreiberPtrG.lean`) -/

open Kraken.Promising.Live.TreiberPtrG

theorem al4_of_al8 {a : BitVec 64} (h : EvTree.naturallyAligned 8 a = true) :
    EvTree.naturallyAligned 4 a = true := by
  simp only [EvTree.naturallyAligned, beq_iff_eq] at h ⊢
  omega

variable [layout : _root_.Layout]

/-! ## The per-thread pointer facts -/

/-- The pointer facts at each position: `X2` (loaded from `top`) a pointer
where it is stored (`4`) or tested (`11`), 8-aligned after a nonzero test
(`12`–`18`); `X4` (loaded from a link) a pointer until its `CASAL` (`13`,
`14`). -/
def PcG (s : MachineData) : Nat → Prop
  | 4 => G s.regs.X2.toBitVec
  | 11 => G s.regs.X2.toBitVec
  | 13 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true ∧ G s.regs.X4.toBitVec
  | 14 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true ∧ G s.regs.X4.toBitVec
  | 12 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true
  | 15 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true
  | 16 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true
  | 17 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true
  | 18 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true
  | _ => True

/-- **The per-thread state facts for fault freedom**: `Static`, the position
with its `PcI` and `PcG` facts, and an 8-aligned node. -/
structure TG (W : Program) (σ : Nat → Nat) (data : Bool) (t : BitVec 64) (s : isa.State) : Prop where
  st : Static W σ data t s
  pc : ∃ i ∈ pcsD data, s.st.2 = pcS W σ i ∧ PcI s.st.1 i ∧ PcG s.st.1 i
  a1 : EvTree.naturallyAligned 8 s.st.1.regs.X1.toBitVec = true

theorem TG.pcOK {W : Program} {σ : Nat → Nat} {data : Bool} {t : BitVec 64} {s : isa.State}
    (h : TG W σ data t s) : PcOK W σ data s :=
  let ⟨i, hi, hp, hI, _⟩ := h.pc
  ⟨i, hi, hp, hI⟩

/-- The result of one step for fault freedom: the facts kept, and no write
or one `MGood` write. -/
def Res (W : Program) (σ : Nat → Nat) (data : Bool) (t : BitVec 64) (u : Thread isa) (mem : Memory)
    (o : Outcome isa) : Prop :=
  TG W σ data t o.thread.st ∧
    ((o.mem = mem ∧ o.thread.prom = u.prom) ∨ ∃ w, WEff mem o.mem u.prom o.thread.prom w ∧ MGood w)

section Steps

variable {W : Program} {σ : Nat → Nat} {data : Bool} (C : Cells W σ data)
  {t : BitVec 64} {u : Thread isa} {tid : Nat} {mem : Memory}
  {outs : List (Except String (Outcome isa))} {o : Outcome isa}

include C in
theorem tg {s : isa.State} (hS : Static W σ data t s) (hP : PcOK W σ data s) {k : Nat} (hk : k ∈ pcsD data)
    (hpk : s.st.2 = pcS W σ k) (hG : PcG s.st.1 k)
    (ha : EvTree.naturallyAligned 8 s.st.1.regs.X1.toBitVec = true) : TG W σ data t s := by
  obtain ⟨j, hj, hpj, hIj⟩ := hP
  have e := C.inj hj hk (hpj.symm.trans hpk)
  subst e
  exact ⟨hS, ⟨j, hj, hpj, hIj, hG⟩, ha⟩

variable (hat : EvTree.naturallyAligned 8 t = true) (hT : TG W σ data t u.st) (hM : MsgG u.prom mem)
  (hI0 : InitG mem) (hs : stepOne Arch.armv8 u tid mem = some outs) (ho : .ok o ∈ outs)

include C hat hT hM hI0 hs ho

theorem g1 (hd : data = true) (hpc : u.st.st.2 = pcS W σ 1) : Res W σ data t u mem o := by
  subst hd
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨hst, h⟩ := spec_store_p _ _ ((C.str_d rfl _ (hT.st.at C (by decide) (by decide) hpc) rfl
    (hT.st.d4 rfl _)).1 (al4_of_al8 hT.a1)) hs ho
  have hpk : o.thread.st.st.2 = pcS W σ 3 := by rw [hst]
  exact ⟨tg C r.st r.pc memC hpk (by rw [hst]; trivial) (by rw [hst]; exact hT.a1),
    .inr ⟨_, WEff.of_store h, fun hb => absurd hb (by simp)⟩⟩

theorem gLd {i : Nat} (hi : i = 3 ∨ i = 10) (hpc : u.st.st.2 = pcS W σ i) : Res W σ data t u mem o := by
  have hm : i ∈ pcsD data ∧ i + 1 ∈ pcsD data ∧ i ≠ 21 := by
    rcases hi with rfl | rfl <;> exact ⟨memC, memC, by decide⟩
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨k, hex⟩ := (C.ldar i hi _ (hT.st.at C hm.1 hm.2.2 hpc) hT.st.x0 (hT.st.d8 _)).1 hat
  obtain ⟨ts, v, hst, hrd, hnp, -, hm', hp, -⟩ := TicketLoopCert.spec_load_np _ _ hex hs ho
  have hpk : o.thread.st.st.2 = pcS W σ (i + 1) := by rw [hst]
  have hv : G (v.setWidth 64) := readG hM hI0 rfl hrd hnp
  refine ⟨tg C r.st r.pc hm.2.1 hpk ?_ (by rw [hst]; simpa using hT.a1), .inl ⟨hm', hp⟩⟩
  rw [hst]
  rcases hi with rfl | rfl <;> simpa [PcG] using hv

theorem g4 (hpc : u.st.st.2 = pcS W σ 4) (hG : PcG u.st.st.1 4) : Res W σ data t u mem o := by
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨hst, h⟩ := spec_store_p _ _ ((C.str_n _ (hT.st.at C memC (by decide) hpc) rfl (hT.st.d8 _)).1
    (EvTree.naturallyAligned8_add8 hT.a1)) hs ho
  have hpk : o.thread.st.st.2 = pcS W σ 5 := by rw [hst]
  exact ⟨tg C r.st r.pc memC hpk (by rw [hst]; trivial) (by rw [hst]; exact hT.a1),
    .inr ⟨_, WEff.of_store h, fun _ => by simpa [PcG] using hG⟩⟩

theorem gMov {i : Nat} (hi : i = 5 ∨ i = 13) (hpc : u.st.st.2 = pcS W σ i) (hG : PcG u.st.st.1 i) :
    Res W σ data t u mem o := by
  have hm : i ∈ pcsD data ∧ i + 1 ∈ pcsD data ∧ i ≠ 21 := by
    rcases hi with rfl | rfl <;> exact ⟨memC, memC, by decide⟩
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨hm', hst, hp, -⟩ := spec_done _ _ (C.mov i hi _ (hT.st.at C hm.1 hm.2.2 hpc)) hs ho
  have hpk : o.thread.st.st.2 = pcS W σ (i + 1) := by rw [hst]
  refine ⟨tg C r.st r.pc hm.2.1 hpk ?_ (by rw [hst]; simpa using hT.a1), .inl ⟨hm', hp⟩⟩
  rw [hst]
  rcases hi with rfl | rfl
  · trivial
  · simpa [PcG] using hG

theorem gCas6 (hpc : u.st.st.2 = pcS W σ 6) : Res W σ data t u mem o := by
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨k, hex⟩ := (C.casal6 _ (hT.st.at C memC (by decide) hpc) hT.st.x0 (hT.st.d8 _)).1 hat
  obtain ⟨tr, old, hst, -, -, hcase⟩ := SpinSemShape.spec_rmwo_p _ _ rfl hex hs ho
  have hpk : o.thread.st.st.2 = pcS W σ 7 := by rw [hst]
  refine ⟨tg C r.st r.pc memC hpk (by rw [hst]; trivial) (by rw [hst]; simpa using hT.a1), ?_⟩
  rcases hcase with ⟨-, hm', hp, -⟩ | ⟨new, hop, h⟩
  · exact .inl ⟨hm', hp⟩
  · refine .inr ⟨_, WEff.of_rmw h, fun _ => ?_⟩
    split at hop
    · cases hop; exact .inr (by simpa using hT.a1)
    · cases hop

theorem gCas14 (hpc : u.st.st.2 = pcS W σ 14) (hG : PcG u.st.st.1 14) : Res W σ data t u mem o := by
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨k, hex⟩ := (C.casal14 _ (hT.st.at C memC (by decide) hpc) hT.st.x0 (hT.st.d8 _)).1 hat
  obtain ⟨tr, old, hst, -, -, hcase⟩ := SpinSemShape.spec_rmwo_p _ _ rfl hex hs ho
  have hpk : o.thread.st.st.2 = pcS W σ 15 := by rw [hst]
  have hG' : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true ∧ G u.st.st.1.regs.X4.toBitVec := hG
  refine ⟨tg C r.st r.pc memC hpk (by rw [hst]; simpa [PcG] using hG'.1) (by rw [hst]; simpa using hT.a1), ?_⟩
  rcases hcase with ⟨-, hm', hp, -⟩ | ⟨new, hop, h⟩
  · exact .inl ⟨hm', hp⟩
  · refine .inr ⟨_, WEff.of_rmw h, fun _ => ?_⟩
    split at hop
    · cases hop; simpa using hG'.2
    · cases hop

theorem gCmp {i : Nat} (hi : i = 7 ∨ i = 15) (hpc : u.st.st.2 = pcS W σ i) (hG : PcG u.st.st.1 i) :
    Res W σ data t u mem o := by
  have hm : i ∈ pcsD data ∧ i + 1 ∈ pcsD data ∧ i ≠ 21 := by
    rcases hi with rfl | rfl <;> exact ⟨memC, memC, by decide⟩
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨fs, hex, -⟩ := C.cmp i hi _ (hT.st.at C hm.1 hm.2.2 hpc)
  obtain ⟨hm', hst, hp, -⟩ := spec_done _ _ hex hs ho
  have hpk : o.thread.st.st.2 = pcS W σ (i + 1) := by rw [hst]
  refine ⟨tg C r.st r.pc hm.2.1 hpk ?_ (by rw [hst]; exact hT.a1), .inl ⟨hm', hp⟩⟩
  rw [hst]
  rcases hi with rfl | rfl
  · trivial
  · simpa [PcG] using hG

theorem g8 (hpc : u.st.st.2 = pcS W σ 8) : Res W σ data t u mem o := by
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨hm, hst, hp, -⟩ := spec_done _ _ (C.bne8 _ (hT.st.at C memC (by decide) hpc)) hs ho
  by_cases hz : u.st.st.1.status.z = true
  · simp only [hz, ↓reduceIte] at hst
    exact ⟨tg C r.st r.pc (memC (i := 10)) (by rw [hst]) (by rw [hst]; trivial) (by rw [hst]; exact hT.a1), .inl ⟨hm, hp⟩⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hst
    exact ⟨tg C r.st r.pc (memC (i := 3)) (by rw [hst]) (by rw [hst]; trivial) (by rw [hst]; exact hT.a1), .inl ⟨hm, hp⟩⟩

theorem g11 (hpc : u.st.st.2 = pcS W σ 11) (hG : PcG u.st.st.1 11) : Res W σ data t u mem o := by
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨hm, hst, hp, -⟩ := spec_done _ _ (C.cbz11 _ (hT.st.at C memC (by decide) hpc)) hs ho
  by_cases hz : u.st.st.1.regs.X2.toBitVec = 0#64
  · simp only [hz, ↓reduceIte] at hst
    exact ⟨tg C r.st r.pc (memC (i := 21)) (by rw [hst]) (by rw [hst]; trivial) (by rw [hst]; exact hT.a1), .inl ⟨hm, hp⟩⟩
  · simp only [hz, ↓reduceIte] at hst
    have ha : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true := al_of_G hG hz
    exact ⟨tg C r.st r.pc (memC (i := 12)) (by rw [hst]) (by rw [hst]; exact ha) (by rw [hst]; exact hT.a1), .inl ⟨hm, hp⟩⟩

theorem g12 (hpc : u.st.st.2 = pcS W σ 12) (hG : PcG u.st.st.1 12) : Res W σ data t u mem o := by
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  have hG' : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true := hG
  have hex := (C.ldr12 _ (hT.st.at C memC (by decide) hpc) rfl (hT.st.d8 _)).1
    (EvTree.naturallyAligned8_add8 hG')
  obtain ⟨ts, v, hst, hrd, hnp, -, hm', hp, -⟩ := TicketLoopCert.spec_load_np _ _ hex hs ho
  have hpk : o.thread.st.st.2 = pcS W σ 13 := by rw [hst]
  have hv : G (v.setWidth 64) := readG hM hI0 rfl hrd hnp
  refine ⟨tg C r.st r.pc memC hpk ?_ (by rw [hst]; simpa using hT.a1), .inl ⟨hm', hp⟩⟩
  rw [hst]
  simp only [PcG]
  exact ⟨by simpa using hG', by simpa using hv⟩

theorem g16 (hpc : u.st.st.2 = pcS W σ 16) (hG : PcG u.st.st.1 16) : Res W σ data t u mem o := by
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨hm, hst, hp, -⟩ := spec_done _ _ (C.bne16 _ (hT.st.at C memC (by decide) hpc)) hs ho
  by_cases hz : u.st.st.1.status.z = true
  · simp only [hz, ↓reduceIte] at hst
    exact ⟨tg C r.st r.pc (memC (i := 17)) (by rw [hst]) (by rw [hst]; exact hG) (by rw [hst]; exact hT.a1), .inl ⟨hm, hp⟩⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hst
    exact ⟨tg C r.st r.pc (memC (i := 10)) (by rw [hst]) (by rw [hst]; trivial) (by rw [hst]; exact hT.a1), .inl ⟨hm, hp⟩⟩

theorem g17 (hpc : u.st.st.2 = pcS W σ 17) (hG : PcG u.st.st.1 17) : Res W σ data t u mem o := by
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨hm, hst, hp, -⟩ := spec_done _ _ (C.mov17 _ (hT.st.at C memC (by decide) hpc)) hs ho
  have hj : (if data then 18 else 19) ∈ pcsD data := by cases data <;> decide
  have hG' : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true := hG
  refine ⟨tg C r.st r.pc hj (by rw [hst]) ?_ (by rw [hst]; simpa using hT.a1), .inl ⟨hm, hp⟩⟩
  rw [hst]
  cases data
  · trivial
  · simpa [PcG] using hG'

theorem g18 (hd : data = true) (hpc : u.st.st.2 = pcS W σ 18) (hG : PcG u.st.st.1 18) :
    Res W σ data t u mem o := by
  have h18 : 18 ∈ pcsD data := by rw [hd]; decide
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  have hG' : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true := hG
  obtain ⟨ts, v, hst, -, -, -, hm, hp, -⟩ := TicketLoopCert.spec_load_np _ _
    ((C.ldr18 hd _ (hT.st.at C h18 (by decide) hpc) rfl (hT.st.d4 hd _)).1 (al4_of_al8 hG')) hs ho
  exact ⟨tg C r.st r.pc (memC (i := 19)) (by rw [hst]) (by rw [hst]; trivial) (by rw [hst]; simpa using hT.a1), .inl ⟨hm, hp⟩⟩

theorem g19 (hpc : u.st.st.2 = pcS W σ 19) : Res W σ data t u mem o := by
  have r := thread_step (N := 0) C hT.st hs ho hT.pcOK
  obtain ⟨hm, hst, hp, -⟩ := spec_done _ _ (C.b19 _ (hT.st.at C memC (by decide) hpc)) hs ho
  exact ⟨tg C r.st r.pc (memC (i := 21)) (by rw [hst]) (by rw [hst]; trivial) (by rw [hst]; exact hT.a1), .inl ⟨hm, hp⟩⟩

/-- **One instruction step keeps the pointer facts, and its write (if any)
is `MGood`.** -/
theorem stepG : Res W σ data t u mem o := by
  obtain ⟨i, hi, hpc, -, hG⟩ := hT.pc
  have hd1 : i = 1 → data = true := fun h => by
    subst h; cases data
    · exact absurd hi (by decide)
    · rfl
  have hd18 : i = 18 → data = true := fun h => by
    subst h; cases data
    · exact absurd hi (by decide)
    · rfl
  have hi' : i = 1 ∨ i = 18 ∨ i ∈ cPcs := by
    unfold pcsD at hi
    rcases List.mem_append.mp hi with h | h
    · split at h <;> simp_all
    · exact .inr (.inr h)
  rcases hi' with rfl | rfl | hi'
  · exact g1 C hat hT hM hI0 hs ho (hd1 rfl) hpc
  · exact g18 C hat hT hM hI0 hs ho (hd18 rfl) hpc hG
  simp only [cPcs, List.mem_cons, List.not_mem_nil, or_false] at hi'
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gLd C hat hT hM hI0 hs ho (.inl rfl) hpc
  · exact g4 C hat hT hM hI0 hs ho hpc hG
  · exact gMov C hat hT hM hI0 hs ho (.inl rfl) hpc hG
  · exact gCas6 C hat hT hM hI0 hs ho hpc
  · exact gCmp C hat hT hM hI0 hs ho (.inl rfl) hpc hG
  · exact g8 C hat hT hM hI0 hs ho hpc
  · exact gLd C hat hT hM hI0 hs ho (.inr rfl) hpc
  · exact g11 C hat hT hM hI0 hs ho hpc hG
  · exact g12 C hat hT hM hI0 hs ho hpc hG
  · exact gMov C hat hT hM hI0 hs ho (.inr rfl) hpc hG
  · exact gCas14 C hat hT hM hI0 hs ho hpc hG
  · exact gCmp C hat hT hM hI0 hs ho (.inr rfl) hpc hG
  · exact g16 C hat hT hM hI0 hs ho hpc hG
  · exact g17 C hat hT hM hI0 hs ho hpc hG
  · exact g19 C hat hT hM hI0 hs ho hpc
  · rw [stepOne_end hT.st hpc] at hs; cases hs

end Steps

/-! ## No faulting tree -/

section NoFault

variable {W : Program} {σ : Nat → Nat} {data : Bool} (C : Cells W σ data) {t : BitVec 64}

/-- At the end address the worker has no instruction. -/
theorem exec_end {s : isa.State} (h : Static W σ data t s) (hpc : s.st.2 = pcS W σ 21) : isa.exec s = none := by
  show AArch64.exec s = none
  unfold AArch64.exec
  rw [hpc, h.endPc]
  simp

include C in
/-- **With the pointer facts and `top` 8-aligned, the next instruction's tree
has no fault leaf.** -/
theorem noFault (hat : EvTree.naturallyAligned 8 t = true) {s : isa.State} (hT : TG W σ data t s) :
    ∀ tree, isa.exec s = some tree → tree.NoFault := by
  intro tree htr
  obtain ⟨i, hi, hpc, -, hG⟩ := hT.pc
  have hS := hT.st
  have hi' : i = 1 ∨ i = 18 ∨ i ∈ cPcs := by
    unfold pcsD at hi
    rcases List.mem_append.mp hi with h | h
    · split at h <;> simp_all
    · exact .inr (.inr h)
  have hd : (i = 1 ∨ i = 18) → data = true := fun h => by
    cases data
    · rcases h with rfl | rfl <;> exact absurd hi (by decide)
    · rfl
  rcases hi' with rfl | rfl | hi'
  · have hd := hd (.inl rfl); subst hd
    rw [(C.str_d rfl _ (hS.at C (by decide) (by decide) hpc) rfl (hS.d4 rfl _)).1 (al4_of_al8 hT.a1)] at htr
    cases htr; exact fun _ => trivial
  · have hd := hd (.inr rfl); subst hd
    have hG' : EvTree.naturallyAligned 8 s.st.1.regs.X2.toBitVec = true := hG
    rw [(C.ldr18 rfl _ (hS.at C (by decide) (by decide) hpc) rfl (hS.d4 rfl _)).1 (al4_of_al8 hG')] at htr
    cases htr; exact fun _ => trivial
  simp only [cPcs, List.mem_cons, List.not_mem_nil, or_false] at hi'
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hex⟩ := (C.ldar 3 (.inl rfl) _ (hS.at C memC (by decide) hpc) hS.x0 (hS.d8 _)).1 hat
    rw [hex] at htr; cases htr; exact fun _ => trivial
  · rw [(C.str_n _ (hS.at C memC (by decide) hpc) rfl (hS.d8 _)).1 (EvTree.naturallyAligned8_add8 hT.a1)] at htr
    cases htr; exact fun _ => trivial
  · rw [C.mov 5 (.inl rfl) _ (hS.at C memC (by decide) hpc)] at htr; cases htr; trivial
  · obtain ⟨k, hex⟩ := (C.casal6 _ (hS.at C memC (by decide) hpc) hS.x0 (hS.d8 _)).1 hat
    rw [hex] at htr; cases htr; exact fun _ => trivial
  · obtain ⟨fs, hex, -⟩ := C.cmp 7 (.inl rfl) _ (hS.at C memC (by decide) hpc)
    rw [hex] at htr; cases htr; trivial
  · rw [C.bne8 _ (hS.at C memC (by decide) hpc)] at htr; cases htr; trivial
  · obtain ⟨k, hex⟩ := (C.ldar 10 (.inr rfl) _ (hS.at C memC (by decide) hpc) hS.x0 (hS.d8 _)).1 hat
    rw [hex] at htr; cases htr; exact fun _ => trivial
  · rw [C.cbz11 _ (hS.at C memC (by decide) hpc)] at htr; cases htr; trivial
  · have hG' : EvTree.naturallyAligned 8 s.st.1.regs.X2.toBitVec = true := hG
    rw [(C.ldr12 _ (hS.at C memC (by decide) hpc) rfl (hS.d8 _)).1 (EvTree.naturallyAligned8_add8 hG')] at htr
    cases htr; exact fun _ => trivial
  · rw [C.mov 13 (.inr rfl) _ (hS.at C memC (by decide) hpc)] at htr; cases htr; trivial
  · obtain ⟨k, hex⟩ := (C.casal14 _ (hS.at C memC (by decide) hpc) hS.x0 (hS.d8 _)).1 hat
    rw [hex] at htr; cases htr; exact fun _ => trivial
  · obtain ⟨fs, hex, -⟩ := C.cmp 15 (.inr rfl) _ (hS.at C memC (by decide) hpc)
    rw [hex] at htr; cases htr; trivial
  · rw [C.bne16 _ (hS.at C memC (by decide) hpc)] at htr; cases htr; trivial
  · rw [C.mov17 _ (hS.at C memC (by decide) hpc)] at htr; cases htr; trivial
  · rw [C.b19 _ (hS.at C memC (by decide) hpc)] at htr; cases htr; trivial
  · rw [exec_end hS hpc] at htr; cases htr

end NoFault

/-! ## The global invariant -/

section Global

variable {W : Program} {σ : Nat → Nat} {data : Bool} (C : Cells W σ data) {t : BitVec 64}
  (hat : EvTree.naturallyAligned 8 t = true)

/-- **The fault-freedom invariant**: every message and every 8-byte initial
value is a pointer, and every thread has the pointer facts. -/
structure GI (W : Program) (σ : Nat → Nat) (data : Bool) (t : BitVec 64) (c : Config isa) : Prop where
  msg : MsgG [] c.mem
  init : InitG c.mem
  thr : ∀ (i : Nat) (u : Thread isa), c.threads[i]? = some u → TG W σ data t u.st

include C hat in
/-- The solo-run step facts (memory outside the promise set). -/
theorem soloStep {tid : Nat} {u : Thread isa} {mem : Memory} {outs : List (Except String (Outcome isa))}
    {o : Outcome isa} (h : TG W σ data t u.st ∧ MsgG u.prom mem ∧ InitG mem)
    (hs : stepOne Arch.armv8 u tid mem = some outs) (ho : .ok o ∈ outs) :
    (TG W σ data t o.thread.st ∧ MsgG o.thread.prom o.mem ∧ InitG o.mem) ∧
      ((o.mem = mem ∧ o.thread.prom = u.prom) ∨ ∃ w, WEff mem o.mem u.prom o.thread.prom w ∧ MGood w) := by
  obtain ⟨hT', he⟩ := stepG C hat h.1 h.2.1 h.2.2 hs ho
  refine ⟨⟨hT', ?_, initG_prefix h.2.2 (stepOne_dord _ hs ho).2.2.1⟩, he⟩
  rcases he with ⟨hm, hp⟩ | ⟨w, hw, hq⟩
  · rw [hm, hp]; exact h.2.1
  · exact msgG_weff h.2.1 hw hq

include C hat in
/-- **A semantic step keeps the fault-freedom invariant.** -/
theorem GI.step {fuel tid : Nat} {c c' : Config isa} (h : GI W σ data t c) (hst : StepSem Arch.armv8 fuel tid c c') :
    GI W σ data t c' := by
  rcases hst with ⟨u, outs, o, ht, hs, ho, -, rfl⟩ | ⟨u, w, ht, -, hc, rfl⟩
  · obtain ⟨hT', he⟩ := stepG C hat (h.thr tid u ht) (msgG_of_nil h.msg) h.init hs ho
    refine ⟨?_, initG_prefix h.init (stepOne_dord _ hs ho).2.2.1, fun i v hv => ?_⟩
    · rcases he with ⟨hm, -⟩ | ⟨w, hw, hq⟩
      · show MsgG [] o.mem; rw [hm]; exact h.msg
      · exact msgNil_weff h.msg hw hq
    · rcases SpinStep.wt_get ht hv with ⟨-, rfl⟩ | ⟨-, hv⟩
      · exact hT'
      · exact h.thr i v hv
  · have hlast : (c.mem.append w).2 = c.mem.last + 1 := rfl
    have hSI : TG W σ data t (promThread u c.mem w).st ∧ MsgG (promThread u c.mem w).prom (c.mem.append w).1 ∧
        InitG (c.mem.append w).1 := by
      refine ⟨h.thr tid u ht, fun ts w' hg hn => ?_, initG_prefix h.init (Memory.Prefix.append _ _)⟩
      rcases Memory.get?_append_eq_some _ _ hg with ⟨-, hg'⟩ | ⟨rfl, -⟩
      · exact h.msg ts w' hg' (by simp)
      · exact absurd (List.mem_append_right _ (List.mem_singleton.mpr hlast.symm)) hn
    have hw : MGood w := by
      obtain ⟨t', mem', hr, hp⟩ := hc
      exact promGood_of_runM (fun v m => TG W σ data t v.st ∧ MsgG v.prom m ∧ InitG m) MGood
        (fun h hs ho => soloStep C hat h hs ho) hr hp hSI _
        (List.mem_append_right _ (List.mem_singleton.mpr hlast)) w (Memory.get?_append_last _ _)
    refine ⟨msgNil_weff (p := []) (p' := []) h.msg (.inl ⟨rfl, by simp⟩) hw, hSI.2.2, fun i v hv => ?_⟩
    rcases SpinStep.wt_get ht hv with ⟨-, rfl⟩ | ⟨-, hv⟩
    · exact hSI.1
    · exact h.thr i v hv

end Global

/-! ## Termination and fault freedom -/

/-- **Termination and fault freedom of `treiber2`-shaped workers on the
semantic machine, under every schedule** (no fairness): `term_sem_genP` at
its hypotheses plus `top` 8-aligned, each worker's node 8-aligned and every
8-byte initial value null or 8-aligned. At every fuel, one bound `K` on every
semantic trace, and no reachable configuration has a faulting step. -/
theorem term_faultFree_genP {W : Program} {σ : Nat → Nat} {data : Bool} (C : Cells W σ data) {fuel : Nat}
    (t : BitVec 64) (hat : EvTree.naturallyAligned 8 t = true) {states : List isa.State}
    {initMem : List (Loc × Val)} (hI : ∀ p ∈ initMem, p.1.bytes = 8 → G (p.2.setWidth 64))
    (hs : ∀ s ∈ states, Static W σ data t s ∧ s.st.2 = pcS W σ (startPos data) ∧
      EvTree.naturallyAligned 8 s.st.1.regs.X1.toBitVec = true) :
    TermBoundSem Arch.armv8 fuel (Config.init states initMem : Config isa) ∧
      Config.FaultFreeSem Arch.armv8 fuel (Config.init states initMem : Config isa) := by
  refine ⟨term_sem_genP C t fun s hm => ⟨(hs s hm).1, (hs s hm).2.1⟩, fun c hc tid m => ?_⟩
  have h0 : GI W σ data t (Config.init states initMem : Config isa) := by
    refine ⟨fun ts w hg _ => by simp [Config.init, Memory.get?] at hg, initG_of_list hI, fun i u hu => ?_⟩
    simp only [Config.init, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hu
    obtain ⟨s, hm, rfl⟩ := hu
    obtain ⟨hS, hpc, ha⟩ := hs s (List.mem_of_getElem? hm)
    exact ⟨hS, ⟨_, by cases data <;> decide, hpc, by cases data <;> trivial, by cases data <;> trivial⟩, ha⟩
  have hg := NoStuck.reachableSem_inv (GI W σ data t) (fun _ _ _ h hst => h.step C hat hst) hc h0
  cases hu : c.threads[tid]? with
  | none => rintro ⟨outs, hso, -⟩; simp [stepThread, hu] at hso
  | some u =>
    exact Config.not_faultStep_of_noFaultRun _ hu
      (fun tree htr => (noFault C hat (hg.thr tid u hu) tree htr).run _ _ _ _) m

end Kraken.Promising.Live.TermTreiber2P
