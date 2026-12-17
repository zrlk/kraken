/-
**No fault is reachable for `treiber_pp.kl` (AArch64) on the semantic
machine** (`Config.FaultFreeSem`), from the whole-image start without
declarations.

The cells of `LiveTreiberPpA64Trees.lean` fault on a misaligned access
(rule H). The pusher's addresses are `top`, its node's data word `n` and link
word `n + 8`; the popper's are `top` and, through `X2` (a value loaded from
`top`), the popped node's link `X2 + 8` and data word `X2`. Fault freedom
needs a value invariant (`LiveTreiberPtrG.lean`):

- every message to an 8-byte location carries a null or 8-aligned value
  (`MGood`), and so does every 8-byte initial value (`InitG`);
- per thread (`TG`): `Static` and `PcOK` (`LiveTreiberPpA64Inv.lean`) and the
  pointer facts `PcG` (`X2` a pointer after a load of `top`, 8-aligned once
  `CBZ` has seen it nonzero; `X4` a pointer after the link load);
- promises: a promised message is a future write of the promising thread's
  own solo run (`promGood_of_runM`), and every write is `MGood`.

With `top` and `n` 8-aligned every cell's rule-H check passes (`noFault`).
-/
import Kraken.Promising.LiveTreiberPpA64Inv
import Kraken.Promising.LiveTreiberPtrG
import Kraken.Promising.SLR.ChainK.FaultFree
import Kraken.Promising.SLR.Sim.NoFault
import Kraken.Promising.SLR.EnvG.NoFaultDCommon
import Kraken.Promising.LiveNoStuck

namespace Kraken.Promising.Live.TreiberPpA64

set_option linter.unusedSectionVars false

open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Live Kraken.Promising.Live.Sem
open Kraken.Promising.Live.Term Kraken.Promising.Live.Bridge
open Kraken.Promising.Live.TreiberPtrG
open Kraken.Promising.SLR.EnvG.Treiber (treiberImageA)
open Kraken.Promising.SLR.A64Trees (goto)
open Kraken.Promising.Live.TicketStep (spec_done spec_load)
open Kraken.Promising.Live.SemShape (spec_store_p)

/-- A private memory missing a 4-byte word misses the 8-byte word there. -/
theorem loadInt8_none_of_4 {w} {m : Mem w} {a : BitVec w} (h : Mem.loadInt m a 4 = none) :
    Mem.loadInt m a 8 = none := by
  unfold Mem.loadInt Mem.loadBytes List.allSome at h ⊢
  rw [show List.range 8 = List.range 4 ++ [4, 5, 6, 7] from rfl, List.map_append, List.mapM_append]
  simp only [Option.map_eq_none_iff] at h ⊢
  rw [h]; rfl

theorem al4_of_al8' {a : BitVec 64} (h : EvTree.naturallyAligned 8 a = true) :
    EvTree.naturallyAligned 4 a = true := by
  simp only [EvTree.naturallyAligned, beq_iff_eq] at h ⊢
  omega

/-- The pointer facts at each position: `X2` (loaded from `top`) a pointer
where it is stored (`4`) or tested (`14`), 8-aligned after a nonzero test
(`15`–`21`); `X4` (loaded from a link) a pointer until its `CASAL` (`16`,
`17`). -/
def PcG (s : MachineData) : Nat → Prop
  | 4 => G s.regs.X2.toBitVec
  | 14 => G s.regs.X2.toBitVec
  | 15 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true
  | 16 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true ∧ G s.regs.X4.toBitVec
  | 17 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true ∧ G s.regs.X4.toBitVec
  | 18 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true
  | 19 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true
  | 20 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true
  | 21 => EvTree.naturallyAligned 8 s.regs.X2.toBitVec = true
  | _ => True

variable [layout : _root_.Layout] [hv : Executable.ValidLayout (layout treiberImageA)]

set_option hygiene false in
local notation "pcT" => (layout treiberImageA).addrOf

/-- **The per-thread state facts for fault freedom** (role `r`, no
declarations). -/
structure TG (t n : BitVec 64) (r : Nat) (s : isa.State) : Prop where
  st : Static {} t n r s
  pc : PcOK r s
  g : ∀ i ∈ tPcs, s.st.2 = pcT i → PcG s.st.1 i

/-- The result of one step for fault freedom: the facts kept, and no write
or one `MGood` write. -/
def Res (t n : BitVec 64) (r : Nat) (u : Thread isa) (mem : Memory) (o : Outcome isa) : Prop :=
  TG t n r o.thread.st ∧
    ((o.mem = mem ∧ o.thread.prom = u.prom) ∨ ∃ w, WEff mem o.mem u.prom o.thread.prom w ∧ MGood w)

theorem sw64 (x : BitVec 64) : (BitVec.setWidth 128 x).setWidth 64 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

section Steps

variable {t n : BitVec 64} (hat : EvTree.naturallyAligned 8 t = true) (hn8 : EvTree.naturallyAligned 8 n = true)
  (htn : t ≠ n + 8#64) {r : Nat} {u : Thread isa} {tid : Nat} {mem : Memory}
  {outs : List (Except String (Outcome isa))} {o : Outcome isa}
  (hT : TG t n r u.st) (hM : MsgG u.prom mem) (hI0 : InitG mem)
  (hs : stepOne Arch.armv8 u tid mem = some outs) (ho : .ok o ∈ outs)

include hat hn8 htn hT hM hI0 hs ho

/-- **One instruction step keeps the pointer facts, and its write (if any)
is `MGood`.** -/
theorem stepG : Res t n r u mem o := by
  have hE0 := fun a k => Decls.agreesAt_empty a k
  have q := thread_step (hE0 _ _) (hE0 _ _) (hE0 _ _) htn hT.st hs ho hT.pc
  have hE : ∀ a k, u.st.decls.AgreesAt a k := fun a k => by rw [hT.st.decls]; exact hE0 a k
  obtain ⟨i, hi, hpc, -⟩ := hT.pc
  have hpu : pos u = i := by rw [pos, hpc, posOf_pcT (mem_tPcs hi)]
  have hG : PcG u.st.st.1 i := hT.g i (mem_tPcs hi) hpc
  have hnx : pos o.thread = nextP i u.st.st.1 := by rw [q.nx, hpu]
  have hTo : PcG o.thread.st.st.1 (nextP i u.st.st.1) → TG t n r o.thread.st := fun h =>
    ⟨q.st, q.pc, fun j hj hpj => by
      have hpo : pos o.thread = j := by rw [pos, hpj, posOf_pcT hj]
      rw [← hpo, hnx]; exact h⟩
  have hx2 : i ≠ 3 → i ≠ 13 → o.thread.st.st.1.regs.X2 = u.st.st.1.regs.X2 :=
    fun a b => q.x2 (hpu ▸ a) (hpu ▸ b)
  have hS := hT.st
  have e1 : r ≠ 0 → endP r = 24 := fun h => by simp [endP, h]
  have hil : i ∈ [1, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24] := mem_tPcs hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hil
  rcases hil with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · -- 1: `STR W9,[X1]`
    obtain rfl := role0 hi (by decide)
    have hA := hS.at hi (by decide) hpc
    obtain ⟨-, h⟩ := spec_store_p _ _ (exec_str1 _ hA (hE _ _) (hS.x1 rfl) (hS.dd rfl)
      (al4_of_al8' hn8)) hs ho
    exact ⟨hTo (by simp [nextP, PcG]), .inr ⟨_, WEff.of_store h, fun hb => absurd hb (by simp)⟩⟩
  · -- 3: `LDAR X2,[X0]`
    obtain rfl := role0 hi (by decide)
    have hA := hS.at hi (by decide) hpc
    obtain ⟨k, hex⟩ := exec_ldar 3 (.inl rfl) _ hA (hE _ _) hS.x0 hS.dt hat
    obtain ⟨ts, v, hst, hrd, hnp, -, hm, hp, -⟩ := TicketLoopCert.spec_load_np _ _ hex hs ho
    have hv : G (v.setWidth 64) := readG hM hI0 rfl hrd hnp
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hst]; simpa using hv
  · -- 4: `STR X2,[X1,#8]`
    obtain rfl := role0 hi (by decide)
    have hA := hS.at hi (by decide) hpc
    have hG4 : G u.st.st.1.regs.X2.toBitVec := hG
    obtain ⟨-, h⟩ := spec_store_p _ _ (exec_str4 _ hA (hE _ _) (hS.x1 rfl) (hS.dn rfl)
      (EvTree.naturallyAligned8_add8 hn8)) hs ho
    refine ⟨hTo (by simp [nextP, PcG]), .inr ⟨_, WEff.of_store h, fun _ => ?_⟩⟩
    show G ((BitVec.setWidth 128 u.st.st.1.regs.X2.toBitVec).setWidth 64)
    rw [sw64]; exact hG4
  · -- 5: `MOV X3,X2`
    obtain rfl := role0 hi (by decide)
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ (exec_mov 5 (.inl rfl) _ (hS.at hi (by decide) hpc)) hs ho
    exact ⟨hTo (by simp [nextP, PcG]), .inl ⟨hm, hp⟩⟩
  · -- 6: `CASAL X3,X1,[X0]`
    obtain rfl := role0 hi (by decide)
    obtain ⟨k, hex⟩ := exec_casal 6 (.inl rfl) _ (hS.at hi (by decide) hpc) (hE _ _) hS.x0 hS.dt hat
    simp only [↓reduceIte] at hex
    obtain ⟨tr, old, -, -, -, hcase⟩ := SpinSemShape.spec_rmwo_p _ _ rfl hex hs ho
    rcases hcase with ⟨-, hm, hp, -⟩ | ⟨new, hop, h⟩
    · exact ⟨hTo (by simp [nextP, PcG]), .inl ⟨hm, hp⟩⟩
    · refine ⟨hTo (by simp [nextP, PcG]), .inr ⟨_, WEff.of_rmw h, fun _ => ?_⟩⟩
      have hnew : new = BitVec.setWidth 128 u.st.st.1.regs.X1.toBitVec := by
        split at hop
        · exact (Option.some.inj hop).symm
        · cases hop
      show G (new.setWidth 64)
      rw [hnew, sw64, hS.x1 rfl]
      exact .inr hn8
  · -- 7: `CMP X3,X2`
    obtain rfl := role0 hi (by decide)
    obtain ⟨fs, hex, -⟩ := exec_cmp 7 (.inl rfl) _ (hS.at hi (by decide) hpc)
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ hex hs ho
    exact ⟨hTo (by simp [nextP, PcG]), .inl ⟨hm, hp⟩⟩
  · -- 8: `B.NE push`
    obtain rfl := role0 hi (by decide)
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ (exec_bne8 _ (hS.at hi (by decide) hpc)) hs ho
    exact ⟨hTo (by simp only [nextP]; split <;> simp [PcG]), .inl ⟨hm, hp⟩⟩
  · -- 9: `B pdone`
    obtain rfl := role0 hi (by decide)
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ (exec_b9 _ (hS.at hi (by decide) hpc)) hs ho
    exact ⟨hTo (by simp [nextP, PcG]), .inl ⟨hm, hp⟩⟩
  · -- 11: the pusher's end
    obtain rfl := role0 hi (by decide)
    rw [stepOne_end' hS (by rw [hpc]; simp [endP])] at hs; cases hs
  · -- 13: `LDAR X2,[X0]`
    have r1 := role1 hi (by decide)
    have hA := hS.at hi (by rw [e1 r1]; decide) hpc
    obtain ⟨k, hex⟩ := exec_ldar 13 (.inr rfl) _ hA (hE _ _) hS.x0 hS.dt hat
    obtain ⟨ts, v, hst, hrd, hnp, -, hm, hp, -⟩ := TicketLoopCert.spec_load_np _ _ hex hs ho
    have hv : G (v.setWidth 64) := readG hM hI0 rfl hrd hnp
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hst]; simpa using hv
  · -- 14: `CBZ X2,popper`
    have r1 := role1 hi (by decide)
    have hG14 : G u.st.st.1.regs.X2.toBitVec := hG
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ (exec_cbz14 _ (hS.at hi (by rw [e1 r1]; decide) hpc)) hs ho
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP]
    split
    · simp [PcG]
    · rename_i hz
      simp only [PcG]
      rw [hx2 (by decide) (by decide)]
      exact al_of_G hG14 hz
  · -- 15: `LDR X4,[X2,#8]`
    have r1 := role1 hi (by decide)
    have hG15 : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true := hG
    have hex := exec_ldr15n _ (hS.at hi (by rw [e1 r1]; decide) hpc) (loadInt8_none_of_4 (hS.d4 r1 _))
    have h8 : EvTree.naturallyAligned 8 (u.st.st.1.regs.X2.toBitVec + 8) = true := EvTree.naturallyAligned8_add8 hG15
    rw [hS.decls] at hex
    simp only [EvTree.accessChecked, h8, ↓reduceIte, EvTree.access_empty] at hex
    obtain ⟨ts, v, hst, hrd, hnp, -, hm, hp, -⟩ := TicketLoopCert.spec_load_np _ _ hex hs ho
    have hv : G (v.setWidth 64) := readG hM hI0 rfl hrd hnp
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hst]
    exact ⟨by simpa using hG15, by simpa using hv⟩
  · -- 16: `MOV X3,X2`
    have r1 := role1 hi (by decide)
    have hG16 : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true ∧ G u.st.st.1.regs.X4.toBitVec := hG
    obtain ⟨hm, hst, hp, -⟩ := spec_done _ _ (exec_mov 16 (.inr rfl) _ (hS.at hi (by rw [e1 r1]; decide) hpc)) hs ho
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hst]
    exact ⟨by simpa using hG16.1, by simpa using hG16.2⟩
  · -- 17: `CASAL X3,X4,[X0]`
    have r1 := role1 hi (by decide)
    have hG17 : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true ∧ G u.st.st.1.regs.X4.toBitVec := hG
    obtain ⟨k, hex⟩ := exec_casal 17 (.inr rfl) _ (hS.at hi (by rw [e1 r1]; decide) hpc) (hE _ _) hS.x0 hS.dt hat
    simp only [show (17 : Nat) ≠ 6 by decide, ↓reduceIte] at hex
    obtain ⟨tr, old, -, -, -, hcase⟩ := SpinSemShape.spec_rmwo_p _ _ rfl hex hs ho
    have hP : PcG o.thread.st.st.1 (nextP 17 u.st.st.1) := by
      simp only [nextP, PcG]; rw [hx2 (by decide) (by decide)]; exact hG17.1
    rcases hcase with ⟨-, hm, hp, -⟩ | ⟨new, hop, h⟩
    · exact ⟨hTo hP, .inl ⟨hm, hp⟩⟩
    · refine ⟨hTo hP, .inr ⟨_, WEff.of_rmw h, fun _ => ?_⟩⟩
      have hnew : new = BitVec.setWidth 128 u.st.st.1.regs.X4.toBitVec := by
        split at hop
        · exact (Option.some.inj hop).symm
        · cases hop
      show G (new.setWidth 64)
      rw [hnew, sw64]
      exact hG17.2
  · -- 18: `CMP X3,X2`
    have r1 := role1 hi (by decide)
    have hG18 : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true := hG
    obtain ⟨fs, hex, -⟩ := exec_cmp 18 (.inr rfl) _ (hS.at hi (by rw [e1 r1]; decide) hpc)
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ hex hs ho
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hx2 (by decide) (by decide)]; exact hG18
  · -- 19: `B.NE popper`
    have r1 := role1 hi (by decide)
    have hG19 : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true := hG
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ (exec_bne19 _ (hS.at hi (by rw [e1 r1]; decide) hpc)) hs ho
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP]
    split
    · simp only [PcG]; rw [hx2 (by decide) (by decide)]; exact hG19
    · simp [PcG]
  · -- 20: `MOV X10,X2`
    have r1 := role1 hi (by decide)
    have hG20 : EvTree.naturallyAligned 8 u.st.st.1.regs.X2.toBitVec = true := hG
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ (exec_mov20 _ (hS.at hi (by rw [e1 r1]; decide) hpc)) hs ho
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hx2 (by decide) (by decide)]; exact hG20
  · -- 21: `LDR W11,[X2]`
    have r1 := role1 hi (by decide)
    obtain ⟨l, hex⟩ := accessC_ok hs ho (exec_ldr21 _ (hS.at hi (by rw [e1 r1]; decide) hpc) (hS.d4 r1 _))
    obtain ⟨ts, v, -, -, -, hm, hp, -⟩ := spec_load _ _ hex hs ho
    exact ⟨hTo (by simp [nextP, PcG]), .inl ⟨hm, hp⟩⟩
  · -- 22: `B qdone`
    have r1 := role1 hi (by decide)
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ (exec_b22 _ (hS.at hi (by rw [e1 r1]; decide) hpc)) hs ho
    exact ⟨hTo (by simp [nextP, PcG]), .inl ⟨hm, hp⟩⟩
  · -- 24: the popper's end
    have r1 := role1 hi (by decide)
    rw [stepOne_end' hS (by rw [hpc, e1 r1])] at hs; cases hs

end Steps

/-! ## No faulting tree -/

/-- **With the pointer facts and `top`, `n` 8-aligned, a thread's next
instruction has no fault leaf.** -/
theorem noFault {t n : BitVec 64} (hat : EvTree.naturallyAligned 8 t = true)
    (hn8 : EvTree.naturallyAligned 8 n = true) {r : Nat} {s : isa.State} (hT : TG t n r s) :
    ∀ tree, isa.exec s = some tree → tree.NoFault := by
  intro tree htr
  have hE : ∀ a k, s.decls.AgreesAt a k := fun a k => by rw [hT.st.decls]; exact Decls.agreesAt_empty a k
  obtain ⟨i, hi, hpc, -⟩ := hT.pc
  have hG : PcG s.st.1 i := hT.g i (mem_tPcs hi) hpc
  have hS := hT.st
  have e1 : r ≠ 0 → endP r = 24 := fun h => by simp [endP, h]
  have hil : i ∈ [1, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24] := mem_tPcs hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hil
  rcases hil with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · obtain rfl := role0 hi (by decide)
    rw [exec_str1 _ (hS.at hi (by decide) hpc) (hE _ _) (hS.x1 rfl) (hS.dd rfl) (al4_of_al8' hn8)] at htr
    cases htr; exact fun _ => trivial
  · obtain rfl := role0 hi (by decide)
    obtain ⟨k, he⟩ := exec_ldar 3 (.inl rfl) _ (hS.at hi (by decide) hpc) (hE _ _) hS.x0 hS.dt hat
    rw [he] at htr; cases htr; exact fun _ => trivial
  · obtain rfl := role0 hi (by decide)
    rw [exec_str4 _ (hS.at hi (by decide) hpc) (hE _ _) (hS.x1 rfl) (hS.dn rfl)
      (EvTree.naturallyAligned8_add8 hn8)] at htr
    cases htr; exact fun _ => trivial
  · obtain rfl := role0 hi (by decide)
    rw [exec_mov 5 (.inl rfl) _ (hS.at hi (by decide) hpc)] at htr; cases htr; trivial
  · obtain rfl := role0 hi (by decide)
    obtain ⟨k, he⟩ := exec_casal 6 (.inl rfl) _ (hS.at hi (by decide) hpc) (hE _ _) hS.x0 hS.dt hat
    rw [he] at htr; cases htr; exact fun _ => trivial
  · obtain rfl := role0 hi (by decide)
    obtain ⟨fs, he, -⟩ := exec_cmp 7 (.inl rfl) _ (hS.at hi (by decide) hpc)
    rw [he] at htr; cases htr; trivial
  · obtain rfl := role0 hi (by decide)
    rw [exec_bne8 _ (hS.at hi (by decide) hpc)] at htr; cases htr; trivial
  · obtain rfl := role0 hi (by decide)
    rw [exec_b9 _ (hS.at hi (by decide) hpc)] at htr; cases htr; trivial
  · obtain rfl := role0 hi (by decide)
    rw [exec_end hS (by rw [hpc]; simp [endP])] at htr; cases htr
  · have r1 := role1 hi (by decide)
    obtain ⟨k, he⟩ := exec_ldar 13 (.inr rfl) _ (hS.at hi (by rw [e1 r1]; decide) hpc) (hE _ _) hS.x0 hS.dt hat
    rw [he] at htr; cases htr; exact fun _ => trivial
  · have r1 := role1 hi (by decide)
    rw [exec_cbz14 _ (hS.at hi (by rw [e1 r1]; decide) hpc)] at htr; cases htr; trivial
  · have r1 := role1 hi (by decide)
    have hG15 : EvTree.naturallyAligned 8 s.st.1.regs.X2.toBitVec = true := hG
    rcases exec_ldr15 _ (hS.at hi (by rw [e1 r1]; decide) hpc) with ⟨v4, he⟩ | he
    · rw [he] at htr; cases htr; trivial
    · have h8 : EvTree.naturallyAligned 8 (s.st.1.regs.X2.toBitVec + 8) = true := EvTree.naturallyAligned8_add8 hG15
      rw [he, hS.decls] at htr
      simp only [EvTree.accessChecked, h8, ↓reduceIte, EvTree.access_empty] at htr
      cases htr; exact fun _ => trivial
  · have r1 := role1 hi (by decide)
    rw [exec_mov 16 (.inr rfl) _ (hS.at hi (by rw [e1 r1]; decide) hpc)] at htr; cases htr; trivial
  · have r1 := role1 hi (by decide)
    obtain ⟨k, he⟩ := exec_casal 17 (.inr rfl) _ (hS.at hi (by rw [e1 r1]; decide) hpc) (hE _ _) hS.x0 hS.dt hat
    rw [he] at htr; cases htr; exact fun _ => trivial
  · have r1 := role1 hi (by decide)
    obtain ⟨fs, he, -⟩ := exec_cmp 18 (.inr rfl) _ (hS.at hi (by rw [e1 r1]; decide) hpc)
    rw [he] at htr; cases htr; trivial
  · have r1 := role1 hi (by decide)
    rw [exec_bne19 _ (hS.at hi (by rw [e1 r1]; decide) hpc)] at htr; cases htr; trivial
  · have r1 := role1 hi (by decide)
    rw [exec_mov20 _ (hS.at hi (by rw [e1 r1]; decide) hpc)] at htr; cases htr; trivial
  · have r1 := role1 hi (by decide)
    have hG21 : EvTree.naturallyAligned 8 s.st.1.regs.X2.toBitVec = true := hG
    have h4 := al4_of_al8' hG21
    rw [exec_ldr21 _ (hS.at hi (by rw [e1 r1]; decide) hpc) (hS.d4 r1 _), hS.decls] at htr
    simp only [EvTree.accessChecked, h4, ↓reduceIte, EvTree.access_empty] at htr
    cases htr; exact fun _ => trivial
  · have r1 := role1 hi (by decide)
    rw [exec_b22 _ (hS.at hi (by rw [e1 r1]; decide) hpc)] at htr; cases htr; trivial
  · have r1 := role1 hi (by decide)
    rw [exec_end hS (by rw [hpc, e1 r1])] at htr; cases htr

/-! ## The global invariant -/

section Global

variable {t n : BitVec 64}

/-- **The fault-freedom invariant of a configuration**: every message is
`MGood`, every 8-byte initial value a pointer, thread `i` is `TG` in role `i`. -/
structure GI (t n : BitVec 64) (c : Config isa) : Prop where
  msg : MsgG [] c.mem
  init : InitG c.mem
  thr : ∀ (i : Nat) (u : Thread isa), c.threads[i]? = some u → TG t n i u.st

/-- The solo-run step facts (memory outside the promise set). -/
theorem soloStep (hat : EvTree.naturallyAligned 8 t = true) (hn8 : EvTree.naturallyAligned 8 n = true)
    (htn : t ≠ n + 8#64) {r tid : Nat} {u : Thread isa} {mem : Memory}
    {outs : List (Except String (Outcome isa))} {o : Outcome isa}
    (h : TG t n r u.st ∧ MsgG u.prom mem ∧ InitG mem)
    (hs : stepOne Arch.armv8 u tid mem = some outs) (ho : .ok o ∈ outs) :
    (TG t n r o.thread.st ∧ MsgG o.thread.prom o.mem ∧ InitG o.mem) ∧
      ((o.mem = mem ∧ o.thread.prom = u.prom) ∨ ∃ w, WEff mem o.mem u.prom o.thread.prom w ∧ MGood w) := by
  obtain ⟨hT', he⟩ := stepG hat hn8 htn h.1 h.2.1 h.2.2 hs ho
  refine ⟨⟨hT', ?_, initG_prefix h.2.2 (stepOne_dord _ hs ho).2.2.1⟩, he⟩
  rcases he with ⟨hm, hp⟩ | ⟨w, hw, hq⟩
  · rw [hm, hp]; exact h.2.1
  · exact msgG_weff h.2.1 hw hq

/-- **A semantic step keeps the fault-freedom invariant.** -/
theorem GI.step (hat : EvTree.naturallyAligned 8 t = true) (hn8 : EvTree.naturallyAligned 8 n = true)
    (htn : t ≠ n + 8#64) {fuel tid : Nat} {c c' : Config isa} (h : GI t n c)
    (hst : StepSem Arch.armv8 fuel tid c c') : GI t n c' := by
  rcases hst with ⟨u, outs, o, ht, hs, ho, -, rfl⟩ | ⟨u, w, ht, -, hc, rfl⟩
  · obtain ⟨hT', he⟩ := stepG hat hn8 htn (h.thr tid u ht) (msgG_of_nil h.msg) h.init hs ho
    refine ⟨?_, initG_prefix h.init (stepOne_dord _ hs ho).2.2.1, fun i v hv => ?_⟩
    · rcases he with ⟨hm, -⟩ | ⟨w, hw, hq⟩
      · show MsgG [] o.mem; rw [hm]; exact h.msg
      · exact msgNil_weff h.msg hw hq
    · rcases SpinStep.wt_get ht hv with ⟨rfl, rfl⟩ | ⟨-, hv⟩
      · exact hT'
      · exact h.thr i v hv
  · have hlast : (c.mem.append w).2 = c.mem.last + 1 := rfl
    have hSI : TG t n tid (promThread u c.mem w).st ∧ MsgG (promThread u c.mem w).prom (c.mem.append w).1 ∧
        InitG (c.mem.append w).1 := by
      refine ⟨h.thr tid u ht, fun ts w' hg hn => ?_, initG_prefix h.init (Memory.Prefix.append _ _)⟩
      rcases Memory.get?_append_eq_some _ _ hg with ⟨-, hg'⟩ | ⟨rfl, -⟩
      · exact h.msg ts w' hg' (by simp)
      · exact absurd (List.mem_append_right _ (List.mem_singleton.mpr hlast.symm)) hn
    have hw : MGood w := by
      obtain ⟨t', mem', hr, hp⟩ := hc
      exact promGood_of_runM (fun v m => TG t n tid v.st ∧ MsgG v.prom m ∧ InitG m) MGood
        (fun h hs ho => soloStep hat hn8 htn h hs ho) hr hp hSI _
        (List.mem_append_right _ (List.mem_singleton.mpr hlast)) w (Memory.get?_append_last _ _)
    refine ⟨msgNil_weff (p := []) (p' := []) h.msg (.inl ⟨rfl, by simp⟩) hw, hSI.2.2, fun i v hv => ?_⟩
    rcases SpinStep.wt_get ht hv with ⟨rfl, rfl⟩ | ⟨-, hv⟩
    · exact hSI.1
    · exact h.thr i v hv

/-- The invariant at the start: the pusher at `1`, the popper at `13`. -/
theorem GI.start {sP sQ : isa.State} {initMem : List (Loc × Val)}
    (hI : ∀ p ∈ initMem, p.1.bytes = 8 → G (p.2.setWidth 64))
    (hP : Static {} t n 0 sP) (hpP : sP.st.2 = pcT 1) (hQ : Static {} t n 1 sQ) (hpQ : sQ.st.2 = pcT 13) :
    GI t n (Config.init [sP, sQ] initMem) := by
  refine ⟨fun ts w hg _ => by simp [Config.init, Memory.get?] at hg, initG_of_list hI, fun i v hv => ?_⟩
  simp only [Config.init, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hv
  obtain ⟨s, hm, rfl⟩ := hv
  rcases i with _ | _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
    exact ⟨hP, ⟨1, by decide, hpP, by simp [PcI]⟩, fun j hj hpj => by
      obtain rfl := addrOf_inj hj (by decide) (hpj.symm.trans hpP); simp [PcG]⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
    exact ⟨hQ, ⟨13, by decide, hpQ, by simp [PcI]⟩, fun j hj hpj => by
      obtain rfl := addrOf_inj hj (by decide) (hpj.symm.trans hpQ); simp [PcG]⟩
  · simp at hm

/-- **Fault freedom from the invariant.** -/
theorem faultFree_of_GI (hat : EvTree.naturallyAligned 8 t = true) (hn8 : EvTree.naturallyAligned 8 n = true)
    (htn : t ≠ n + 8#64) {fuel : Nat} {c0 : Config isa} (h0 : GI t n c0) : Config.FaultFreeSem Arch.armv8 fuel c0 := by
  intro c hc tid m
  have hg := NoStuck.reachableSem_inv (GI t n) (fun _ _ _ h hst => h.step hat hn8 htn hst) hc h0
  cases hu : c.threads[tid]? with
  | none => rintro ⟨outs, hso, -⟩; simp [stepThread, hu] at hso
  | some u =>
    exact Config.not_faultStep_of_noFaultRun _ hu
      (fun tree htr => (noFault hat hn8 (hg.thr tid u hu) tree htr).run _ _ _ _) m

end Global

end Kraken.Promising.Live.TreiberPpA64
