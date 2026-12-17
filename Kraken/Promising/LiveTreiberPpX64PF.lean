/-
**No fault is reachable for `treiber_pp.kl` (x64) on the semantic
machine** (`Config.FaultFreeSem`), from the whole-image start without
declarations. The x64 twin of `LiveTreiberPpA64PF.lean`.

The cells of `LiveTreiberPpX64Trees.lean` fault on an access breaking rule H
(`atomicOK`). The pusher's addresses are `top`, its node's data word `n` and
link word `n + 8`; the popper's are `top` and, through `%rax` (a value loaded
from `top`), the popped node's link `%rax + 8` and data word `%rax`. Fault
freedom needs a value invariant (`LiveTreiberPtrG.lean`):

- every message to an 8-byte location carries a null or 8-aligned value
  (`MGood`), and so does every 8-byte initial value (`InitG`);
- per thread (`TG`): `Static` and `PcOK` (`LiveTreiberPpX64Inv.lean`) and the
  pointer facts `PcG` (`%rax` a pointer after a load of `top`, 8-aligned once
  `testq`/`je` have seen it nonzero, and after a successful `cmpxchg`; `%rcx`
  a pointer after the link load);
- promises: a promised message is a future write of the promising thread's
  own solo run (`promGood_of_runM`), and every write is `MGood`.

With `top` and `n` 8-aligned every cell's rule-H check passes (`noFault`).
-/
import Kraken.Promising.LiveTreiberPpX64Inv
import Kraken.Promising.LiveTreiberPtrG
import Kraken.Promising.SLR.ChainK.FaultFree
import Kraken.Promising.SLR.Sim.NoFault
import Kraken.Promising.SLR.EnvG.NoFaultDCommon
import Kraken.Promising.LiveNoStuck

namespace Kraken.Promising.Live.TreiberPpX64

set_option linter.unusedSectionVars false

open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Live Kraken.Promising.Live.Sem
open Kraken.Promising.Live.Term Kraken.Promising.Live.Bridge
open Kraken.Promising.Live.TreiberPtrG
open Kraken.Promising.X64.EnvG.TreiberAbs (treiberImageV)
open Kraken.Promising.Live.TicketStep (spec_done spec_load)
open Kraken.Promising.Live.SemShape (spec_store_p)
open Kraken.Promising.Live.SpinX64SemShape (spec_rmwo_p_tso)
open Kraken.Promising.Live.SpinX64Step (spec_choose)

theorem al4_of_al8 {a : BitVec 64} (h : EvTree.naturallyAligned 8 a = true) :
    EvTree.naturallyAligned 4 a = true := by
  simp only [EvTree.naturallyAligned, beq_iff_eq] at h ⊢
  omega

theorem sw64 (x : BitVec 64) : (BitVec.setWidth 128 x).setWidth 64 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- The pointer facts at each position: `%rax` (loaded from `top`) a pointer
where it is stored (`4`) or tested (`12`, `13`), 8-aligned after a nonzero
test (`14`, `15`) and after a successful `cmpxchg` (`16`–`18`); `%rcx`
(loaded from a link) a pointer until its `cmpxchg` (`15`). -/
def PcG (s : MachineData) : Nat → Prop
  | 4 => G (s.regs.get64 .rax)
  | 12 => G (s.regs.get64 .rax)
  | 13 => G (s.regs.get64 .rax)
  | 14 => EvTree.naturallyAligned 8 (s.regs.get64 .rax) = true
  | 15 => EvTree.naturallyAligned 8 (s.regs.get64 .rax) = true ∧ G (s.regs.get64 .rcx)
  | 16 => s.status.zf = true → EvTree.naturallyAligned 8 (s.regs.get64 .rax) = true
  | 17 => EvTree.naturallyAligned 8 (s.regs.get64 .rax) = true
  | 18 => EvTree.naturallyAligned 8 (s.regs.get64 .rax) = true
  | _ => True

variable [layout : _root_.Layout] [hv : Executable.ValidLayout (layout treiberImageV)]

set_option hygiene false in
local notation "pcT" => (layout treiberImageV).addrOf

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

section Steps

variable {t n : BitVec 64} (hat : EvTree.naturallyAligned 8 t = true) (hn8 : EvTree.naturallyAligned 8 n = true)
  (htn : t ≠ n + 8#64) {r : Nat} {u : Thread isa} {tid : Nat} {mem : Memory}
  {outs : List (Except String (Outcome isa))} {o : Outcome isa}
  (hT : TG t n r u.st) (hM : MsgG u.prom mem) (hI0 : InitG mem)
  (hs : stepOne Arch.tso u tid mem = some outs) (ho : .ok o ∈ outs)

include hat hn8 htn hT hM hI0 hs ho

/-- **One instruction step keeps the pointer facts, and its write (if any)
is `MGood`.** -/
theorem stepG : Res t n r u mem o := by
  have hE0 := fun a k => Decls.agreesAt_empty a k
  have q := thread_step (hE0 _ _) (hE0 _ _) (hE0 _ _) htn hT.st hs ho hT.pc
  have hE : ∀ a k, u.st.decls.AgreesAt a k := fun a k => by rw [hT.st.decls]; exact hE0 a k
  obtain ⟨i, hi, hpc, hPI⟩ := hT.pc
  have hpu : pos u = i := by rw [pos, hpc, posOf_pcT (mem_tPcs hi)]
  have hG : PcG u.st.st.1 i := hT.g i (mem_tPcs hi) hpc
  have hnx : pos o.thread = nextP i u.st.st.1 := by rw [q.nx, hpu]
  have hTo : PcG o.thread.st.st.1 (nextP i u.st.st.1) → TG t n r o.thread.st := fun h =>
    ⟨q.st, q.pc, fun j hj hpj => by
      have hpo : pos o.thread = j := by rw [pos, hpj, posOf_pcT hj]
      rw [← hpo, hnx]; exact h⟩
  have hS := hT.st
  have hA := fun (he : i ≠ endP r) => hS.at hi he hpc
  have e1 : r ≠ 0 → endP r = 21 := fun h => by simp [endP, h]
  have hil : i ∈ [1, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] := mem_tPcs hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hil
  rcases hil with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1: `movl $1,(%rbx)`
    obtain rfl := role0 hi (by decide)
    obtain ⟨-, h⟩ := spec_store_p _ _ (exec_st1 _ (hA (by decide)) (hE _ _) (hS.rbx rfl) (hS.dd rfl)
      (atomicOK_of_aligned false (by decide) (al4_of_al8 hn8))) hs ho
    exact ⟨hTo (by simp [nextP, PcG]), .inr ⟨_, WEff.of_store h, fun hb => absurd hb (by simp)⟩⟩
  · -- 3: `movq (%rdi),%rax`
    obtain rfl := role0 hi (by decide)
    obtain ⟨g, hg, hex⟩ := exec_ld 3 (.inl rfl) _ (hA (by decide)) (hE _ _) hS.rdi hS.dt
      (atomicOK_of_aligned false (by decide) hat)
    obtain ⟨ts, v, hst, hrd, hnp, -, hm, hp, -⟩ := TicketLoopCert.spec_load_np _ _ hex hs ho
    have hv : G (v.setWidth 64) := readG hM hI0 rfl hrd hnp
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hst]
    show G ((g v).regs.get64 .rax)
    rw [(hg v).2]; exact hv
  · -- 4: `movq %rax,8(%rbx)`
    obtain rfl := role0 hi (by decide)
    have hG4 : G (u.st.st.1.regs.get64 .rax) := hG
    obtain ⟨-, h⟩ := spec_store_p _ _ (exec_st4 _ (hA (by decide)) (hE _ _) (hS.rbx rfl) (hS.dn rfl)
      (atomicOK_of_aligned false (by decide) (EvTree.naturallyAligned8_add8 hn8))) hs ho
    refine ⟨hTo (by simp [nextP, PcG]), .inr ⟨_, WEff.of_store h, fun _ => ?_⟩⟩
    show G ((BitVec.setWidth 128 (u.st.st.1.regs.get64 .rax)).setWidth 64)
    rw [sw64]; exact hG4
  · -- 5: `lock cmpxchgq %rbx,(%rdi)`
    obtain rfl := role0 hi (by decide)
    obtain ⟨g, -, hex⟩ := exec_cas 5 (.inl ⟨rfl, rfl⟩) _ (hA (by decide)) (hE _ _) hS.rdi hS.dt
      (atomicOK_of_aligned true (by decide) hat)
    obtain ⟨tr, old, -, -, -, hcase⟩ := spec_rmwo_p_tso _ _ rfl hex hs ho
    rcases hcase with ⟨-, hm, hp, -⟩ | ⟨new, hop, h⟩
    · exact ⟨hTo (by simp [nextP, PcG]), .inl ⟨hm, hp⟩⟩
    · refine ⟨hTo (by simp [nextP, PcG]), .inr ⟨_, WEff.of_store h, fun _ => ?_⟩⟩
      have hnew : new = BitVec.setWidth 128 (u.st.st.1.regs.get64 .rbx) := by
        split at hop
        · exact (Option.some.inj hop).symm
        · cases hop
      show G (new.setWidth 64)
      rw [hnew, sw64, hS.rbx rfl]
      exact .inr hn8
  · -- 6: `jne push`
    obtain rfl := role0 hi (by decide)
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ (exec_jne6 _ (hA (by decide))) hs ho
    exact ⟨hTo (by simp only [nextP]; split <;> simp [PcG]), .inl ⟨hm, hp⟩⟩
  · -- 7: `jmp pdone`
    obtain rfl := role0 hi (by decide)
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ (exec_jmp7 _ (hA (by decide))) hs ho
    exact ⟨hTo (by simp [nextP, PcG]), .inl ⟨hm, hp⟩⟩
  · -- 9: the pusher's end
    obtain rfl := role0 hi (by decide)
    rw [stepOne_end' hS hpc] at hs; cases hs
  · -- 11: `movq (%rdi),%rax`
    have r1 := role1 hi (by decide)
    obtain ⟨g, hg, hex⟩ := exec_ld 11 (.inr rfl) _ (hA (by rw [e1 r1]; decide)) (hE _ _) hS.rdi hS.dt
      (atomicOK_of_aligned false (by decide) hat)
    obtain ⟨ts, v, hst, hrd, hnp, -, hm, hp, -⟩ := TicketLoopCert.spec_load_np _ _ hex hs ho
    have hv : G (v.setWidth 64) := readG hM hI0 rfl hrd hnp
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hst]
    show G ((g v).regs.get64 .rax)
    rw [(hg v).2]; exact hv
  · -- 12: `testq %rax,%rax`
    have r1 := role1 hi (by decide)
    have hG12 : G (u.st.st.1.regs.get64 .rax) := hG
    obtain ⟨f, hf, hex⟩ := exec_test _ (hA (by rw [e1 r1]; decide))
    obtain ⟨hm, ⟨k, hst⟩, hp, -⟩ := spec_choose _ _ hex hs ho
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hst]
    show G ((f k).regs.get64 .rax)
    rw [(hf k).2.1]; exact hG12
  · -- 13: `je popper`
    have r1 := role1 hi (by decide)
    have hG13 : G (u.st.st.1.regs.get64 .rax) := hG
    have hI13 := hPI rfl
    obtain ⟨hm, hst, hp, -⟩ := spec_done _ _ (exec_je13 _ (hA (by rw [e1 r1]; decide))) hs ho
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP]
    split
    · simp [PcG]
    · rename_i hz
      simp only [PcG]; rw [hst]
      exact al_of_G hG13 fun h0 => hz (hI13.mpr h0)
  · -- 14: `movq 8(%rax),%rcx`
    have r1 := role1 hi (by decide)
    have hG14 : EvTree.naturallyAligned 8 (u.st.st.1.regs.get64 .rax) = true := hG
    obtain ⟨g, hg, hex⟩ := exec_ld14 _ (hA (by rw [e1 r1]; decide)) (hS.d8 r1 _)
    have h8 : atomicOK 8 (u.st.st.1.regs.get64 .rax + 8#64) false = true :=
      atomicOK_of_aligned false (by decide) (EvTree.naturallyAligned8_add8 hG14)
    rw [hS.decls] at hex
    simp only [EvTree.accessChecked, h8, ↓reduceIte, EvTree.access_empty] at hex
    obtain ⟨ts, v, hst, hrd, hnp, -, hm, hp, -⟩ := TicketLoopCert.spec_load_np _ _ hex hs ho
    have hv : G (v.setWidth 64) := readG hM hI0 rfl hrd hnp
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hst]
    show EvTree.naturallyAligned 8 ((g v).regs.get64 .rax) = true ∧ G ((g v).regs.get64 .rcx)
    rw [(hg v).2.1, (hg v).2.2]; exact ⟨hG14, hv⟩
  · -- 15: `lock cmpxchgq %rcx,(%rdi)`
    have r1 := role1 hi (by decide)
    have hG15 : EvTree.naturallyAligned 8 (u.st.st.1.regs.get64 .rax) = true ∧ G (u.st.st.1.regs.get64 .rcx) := hG
    obtain ⟨g, hg, hex⟩ := exec_cas 15 (.inr ⟨rfl, rfl⟩) _ (hA (by rw [e1 r1]; decide)) (hE _ _) hS.rdi hS.dt
      (atomicOK_of_aligned true (by decide) hat)
    obtain ⟨tr, old, hst, -, -, hcase⟩ := spec_rmwo_p_tso _ _ rfl hex hs ho
    have hP : PcG o.thread.st.st.1 (nextP 15 u.st.st.1) := by
      simp only [nextP, PcG]; rw [hst]
      show (g old).status.zf = true → EvTree.naturallyAligned 8 ((g old).regs.get64 .rax) = true
      intro hz
      rw [(hg old).2.2, (hg old).2.1.mp hz]; exact hG15.1
    rcases hcase with ⟨-, hm, hp, -⟩ | ⟨new, hop, h⟩
    · exact ⟨hTo hP, .inl ⟨hm, hp⟩⟩
    · refine ⟨hTo hP, .inr ⟨_, WEff.of_store h, fun _ => ?_⟩⟩
      have hnew : new = BitVec.setWidth 128 (u.st.st.1.regs.get64 .rcx) := by
        split at hop
        · exact (Option.some.inj hop).symm
        · cases hop
      show G (new.setWidth 64)
      rw [hnew, sw64]; exact hG15.2
  · -- 16: `jne popper`
    have r1 := role1 hi (by decide)
    have hG16 : u.st.st.1.status.zf = true → EvTree.naturallyAligned 8 (u.st.st.1.regs.get64 .rax) = true := hG
    obtain ⟨hm, hst, hp, -⟩ := spec_done _ _ (exec_jne16 _ (hA (by rw [e1 r1]; decide))) hs ho
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP]
    split
    · rename_i hz
      simp only [PcG]; rw [hst]; exact hG16 hz
    · simp [PcG]
  · -- 17: `movq %rax,%r10`
    have r1 := role1 hi (by decide)
    have hG17 : EvTree.naturallyAligned 8 (u.st.st.1.regs.get64 .rax) = true := hG
    obtain ⟨md, -, hr, hex⟩ := exec_mov17 _ (hA (by rw [e1 r1]; decide))
    obtain ⟨hm, hst, hp, -⟩ := spec_done _ _ hex hs ho
    refine ⟨hTo ?_, .inl ⟨hm, hp⟩⟩
    simp only [nextP, PcG]; rw [hst]
    show EvTree.naturallyAligned 8 (md.regs.get64 .rax) = true
    rw [hr]; exact hG17
  · -- 18: `movl (%rax),%r11d`
    have r1 := role1 hi (by decide)
    obtain ⟨g, -, hex⟩ := exec_ld18 _ (hA (by rw [e1 r1]; decide)) (hS.d4 r1 _)
    obtain ⟨l, hex⟩ := accessC_ok hs ho hex
    obtain ⟨ts, v, -, -, -, hm, hp, -⟩ := spec_load _ _ hex hs ho
    exact ⟨hTo (by simp [nextP, PcG]), .inl ⟨hm, hp⟩⟩
  · -- 19: `jmp qdone`
    have r1 := role1 hi (by decide)
    obtain ⟨hm, -, hp, -⟩ := spec_done _ _ (exec_jmp19 _ (hA (by rw [e1 r1]; decide))) hs ho
    exact ⟨hTo (by simp [nextP, PcG]), .inl ⟨hm, hp⟩⟩
  · -- 21: the popper's end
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
  have hA := fun (he : i ≠ endP r) => hS.at hi he hpc
  have e1 : r ≠ 0 → endP r = 21 := fun h => by simp [endP, h]
  have hil : i ∈ [1, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] := mem_tPcs hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hil
  rcases hil with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl := role0 hi (by decide)
    rw [exec_st1 _ (hA (by decide)) (hE _ _) (hS.rbx rfl) (hS.dd rfl)
      (atomicOK_of_aligned false (by decide) (al4_of_al8 hn8))] at htr
    cases htr; exact fun _ => trivial
  · obtain rfl := role0 hi (by decide)
    obtain ⟨g, -, he⟩ := exec_ld 3 (.inl rfl) _ (hA (by decide)) (hE _ _) hS.rdi hS.dt
      (atomicOK_of_aligned false (by decide) hat)
    rw [he] at htr; cases htr; exact fun _ => trivial
  · obtain rfl := role0 hi (by decide)
    rw [exec_st4 _ (hA (by decide)) (hE _ _) (hS.rbx rfl) (hS.dn rfl)
      (atomicOK_of_aligned false (by decide) (EvTree.naturallyAligned8_add8 hn8))] at htr
    cases htr; exact fun _ => trivial
  · obtain rfl := role0 hi (by decide)
    obtain ⟨g, -, he⟩ := exec_cas 5 (.inl ⟨rfl, rfl⟩) _ (hA (by decide)) (hE _ _) hS.rdi hS.dt
      (atomicOK_of_aligned true (by decide) hat)
    rw [he] at htr; cases htr; exact fun _ => trivial
  · obtain rfl := role0 hi (by decide)
    rw [exec_jne6 _ (hA (by decide))] at htr; cases htr; trivial
  · obtain rfl := role0 hi (by decide)
    rw [exec_jmp7 _ (hA (by decide))] at htr; cases htr; trivial
  · obtain rfl := role0 hi (by decide)
    rw [exec_end hS hpc] at htr; cases htr
  · have r1 := role1 hi (by decide)
    obtain ⟨g, -, he⟩ := exec_ld 11 (.inr rfl) _ (hA (by rw [e1 r1]; decide)) (hE _ _) hS.rdi hS.dt
      (atomicOK_of_aligned false (by decide) hat)
    rw [he] at htr; cases htr; exact fun _ => trivial
  · have r1 := role1 hi (by decide)
    obtain ⟨f, -, he⟩ := exec_test _ (hA (by rw [e1 r1]; decide))
    rw [he] at htr; cases htr; exact ⟨by decide, fun _ => trivial⟩
  · have r1 := role1 hi (by decide)
    rw [exec_je13 _ (hA (by rw [e1 r1]; decide))] at htr; cases htr; trivial
  · have r1 := role1 hi (by decide)
    have hG14 : EvTree.naturallyAligned 8 (s.st.1.regs.get64 .rax) = true := hG
    have h8 : atomicOK 8 (s.st.1.regs.get64 .rax + 8#64) false = true :=
      atomicOK_of_aligned false (by decide) (EvTree.naturallyAligned8_add8 hG14)
    obtain ⟨g, -, he⟩ := exec_ld14 _ (hA (by rw [e1 r1]; decide)) (hS.d8 r1 _)
    rw [he, hS.decls] at htr
    simp only [EvTree.accessChecked, h8, ↓reduceIte, EvTree.access_empty] at htr
    cases htr; exact fun _ => trivial
  · have r1 := role1 hi (by decide)
    obtain ⟨g, -, he⟩ := exec_cas 15 (.inr ⟨rfl, rfl⟩) _ (hA (by rw [e1 r1]; decide)) (hE _ _) hS.rdi hS.dt
      (atomicOK_of_aligned true (by decide) hat)
    rw [he] at htr; cases htr; exact fun _ => trivial
  · have r1 := role1 hi (by decide)
    rw [exec_jne16 _ (hA (by rw [e1 r1]; decide))] at htr; cases htr; trivial
  · have r1 := role1 hi (by decide)
    obtain ⟨md, -, -, he⟩ := exec_mov17 _ (hA (by rw [e1 r1]; decide))
    rw [he] at htr; cases htr; trivial
  · have r1 := role1 hi (by decide)
    have hG18 : EvTree.naturallyAligned 8 (s.st.1.regs.get64 .rax) = true := hG
    have h4 : atomicOK 4 (s.st.1.regs.get64 .rax) false = true :=
      atomicOK_of_aligned false (by decide) (al4_of_al8 hG18)
    obtain ⟨g, -, he⟩ := exec_ld18 _ (hA (by rw [e1 r1]; decide)) (hS.d4 r1 _)
    rw [he, hS.decls] at htr
    simp only [EvTree.accessChecked, h4, ↓reduceIte, EvTree.access_empty] at htr
    cases htr; exact fun _ => trivial
  · have r1 := role1 hi (by decide)
    rw [exec_jmp19 _ (hA (by rw [e1 r1]; decide))] at htr; cases htr; trivial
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
    (hs : stepOne Arch.tso u tid mem = some outs) (ho : .ok o ∈ outs) :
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
    (hst : StepSem Arch.tso fuel tid c c') : GI t n c' := by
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

/-- The invariant at the start: the pusher at `1`, the popper at `11`. -/
theorem GI.start {sP sQ : isa.State} {initMem : List (Loc × Val)}
    (hI : ∀ p ∈ initMem, p.1.bytes = 8 → G (p.2.setWidth 64))
    (hP : Static {} t n 0 sP) (hpP : sP.st.2 = pcT 1) (hQ : Static {} t n 1 sQ) (hpQ : sQ.st.2 = pcT 11) :
    GI t n (Config.init [sP, sQ] initMem) := by
  refine ⟨fun ts w hg _ => by simp [Config.init, Memory.get?] at hg, initG_of_list hI, fun i v hv => ?_⟩
  simp only [Config.init, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hv
  obtain ⟨s, hm, rfl⟩ := hv
  rcases i with _ | _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
    exact ⟨hP, ⟨1, by decide, hpP, by simp [PcI]⟩, fun j hj hpj => by
      obtain rfl := addrOf_inj hj (by decide) (hpj.symm.trans hpP); simp [PcG]⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
    exact ⟨hQ, ⟨11, by decide, hpQ, by simp [PcI]⟩, fun j hj hpj => by
      obtain rfl := addrOf_inj hj (by decide) (hpj.symm.trans hpQ); simp [PcG]⟩
  · simp at hm

/-- **Fault freedom from the invariant.** -/
theorem faultFree_of_GI (hat : EvTree.naturallyAligned 8 t = true) (hn8 : EvTree.naturallyAligned 8 n = true)
    (htn : t ≠ n + 8#64) {fuel : Nat} {c0 : Config isa} (h0 : GI t n c0) : Config.FaultFreeSem Arch.tso fuel c0 := by
  intro c hc tid m
  have hg := NoStuck.reachableSem_inv (GI t n) (fun _ _ _ h hst => h.step hat hn8 htn hst) hc h0
  cases hu : c.threads[tid]? with
  | none => rintro ⟨outs, hso, -⟩; simp [stepThread, hu] at hso
  | some u =>
    exact Config.not_faultStep_of_noFaultRun _ hu
      (fun tree htr => (noFault hat hn8 (hg.thr tid u hu) tree htr).run _ _ _ _) m

end Global

end Kraken.Promising.Live.TreiberPpX64
