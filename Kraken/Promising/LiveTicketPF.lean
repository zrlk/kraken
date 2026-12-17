/-
**Stage 3, O2–O5: promise-free ticket-lock liveness
under weak fairness and memory fairness** (`ticket_live_pf`), on a valid
layout of `tkWorker`.

On a promise-free stuttering trace from a start configuration,
`LiveTicketInv.trace_inv` gives `InvW` at every index. Write `m` for the value
of `owner` (`Mo`).

- `m` never decreases, and while it stays, so does the last write to `owner`
  (`M_step`, from `step_inv`); a thread holding a ticket keeps it
  (`tk_persist`).
- Suppose thread `T` waits with ticket `K` and never leaves positions 0–6.
  Its `PcInv` gives `m ≤ K` forever, so `m` is eventually constant, from `n`
  on (`evconst`). The holder `H` of `m` exists (`tkSurj`, `m ≤ K < xc`).
- `H` sits at one of the positions 4–11 forever (12 and 14 need a ticket
  `< m`), so it is always instruction-enabled (`henH`) and, by weak fairness,
  scheduled infinitely often (`adv`: its next step).
- Its `STLR` would raise `m`, so it never gets through the critical section
  (`cs_false`); so it spins forever and reads `owner` infinitely often
  (`reads_inf`). Memory fairness brings its coherence view of `owner` up to
  the (fixed) last write; its next `LDAR` reads `m`, `CMP` sets `Z`, and `B.NE`
  falls through into the critical section (`at_false`): contradiction.

**Invalid layouts.** The theorem assumes `ValidLayout (layout tkWorker)`.
Without it liveness fails even for a single thread: a `B.NE` cell of size
`2^64 - 8` makes its fall-through address wrap back to the `LDAR`, so the
thread spins forever.

**`MemFair` is an assumption about the platform.** The architecture text supports it: Arm ARM (DDI 0487 M.d) B2.10.1 "Normal memory", p. B2-319: "An Explicit Memory Write Effect to a memory location with the Normal attribute completes in finite time." (Issues C.a and G.a number this B2.7.1 and word it "A write to a memory location with the Normal attribute completes in finite time"; C.a adds that it "is globally observed for the shareability domain … in finite time", a sentence removed in later issues with the axiomatic memory model.) It can fail on a real core: Cortex-A720 erratum 2659723, "A continuous flow of snoops and other instructions might prevent a store from becoming visible in finite time" (present in r0p0, r0p1 and r0p2, Open, no workaround from Arm). The liveness theorems apply to a machine only if its runs meet `MemFair` (see the `MemFair` docstring in `Promising/LiveTrace.lean`).
-/
import Kraken.Promising.LiveTicketInv
import Kraken.Promising.LiveRank
import Kraken.AArch64.WP.LayoutOfSize
import Kraken.Promising.LiveTkHolderP

namespace Kraken.Promising.Live.TicketPF

open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Live
open Kraken.Promising.Live.TicketTrees Kraken.Promising.Live.TicketStep Kraken.Promising.Live.TicketInv
open Kraken.Promising.SLR.EnvG.TicketLock (tkWorker StartState)

set_option linter.unusedSectionVars false

variable [layout : _root_.Layout] [hv : Executable.ValidLayout (layout tkWorker)]

set_option hygiene false in
local notation "pcA" => (layout tkWorker).addrOf

/-- A thread holding a ticket keeps it across an instruction step. -/
theorem step_tk {N xc m tid j : Nat} {x o c : BitVec 64} {cfg cfg' : Config isa} {t : Thread isa}
    (h : InvW N x o c xc m cfg) (hi : InstrBy Arch.armv8 tid cfg cfg') (ht : cfg.threads[j]? = some t)
    (hk : Ticketed t) : ∃ t', cfg'.threads[j]? = some t' ∧ Ticketed t' ∧ tk t' = tk t := by
  obtain ⟨u, outs, oc, hu, hs, ho, rfl⟩ := hi
  by_cases e : j = tid
  · subst e; rw [ht] at hu; cases hu
    have hxc : xc + 1 < 2 ^ 32 := by have := h.xcN; have := h.N32; omega
    cases thread_step (h.thr j t ht) hxc h.mxc h.fx (fun _ _ _ _ _ => hk) h.ov hs ho with
    | same _ _ htk hk' => exact ⟨_, wt_tid ht, htk.mpr hk, hk' hk⟩
    | tkt _ _ _ _ h0 => exact absurd hk h0
    | rel _ _ _ _ _ h1 hk0 hk' => exact ⟨_, wt_tid ht, h1, hk'.trans hk0.symm⟩
  · exact ⟨t, by rw [wt_ne hu e]; exact ht, hk, rfl⟩

/-- A bounded monotone sequence is eventually constant (the
instance-free `SpinCommon.evconst`). -/
theorem evconst (M : Nat → Nat) (hmono : ∀ i j, i ≤ j → M i ≤ M j) (K i : Nat) (hb : ∀ j, i ≤ j → M j ≤ K) :
    ∃ n, i ≤ n ∧ ∀ j, n ≤ j → M j = M n :=
  SpinCommon.evconst M hmono K i hb

/-- The value of `owner` at index `i`. -/
abbrev Mo {fuel : Nat} (tr : TraceS Arch.armv8 fuel isa) (o : BitVec 64) (i : Nat) : Nat :=
  ((tr.cfg i).mem.finalVal (L4 o)).toNat

section Trace

variable {fuel N : Nat} {x o c : BitVec 64} {states : List isa.State} {initMem : List (Loc × Val)}
  {tr : TraceS Arch.armv8 fuel isa}
  (hs : Ticket.TkStart N x o c states initMem) (h0 : tr.cfg 0 = Config.init states initMem)
  (hpf : PromiseFree Arch.armv8 tr.cfg)

include hs h0 hpf

omit hs h0 in
/-- `SpinCommon.step_or` at `Arch.armv8`. -/
theorem step_or (i : Nat) : tr.cfg (i + 1) = tr.cfg i ∨
    ∃ tid, InstrBy Arch.armv8 tid (tr.cfg i) (tr.cfg (i + 1)) ∧ tr.cfg (i + 1) ∈ (succs Arch.armv8 (tr.cfg i) fuel).1 :=
  SpinCommon.step_or hpf i

theorem inv_at (i : Nat) : ∃ xc, InvW N x o c xc (Mo tr o i) (tr.cfg i) := by
  obtain ⟨xc, m, h⟩ := trace_inv hs tr h0 hpf i
  have := h.fo; subst this; exact ⟨xc, h⟩

theorem M_step (i : Nat) : (Mo tr o (i + 1) = Mo tr o i ∧
    (tr.cfg (i + 1)).mem.lastWrite (L4 o) = (tr.cfg i).mem.lastWrite (L4 o)) ∨ Mo tr o (i + 1) = Mo tr o i + 1 := by
  rcases step_or hpf i with he | ⟨tid, hi, hm⟩
  · simp only [Mo]; rw [he]; exact .inl ⟨rfl, rfl⟩
  obtain ⟨xc, h⟩ := inv_at hs h0 hpf i
  rcases step_inv h (h.bnd.succ hm) hi with ⟨xc', h', hl⟩ | h'
  · exact .inl ⟨h'.fo, hl⟩
  · exact .inr h'.fo

theorem M_mono (i j : Nat) (hij : i ≤ j) : Mo tr o i ≤ Mo tr o j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | @step k _ ih => show _ ≤ Mo tr o (k + 1); rcases M_step hs h0 hpf k with ⟨e, -⟩ | e <;> omega

theorem tk_persist {tid i : Nat} {t : Thread isa} (ht : (tr.cfg i).threads[tid]? = some t) (hk : Ticketed t) :
    ∀ j, i ≤ j → ∃ t', (tr.cfg j).threads[tid]? = some t' ∧ Ticketed t' ∧ tk t' = tk t := by
  intro j hj
  induction hj with
  | refl => exact ⟨t, ht, hk, rfl⟩
  | @step k _ ih =>
    obtain ⟨t', h1, h2, h3⟩ := ih
    rcases step_or hpf k with he | ⟨tid', hi, -⟩
    · rw [he]; exact ⟨t', h1, h2, h3⟩
    · obtain ⟨xc, h⟩ := inv_at hs h0 hpf k
      obtain ⟨u, hu1, hu2, hu3⟩ := step_tk h hi h1 h2
      exact ⟨u, hu1, hu2, hu3.trans h3⟩

/-! ## The holder of a constant `owner` -/

section Holder

variable {n m H : Nat} (hM : ∀ j, n ≤ j → Mo tr o j = m)
  (hL : ∀ j, n ≤ j → (tr.cfg j).mem.lastWrite (L4 o) = (tr.cfg n).mem.lastWrite (L4 o))
  (hH : ∀ j, n ≤ j → ∃ t, (tr.cfg j).threads[H]? = some t ∧ Ticketed t ∧ tk t = m)
  (hwf : WeakFairInstr Arch.armv8 fuel tr.cfg)

include hM hL hH hwf

theorem hold (j : Nat) (hj : n ≤ j) {t : Thread isa} (ht : (tr.cfg j).threads[H]? = some t) :
    TInv x o c m t ∧ tk t = m ∧ (tr.cfg j).Bnd ∧
      ∃ p ∈ [4, 5, 6, 7, 8, 9, 10, 11], t.st.st.2 = pcA p ∧ PcInv m t.st.st.1 p := by
  obtain ⟨xc, h⟩ := inv_at hs h0 hpf j
  rw [hM j hj] at h
  obtain ⟨t', h1, h2, h3⟩ := hH j hj
  rw [ht] at h1; cases h1
  have hT := h.thr H t ht
  refine ⟨hT, h3, h.bnd, ?_⟩
  obtain ⟨i, hi, hpc, hinv⟩ := hT.pc
  simp only [tkPcs, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold tk at h3
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hpc h2.1
  · exact absurd hpc h2.2
  all_goals first | exact ⟨_, by decide, hpc, hinv⟩ | (simp only [PcInv] at hinv; omega)

theorem henH (j : Nat) (hj : n ≤ j) : InstrEnabled Arch.armv8 fuel H (tr.cfg j) := by
  obtain ⟨t, ht, -⟩ := hH j hj
  obtain ⟨hT, -, hb, p, hp, hpc, -⟩ := hold hs h0 hpf hM hL hH hwf _ hj ht
  have hS := hT.st
  have hb' := hb H t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, _, h1, h2, h3⟩ := en_load Arch.armv8 H hT.prom (exec_ldar _ (hS.at (by decide) (by decide) hpc) hS.x1 hS.dO hS.aO)
       (mem := (tr.cfg j).mem)
    exact instrEnabled_of Arch.armv8 H ht h1 h2 h3
  · obtain ⟨sf, hex, -⟩ := exec_cmp _ (hS.at (by decide) (by decide) hpc)
    obtain ⟨_, _, h1, h2, h3⟩ := en_done Arch.armv8 H hex  (mem := (tr.cfg j).mem)
    exact instrEnabled_of Arch.armv8 H ht h1 h2 (h3.trans hT.prom)
  · obtain ⟨_, _, h1, h2, h3⟩ := en_done Arch.armv8 H (exec_bne _ (hS.at (by decide) (by decide) hpc))
       (mem := (tr.cfg j).mem)
    exact instrEnabled_of Arch.armv8 H ht h1 h2 (h3.trans hT.prom)
  · obtain ⟨_, _, h1, h2, h3⟩ := en_load Arch.armv8 H hT.prom (exec_ldr_c _ (hS.at (by decide) (by decide) hpc) hS.x2 hS.dc hS.ac)
       (mem := (tr.cfg j).mem)
    exact instrEnabled_of Arch.armv8 H ht h1 h2 h3
  · obtain ⟨_, _, h1, h2, h3⟩ := en_done Arch.armv8 H (exec_add5 _ (hS.at (by decide) (by decide) hpc))
       (mem := (tr.cfg j).mem)
    exact instrEnabled_of Arch.armv8 H ht h1 h2 (h3.trans hT.prom)
  · obtain ⟨_, _, h1, h2, h3⟩ := en_store Arch.armv8 H hT.prom hb'
      (exec_str_c _ (hS.at (by decide) (by decide) hpc) hS.x2 hS.dc hS.ac) 
    exact instrEnabled_of Arch.armv8 H ht h1 h2 h3
  · obtain ⟨_, _, h1, h2, h3⟩ := en_done Arch.armv8 H (exec_add4 _ (hS.at (by decide) (by decide) hpc))
       (mem := (tr.cfg j).mem)
    exact instrEnabled_of Arch.armv8 H ht h1 h2 (h3.trans hT.prom)
  · obtain ⟨_, _, h1, h2, h3⟩ := en_store Arch.armv8 H hT.prom hb'
      (exec_stlr _ (hS.at (by decide) (by decide) hpc) hS.x1 hS.dO hS.aO) 
    exact instrEnabled_of Arch.armv8 H ht h1 h2 h3

/-- **`H`'s next step** (weak fairness): from index `j`, `H` is unchanged
until some index `k` where it takes an instruction step (`SpinCommon.adv`). -/
theorem adv (j : Nat) (_hj : n ≤ j) {t : Thread isa} (ht : (tr.cfg j).threads[H]? = some t) :
    ∃ k, j ≤ k ∧ (tr.cfg k).threads[H]? = some t ∧ ∃ outs oc, stepOne Arch.armv8 t H (tr.cfg k).mem = some outs ∧
      .ok oc ∈ outs ∧ tr.cfg (k + 1) = (tr.cfg k).withThread H oc.thread oc.mem :=
  SpinCommon.adv hpf hwf (henH hs h0 hpf hM hL hH hwf) j _hj ht

omit hs h0 hpf hM hL hH hwf in
theorem wt_H {k : Nat} {t : Thread isa} {oc : Outcome isa} (ht : (tr.cfg k).threads[H]? = some t)
    (he : tr.cfg (k + 1) = (tr.cfg k).withThread H oc.thread oc.mem) : (tr.cfg (k + 1)).threads[H]? = some oc.thread :=
  SpinCommon.wt_self ht he

/-- `H` never gets through its critical section: its `STLR` would raise `m`. -/
theorem cs_false : ∀ d p j, p + d = 11 → 7 ≤ p → n ≤ j → ∀ t, (tr.cfg j).threads[H]? = some t →
    t.st.st.2 = pcA p → False := by
  intro d
  induction d with
  | zero =>
    intro p j hp _ hj t ht hpc
    obtain rfl : p = 11 := by omega
    obtain ⟨k, hk, htk, outs, oc, hso, ho, he⟩ := adv hs h0 hpf hM hL hH hwf _ hj ht
    obtain ⟨hT, -, -, -⟩ := hold hs h0 hpf hM hL hH hwf _ (Nat.le_trans hj hk) htk
    obtain ⟨hm, -, -⟩ := s11 hT.st hT.prom hso ho hpc
    have h4 := (hT.pcinv (by decide) hpc).2
    have := hM (k + 1) (by omega)
    simp only [Mo, he, Config.withThread, hm, finalVal_append, ite_true] at this
    simp [BitVec.toNat_setWidth, wn] at h4 this; omega
  | succ d ih =>
    intro p j hp h7 hj t ht hpc
    obtain ⟨k, hk, htk, outs, oc, hso, ho, he⟩ := adv hs h0 hpf hM hL hH hwf _ hj ht
    obtain ⟨hT, -, -, -⟩ := hold hs h0 hpf hM hL hH hwf _ (Nat.le_trans hj hk) htk
    refine ih (p + 1) (k + 1) (by omega) (by omega) (by omega) _ (wt_H htk he) ?_
    have : p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · obtain ⟨_, _, hst, -⟩ := s7 hT.st hso ho hpc; rw [hst]
    · obtain ⟨-, hst, -⟩ := s8 hT.st hso ho hpc; rw [hst]
    · obtain ⟨-, hst, -⟩ := s9 hT.st hT.prom hso ho hpc; rw [hst]
    · obtain ⟨-, hst, -⟩ := s10 hT.st hso ho hpc; rw [hst]

theorem cs_false' (j : Nat) (hj : n ≤ j) {t : Thread isa} (ht : (tr.cfg j).threads[H]? = some t) {p : Nat}
    (hp : p ∈ [7, 8, 9, 10, 11]) (hpc : t.st.st.2 = pcA p) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  exact cs_false hs h0 hpf hM hL hH hwf (11 - p) p j (by omega) (by omega) hj t ht hpc

omit hs h0 hpf hM hL hH hwf in
theorem getCoh_eq {t t' : Thread isa} (h : t'.views.coh = t.views.coh) (l : Loc) :
    t'.views.getCoh l = t.views.getCoh l :=
  SpinSwpStep.getCoh_congr h l

/-- `H`'s spin cells (`LDAR`, `CMP`, `B.NE`, critical section from 7) as
`TkHolderP.SpinCells`. -/
private theorem cells : TkHolderP.SpinCells Arch.armv8 tr.cfg (L4 o) H n m (fun s => s.st.2 = pcA 4)
    (fun s => s.st.2 = pcA 5) (fun s => s.st.2 = pcA 6) (fun s => s.st.2 = pcA 7)
    (fun s => wn s.st.1.regs.X3) (fun s => wn s.st.1.regs.X4) (fun s => s.st.1.status.z) where
  adv j hj u hu := let ⟨k, hk, h1, h2⟩ := adv hs h0 hpf hM hL hH hwf j hj hu; ⟨k, hk, u, h1, rfl, rfl, h2⟩
  tk j hj u hu _ := (hold hs h0 hpf hM hL hH hwf j hj hu).2.1
  lw := hL
  fval := hM
  cs j hj u hu hpc := cs_false' hs h0 hpf hM hL hH hwf j hj hu (p := 7) (by decide) hpc
  ld k hk u outs oc hu hso ho hpc := by
    obtain ⟨hT, -, -, -⟩ := hold hs h0 hpf hM hL hH hwf k hk hu
    obtain ⟨ts, v, hst, -, hv, -, -, ν, hlog⟩ := s4 hT.st hso ho hpc
    refine ⟨by rw [hst], fun hc => ?_, ts, v, ν, hlog⟩
    obtain ⟨xc, hI⟩ := inv_at hs h0 hpf k
    have := hI.N32; have := hI.xcN; have hmx : ((tr.cfg k).mem.finalVal (L4 o)).toNat ≤ xc := hI.mxc
    rw [hst]; show (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat % 2 ^ 32 = _
    rw [hv hc]; simp [BitVec.toNat_setWidth]; omega
  cmp k hk u outs oc hu hso ho hpc := by
    obtain ⟨hT, -⟩ := hold hs h0 hpf hM hL hH hwf k hk hu
    obtain ⟨sf, hst, hz, -, -, hcoh⟩ := s5 hT.st hso ho hpc
    exact ⟨by rw [hst], by rw [hst]; exact hz, hcoh⟩
  bne k hk u outs oc hu hso ho hpc := by
    obtain ⟨hT, -⟩ := hold hs h0 hpf hM hL hH hwf k hk hu
    obtain ⟨-, hst, -, hcoh⟩ := s6 hT.st hso ho hpc
    refine ⟨?_, hcoh⟩
    rw [hst]; by_cases hz : u.st.st.1.status.z = true <;> simp [hz]

/-- `H` spins: positions 4–6 (7–11: `cs_false'`). -/
private theorem spinPos (j : Nat) (hj : n ≤ j) {t : Thread isa} (ht : (tr.cfg j).threads[H]? = some t) :
    t.st.st.2 = pcA 4 ∨ t.st.st.2 = pcA 5 ∨ t.st.st.2 = pcA 6 := by
  obtain ⟨-, -, -, p, hp, hpc, -⟩ := hold hs h0 hpf hM hL hH hwf _ hj ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | hp
  · exact .inl hpc
  · exact .inr (.inl hpc)
  · exact .inr (.inr hpc)
  · exact (cs_false' hs h0 hpf hM hL hH hwf _ hj ht (by simp only [List.mem_cons]; omega) hpc).elim

/-- In the spin loop with an up-to-date view of `owner`, `H` enters the
critical section: contradiction (`TkHolderP.SpinCells.spin_false`). -/
theorem at_false {j : Nat} (hj : n ≤ j) {t : Thread isa} (ht : (tr.cfg j).threads[H]? = some t)
    (hc : (tr.cfg j).mem.lastWrite (L4 o) ≤ t.views.getCoh (L4 o)) : False :=
  (cells hs h0 hpf hM hL hH hwf).spin_false hj ht (spinPos hs h0 hpf hM hL hH hwf j hj ht)
    (by rw [← hL j hj]; exact hc)

/-- `H` reads `owner` infinitely often (`TkHolderP.SpinCells.reads_inf`). -/
theorem reads_inf : InfOften (fun i => ∃ ts, ReadsAt Arch.armv8 tr.cfg H (L4 o) ts i) :=
  (cells hs h0 hpf hM hL hH hwf).reads_inf (fun j hj _ ht => spinPos hs h0 hpf hM hL hH hwf j hj ht)
    fun j hj => let ⟨t, ht, _⟩ := hH j hj; ⟨t, ht⟩

/-- **The holder of a constant `owner` cannot exist** (memory fairness). -/
theorem holder_false (hmf : MemFair Arch.armv8 tr.cfg) : False := by
  obtain ⟨t, ht, -⟩ := hH n (Nat.le_refl _)
  exact memFair_lastWrite_false hmf (reads_inf hs h0 hpf hM hL hH hwf) ht fun j hj _ ht' hc =>
    at_false hs h0 hpf hM hL hH hwf hj ht' (by rw [hL j hj]; exact hc)

end Holder

end Trace

/-! ## The theorem -/

/-- **Promise-free ticket-lock liveness** (Stage 3, promise-free fragment):
on a valid layout of `tkWorker`, on every promise-free stuttering trace from
a start configuration under weak fairness and memory fairness, every waiting
thread eventually leaves its spin loop. The `ValidLayout` hypothesis is
needed: see the module docstring. -/
theorem ticket_live_pf (fuel : Nat) : Ticket.TicketLivePF fuel := by
  intro N x o c states initMem hs tr h0 ⟨hwf, hmf, hpf⟩ tid i ⟨t, ht, hsp⟩
  apply Classical.byContradiction
  intro hnd
  have hwfi := weakFairInstr_of_promiseFree hpf hwf
  -- `T` holds a ticket `K`, and keeps it
  have hkT : Ticketed t := by
    simp only [Ticket.tkSpinPcs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with h | h | h <;> exact ticketed_at h (by decide) (by decide) (by decide)
  have hper := tk_persist hs h0 hpf ht hkT
  -- `T` stays in the spin loop, so `owner ≤ K`
  have hb : ∀ j, i ≤ j → Mo tr o j ≤ tk t := by
    intro j hj
    obtain ⟨t', ht', hk', htk'⟩ := hper j hj
    have hpre : t'.st.st.2 ∈ Ticket.tkPrePcs := Classical.byContradiction fun h => hnd ⟨j, hj, t', ht', h⟩
    obtain ⟨xc, hI⟩ := inv_at hs h0 hpf j
    obtain ⟨q, hq, hpc, hinv⟩ := (hI.thr tid t' ht').pc
    simp only [Ticket.tkPrePcs, List.mem_map, List.mem_range] at hpre
    obtain ⟨r, hr, e⟩ := hpre
    rw [← htk']; unfold tk
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (e.symm.trans addrOf_0) hk'.1
    · exact absurd e.symm hk'.1
    · exact absurd e.symm hk'.2
    all_goals
      (try rw [addrOf_3] at e)
      obtain rfl := addrOf_inj (by decide) hq (e.trans hpc)
      simp only [PcInv] at hinv
      first | exact hinv | exact hinv.1
  obtain ⟨n, hin, hc⟩ := evconst (Mo tr o) (M_mono hs h0 hpf) (tk t) i hb
  -- `owner` is constant from `n` on, and so is its last write
  have hL : ∀ j, n ≤ j → (tr.cfg j).mem.lastWrite (L4 o) = (tr.cfg n).mem.lastWrite (L4 o) := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step k hle ih =>
      rcases M_step hs h0 hpf k with ⟨-, e⟩ | e
      · exact e.trans ih
      · have h1 : Mo tr o (k + 1) = Mo tr o n := hc (k + 1) (Nat.le_succ_of_le hle)
        have h2 := hc k hle; omega
  -- the holder of `owner`
  obtain ⟨xc, hI⟩ := inv_at hs h0 hpf n
  obtain ⟨tn, htn, hkn, hktn⟩ := hper n hin
  have := hb n hin; have := hI.tkLt tid tn htn hkn
  obtain ⟨H, u, hu, hku, hkm⟩ := hI.tkSurj (Mo tr o n) (by omega)
  exact holder_false hs h0 hpf (fun j hj => hc j hj) hL
    (fun j hj => let ⟨u', h1, h2, h3⟩ := tk_persist hs h0 hpf hu hku j hj; ⟨u', h1, h2, h3.trans hkm⟩) hwfi hmf

/-! ## A concrete instance -/

/-- A concrete layout of `tkWorker`: text at `0x100000`, each directive its
`fakeSize`. -/
@[reducible] def tkLayout : _root_.Layout := Kraken.Layout.ofSize 0x100000 Directive.fakeSize tkWorker

instance tkValid : Executable.ValidLayout (tkLayout tkWorker) :=
  Executable.validLayout_ofSize_fakeSize _ _ (by decide) (by decide)

/-- `ticket_live_pf` at the concrete layout `tkLayout`: no hypothesis left. -/
theorem ticket_live_pf_concrete (fuel : Nat) : @Ticket.TicketLivePF tkLayout fuel :=
  @ticket_live_pf tkLayout tkValid fuel

end Kraken.Promising.Live.TicketPF
