/-
**wake's load with main's `ThreadId` placed** (x86-64 twin of `Spike/Lib/WakeLoadT.lean`): the
start's relation at the labels `L0T Λ`, `Λ.static` (none) with main's
`ThreadId` box label `mainTidLbl lbs` placed at its control block
`tcb0 Λ = Λ.pinned.lo + 8` with no cells (`MemRelP.lbl_range`'s pinned
disjunct: a thread's `ThreadId` box at its TCB, the word the start's
`scc_rt_alloc_tcb` returns at the first slot and `wc_main` passes to the
clone in `x10`), for `tidStartT` programs whose `main` reads `me`.

- `tcb0`, `L0T`, `ls0T`: the address, the labels, the sizes.
- `inv1_startT`: `Inv1` at the start at `L0T` (`Inv1.start`'s fields, the
  box's range in `Λ.pinned`).
- `arenaOK_initT`, `ctrOff_T`, `freshT`: the arena's contract at load (the
  box off the heap), the counter off every placed label (the box has no
  cells), `tidStartT lbs`'s next label fresh past the box.
- `pre_loadAHT`, `init_of_loadAHT`: `X64ConsumerA.pre_loadAH` and
  `WakePreAsm.init_of_loadAH` at `L0T`/`ls0T` (no static label: `hstat`).
- `wake_initT`: `WakePreAsm.wake_init` at `L0T`/`ls0T`.

**Unlike AArch64**: the load is `cellsOf asm` (`tcells`) and
`dataSections asm.text`; `loadParsed` takes the label offsets (`offs`;
`asm.labelOffs` in `wake_initT`).
-/
import Spike.Lib.X64WakePreAsm

variable {lbs : Nat}

namespace Spike.Lib.X64WakeLoadT

open CoreLang CoreTerm
open Kraken.Promising Kraken.Promising.X64 Scc.Sem Scc.Sem.X64 Scc.Cert.WideX64
open Scc.Sem.SrcSem (mainExit)
open Spike.Lib.TwoSlot Spike.Lib.X64TwoSlot Spike.Lib.X64WakeT1 Spike.Lib.X64WakeA64 Spike.Lib.X64WakePre
open Spike.Lib.X64WakePreTi Spike.Lib.X64WakePreAsm
open Spike.Lib.Consumer1 Spike.Lib.X64Consumer Spike.Lib.X64ConsumerS Spike.Lib.X64ConsumerA

/-! ## The labels -/

/-- **Main's control block**, where its `ThreadId` box is placed. -/
def tcb0 (Λ : Scc.Sem.Layout) : Nat := Λ.pinned.lo + 8

variable (lbs) in
/-- **The start's labels**: the static ones, main's `ThreadId` box at
`tcb0`. -/
def L0T (Λ : Scc.Sem.Layout) : Lbl := Spike.Lib.X64ConsumerA.upd Λ.static (mainTidLbl lbs) (tcb0 Λ)

variable (lbs) in
/-- **The start's sizes**: main's `ThreadId` box has no cells. -/
def ls0T (ls : Lsize) : Lsize := Spike.Lib.X64ConsumerA.updN ls (mainTidLbl lbs) 0

variable {Λ : Scc.Sem.Layout}

/-- A placed label of `L0T` at no static label is the box at `tcb0`. -/
theorem l0T_some (hstat : Λ.static = fun _ => none) {l : WeakMem.AllocLabel} {b : Nat} (h : L0T lbs Λ l = some b) :
    l = mainTidLbl lbs ∧ b = tcb0 Λ := by
  unfold L0T Spike.Lib.X64ConsumerA.upd at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · rw [hstat] at h; cases h

/-- **Every placed label of `L0T` is 8-aligned** (no static label; the box at `tcb0`, `pinned` 16-aligned). -/
theorem l0T_al (hwf : Λ.WF) (hstat : Λ.static = fun _ => none) :
    ∀ l b, L0T lbs Λ l = some b → b % 8 = 0 := fun _ _ h => by
  obtain ⟨-, rfl⟩ := l0T_some hstat h
  have hal : Λ.pinned.lo % 16 = 0 := hwf.aligned _ (by simp [Scc.Sem.Layout.regions])
  unfold tcb0; omega

/-- **Every placed label of `upd L0T l b` is 8-aligned** at an 8-aligned `b`. -/
theorem l0T_upd_al (hwf : Λ.WF) (hstat : Λ.static = fun _ => none) {l : WeakMem.AllocLabel} {b : Nat}
    (hb : b % 8 = 0) : ∀ l' a, Spike.Lib.X64ConsumerA.upd (L0T lbs Λ) l b l' = some a → a % 8 = 0 := by
  intro l' a h
  unfold Spike.Lib.X64ConsumerA.upd at h
  split at h
  · cases h; exact hb
  · exact l0T_al hwf hstat _ _ h

/-- The box's range: no word, inside `Λ.pinned`, aligned. -/
theorem tcb0_range (hwf : Λ.WF) (hpz : 8 ≤ Λ.pinned.size) {ls : Lsize} :
    tcb0 Λ % 8 = 0 ∧ ls0T lbs ls (mainTidLbl lbs) = 0 ∧ (lrange (ls0T lbs ls) (mainTidLbl lbs) (tcb0 Λ)).Sub Λ.pinned := by
  have hal : Λ.pinned.lo % 16 = 0 := hwf.aligned _ (by simp [Scc.Sem.Layout.regions])
  have h0 : ls0T lbs ls (mainTidLbl lbs) = 0 := by simp [ls0T, Spike.Lib.X64ConsumerA.updN]
  refine ⟨by unfold tcb0; omega, h0, ?_⟩
  simp only [lrange, h0, Range.Sub, tcb0]
  omega

/-- **`Inv1` at the start at `L0T`.** -/
theorem inv1_startT {I : ISA} {ls : Lsize} (hwf : Λ.WF) (hpz : 8 ≤ Λ.pinned.size) (hstat : Λ.static = fun _ => none)
    {t : Thread I} {tm : Memory} (hp : t.prom = []) (htm : tm.msgs = #[]) :
    Inv1 Λ (L0T lbs Λ) (ls0T lbs ls) (fun _ => none) t tm #[] where
  mem := by
    rw [hp]
    exact {
      lbl_static := fun l b h => by rw [hstat] at h; cases h
      lbl_range := fun l b h => by
        obtain ⟨hlT0, rfl⟩ := l0T_some hstat h; rw [hlT0] at *
        obtain ⟨h8, h0, hs⟩ := tcb0_range hwf hpz (ls := ls)
        exact ⟨h8, .inr (.inr ⟨h0, hs⟩)⟩
      lbl_disj := fun l l' b b' hne h h' => by
        obtain ⟨hl1, -⟩ := l0T_some hstat h
        obtain ⟨hl2, -⟩ := l0T_some hstat h'
        exact absurd (hl1.trans hl2.symm) hne
      lbl_mem := fun m hm => by simp at hm
      mem_rep := fun k m hk => by simp at hk
      ts_first := fun k m hk => by simp at hk
      ts_mono := fun k1 _ _ _ m1 _ hm1 => by simp at hm1
      mem_onto := fun k' m' hg => by simp [Memory.get?, htm] at hg
      ts_dom := fun _ _ => rfl
      tp_nodup := List.nodup_nil
      sp_nodup := List.nodup_nil
      tp_le := fun _ hp => absurd hp List.not_mem_nil
      sp_lt := fun _ hk => absurd hk List.not_mem_nil
      prom_corr := fun _ _ h => by cases h
      tq_nodup := List.nodup_nil
      tq_le := fun _ hp => absurd hp List.not_mem_nil
      tq_img := fun _ _ _ => List.not_mem_nil
      tp_tq := fun _ hp => absurd hp List.not_mem_nil }
  coh k w hg := by simp [Memory.get?, htm] at hg
  narrow k w hg := by simp [Memory.get?, htm] at hg

/-- **The arena's contract at load at `L0T`**: the box lies in `Λ.pinned`,
off the heap. -/
theorem arenaOK_initT {I : ISA} {ls : Lsize} {t : Thread I} {tm : Memory} {heap cells : Nat} (hwf : Λ.WF)
    (hpz : 8 ≤ Λ.pinned.size) (hstat : Λ.static = fun _ => none)
    (hsub : (Range.mk heap (16 * cells)).Sub Λ.heap) (hal : heap % 16 = 0)
    (hz : ∀ a, (AllocRow.freeR heap cells 0).contains a → tm.initVal (wordLoc a) = 0)
    (hm : ∀ k', tm.get? k' = none) :
    AllocRow.ArenaOK Λ (L0T lbs Λ) (ls0T lbs ls) t tm heap cells 0 (fun _ => False) := by
  have hd : Λ.heap.Disjoint Λ.pinned := hwf.disjoint.2.2.2.2.2.2.2.2.1
  obtain ⟨-, h0, hs⟩ := tcb0_range (lbs := lbs) hwf hpz (ls := ls)
  refine ⟨Nat.zero_le _, hsub, hal, fun l b h => ?_, fun l b h => ?_, hz, fun k' w h => by rw [hm k'] at h; cases h⟩
  · obtain ⟨hlT0, rfl⟩ := l0T_some (lbs := lbs) hstat h; rw [hlT0] at *
    simp only [AllocRow.freeR, lrange, h0, Range.Disjoint, Range.Sub] at hsub hs hd ⊢
    omega
  · obtain ⟨hlT0, rfl⟩ := l0T_some (lbs := lbs) hstat h; rw [hlT0] at *
    simp only [lrange, h0, Range.Disjoint, Range.Sub] at hsub hs hd
    omega

/-- **The counter is off every placed label** at `L0T`: the box has no
cells. -/
theorem ctrOff_T {ar : Arena} {ls : Lsize} (hstat : Λ.static = fun _ => none) : CtrOff ar (L0T lbs Λ) (ls0T lbs ls) := by
  intro l b h hc
  obtain ⟨hlT0, rfl⟩ := l0T_some hstat h; rw [hlT0] at *
  simp [lrange, ls0T, Spike.Lib.X64ConsumerA.updN, Range.contains] at hc
  omega

/-- **`tidStartT lbs`'s labels past the box are unplaced** at `L0T`. -/
theorem freshT (hstat : Λ.static = fun _ => none) :
    AllocInv.FreshInv (L0T lbs Λ) (tidStartT lbs).lbase (tidStartT lbs).n 0 (wakeTh0 lbs).nalloc := by
  intro k hk
  cases h : L0T lbs Λ (TermRun.freshLabel (tidStartT lbs).lbase (tidStartT lbs).n 0 k) with
  | none => rfl
  | some b =>
    obtain ⟨he, -⟩ := l0T_some hstat h
    have hna : (wakeTh0 lbs).nalloc = 1 := rfl
    rw [hna] at hk
    have hm : mainTidLbl lbs = TermRun.freshLabel (tidStartT lbs).lbase (tidStartT lbs).n 0 0 := rfl
    rw [hm] at he
    exact absurd (FreshLabelFacts.freshLabel_inj_k (TermRun.Cfg.n_pos _) he) (by omega)

/-! ## The load -/

section Load

variable {P : SrcSem.SrcParams} {p : Prog} {I : InvS} {μ : Marks}
  {G : Loc → Val → Prop} {own : OwnS} {ar : Arena} {E : Entry} {H : State → List (Nat × Range) → Prop}

open Scc.Cert.Link in
/-- **The start is related at `L0T`, over a held predicate**
(`X64ConsumerA.pre_loadAH` with main's `ThreadId` box placed at `tcb0`; no
static label, `hstat`). -/
theorem pre_loadAHT {tcells : List (Directive × Nat)} {syms : List (String × Nat)} {mem : List (Loc × Val)} {lsize : Lsize}
    {s₀ : TermRun.Cfg} {th₀ : TermRun.TTh}
    (hwf : Λ.WF) (hpz : 8 ≤ Λ.pinned.size) (hw : wideIn (tcells.map (·.1)) = true)
    (hinit : P.init s₀) (hs0 : s₀.ths = #[th₀]) (hσ : th₀.σs = []) (hp : th₀.promises = [])
    (hsm : s₀.mem = #[]) (hhu : heapUse s₀ = 0)
    (hst : I (L0T lbs Λ) (ls0T lbs lsize) (threadAt E Λ.code.lo tcells syms) ⟨th₀.term, th₀.env, none⟩ th₀.stack)
    (hfr0 : AllocInv.FreshInv (L0T lbs Λ) s₀.lbase s₀.n 0 th₀.nalloc)
    (hmem : ∀ q ∈ mem, InitIn Λ q.1) (hmf : ∀ q ∈ mem, q.2.toNat < 2 ^ 64)
    (hH0 : H (threadAt E Λ.code.lo tcells syms) [])
    (hown0 : OwnInit (own (threadAt E Λ.code.lo tcells syms) th₀.stack)
      (loadProg (kernel 1) E Λ tcells syms mem).1.mem)
    (hg : MemInv G (loadProg (kernel 1) E Λ tcells syms mem).1.mem) (hstat : Λ.static = fun _ => none)
    (hsub : (Range.mk ar.heap (16 * ar.cells)).Sub Λ.heap) (hal : ar.heap % 16 = 0)
    (hz0 : ∀ a, (AllocRow.freeR ar.heap ar.cells 0).contains a →
      (loadProg (kernel 1) E Λ tcells syms mem).1.mem.initVal (wordLoc a) = 0)
    (hc0 : (loadProg (kernel 1) E Λ tcells syms mem).1.mem.initVal (wordLoc ar.ctr) = 0) :
    PreSAH Λ P p G own I H μ ar (loadProg (kernel 1) E Λ tcells syms mem) s₀ := by
  have hinv : Inv1 Λ (L0T lbs Λ) (ls0T lbs lsize) (fun _ => none)
      (Thread.init (threadAt E Λ.code.lo tcells syms) : Thread isa) (loadProg (kernel 1) E Λ tcells syms mem).1.mem
      s₀.mem := by
    rw [hsm]; exact inv1_startT hwf hpz hstat rfl rfl
  refine ⟨Thread.init (threadAt E Λ.code.lo tcells syms), th₀, 0, L0T lbs Λ, ls0T lbs lsize, fun _ => none, [], ∅, none,
    rfl, ?_, fun _ => by simp [Kernel.byte],
    hH0, .inl rfl, certOkC_of_prom_nil rfl, hs0, hσ, hp, hst, .inl trivial,
    wideSt_threadAt hw _ _ _,
    bnd_init _ _,
    hinv, ?_, ⟨?_, hmem⟩, ⟨fits_empty rfl, hmf⟩, hg,
    ownOk_init (by simp [loadProg, Config.init]) hown0 _, ?_, hfr0, ?_,
    [], s₀, hinit, .refl _⟩
  · exact ⟨E, rfl⟩
  · intro k m hk; unfold Memory.get? at hk; split at hk
    · cases hk
    · simp [loadProg, Config.init] at hk
  · intro k m hk; unfold Memory.get? at hk; split at hk
    · cases hk
    · simp [loadProg, Config.init] at hk
  · have hnm : ∀ k', (loadProg (kernel 1) E Λ tcells syms mem).1.mem.get? k' = none := fun k' => by
      cases hk : (loadProg (kernel 1) E Λ tcells syms mem).1.mem.get? k' with
      | none => rfl
      | some m =>
        unfold Memory.get? at hk; split at hk
        · cases hk
        · simp [loadProg, Config.init] at hk
    have har : AllocRow.ArenaOK Λ (L0T lbs Λ) (ls0T lbs lsize) (Thread.init (threadAt E Λ.code.lo tcells syms) : Thread isa)
        (loadProg (kernel 1) E Λ tcells syms mem).1.mem ar.heap ar.cells 0 (fun _ => False) :=
      arenaOK_initT hwf hpz hstat hsub hal hz0 hnm
    have hct := AllocInv.CtrAt.init (prom := (Thread.init (threadAt E Λ.code.lo tcells syms) : Thread isa).prom)
      (ctr := ar.ctr) (fun k' _ => hnm k')
    rw [hc0] at hct
    rw [hhu]
    exact .inr ⟨(fun w h => by cases h), by simpa using hct, har⟩
  · exact ctrOff_T hstat

open Scc.Cert.Link in
/-- **The relation at the target's load at `L0T`** (`WakePreAsm.init_of_loadAH`
by `pre_loadAHT`). -/
theorem init_of_loadAHT {E : Entry} {tcells : List (Directive × Nat)} {secs : DataSecs} {offs : List (String × Nat)} {lsize : Lsize}
    {s₀ : TermRun.Cfg} {th₀ : TermRun.TTh} (hwf : Λ.WF)
    (hpz : 8 ≤ Λ.pinned.size) (hw : wideIn (tcells.map (·.1)) = true)
    (hinit : P.init s₀) (hs0 : s₀.ths = #[th₀]) (hσ : th₀.σs = []) (hp : th₀.promises = [])
    (hsm : s₀.mem = #[]) (hhu : heapUse s₀ = 0)
    (hst : I (L0T lbs Λ) (ls0T lbs lsize) (threadAt E Λ.code.lo tcells (loadSyms Λ secs.rodata)) ⟨th₀.term, th₀.env, none⟩
      th₀.stack)
    (hfr0 : AllocInv.FreshInv (L0T lbs Λ) s₀.lbase s₀.n 0 th₀.nalloc)
    (hH0 : H (threadAt E Λ.code.lo tcells (loadSyms Λ secs.rodata)) [])
    {t0 : T.M.Cfg} (hown0 : OwnInit (own (threadAt E Λ.code.lo tcells (loadSyms Λ secs.rodata)) th₀.stack) t0.1.mem)
    (hg : MemInv G t0.1.mem) (hstat : Λ.static = fun _ => none)
    (hsub : (Range.mk ar.heap (16 * ar.cells)).Sub Λ.heap) (hal : ar.heap % 16 = 0)
    (hz0 : ∀ a, (AllocRow.freeR ar.heap ar.cells 0).contains a → t0.1.mem.initVal (wordLoc a) = 0)
    (hc0 : t0.1.mem.initVal (wordLoc ar.ctr) = 0) (h : loadParsed (kernel 1) E Λ tcells secs offs = some t0) :
    ∃ s, (SrcSem.source P p).init s ∧ RSAH Λ P p G own I H μ ar t0 s := by
  simp only [loadParsed] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases h
    refine ⟨s₀, hinit, .inl (pre_loadAHT hwf hpz hw hinit hs0 hσ hp hsm hhu hst hfr0
      (loadMem_in hwf hc.1.1.1.1.2) ?_ hH0 hown0 hg hstat hsub hal hz0 hc0)⟩
    rw [imageMem, wordsMem, wordsMem, ← List.map_append]
    exact initFits_words fun q hq => (List.mem_append.mp hq).elim (image_fit hwf q) (rodataWords_fit _ _ _ q)
  · cases h

open Scc.Cert.Link in
/-- **wake.w's load is related at `L0T`** (`WakePreAsm.wake_init` by
`init_of_loadAHT`): main's `ThreadId` box placed at `tcb0`, the next label
fresh (`freshT`). -/
theorem wake_initT {arch : WeakMem.Arch} {E : Entry} {asm : Asm} {tcells : List (Directive × Nat)} {secs : DataSecs}
    {lsize : Lsize}
    (hpa : cellsOf asm = some tcells) (hd : dataSections asm.text = some secs) (hwf : Λ.WF)
    (hpz : 8 ≤ Λ.pinned.size) (hw : wideIn (tcells.map (·.1)) = true)
    (hbox0 : heapUse (tidStartT Spike.Lib.X64WakeT1.wakeLbs) = 0)
    (hst : I (L0T Spike.Lib.X64WakeT1.wakeLbs Λ) (ls0T Spike.Lib.X64WakeT1.wakeLbs lsize) (threadAt E Λ.code.lo tcells (loadSyms Λ secs.rodata))
      ⟨(wakeTh0 Spike.Lib.X64WakeT1.wakeLbs).term, (wakeTh0 Spike.Lib.X64WakeT1.wakeLbs).env, none⟩ (wakeTh0 Spike.Lib.X64WakeT1.wakeLbs).stack)
    (hH0 : H (threadAt E Λ.code.lo tcells (loadSyms Λ secs.rodata)) [])
    (hown0 : ∀ t0 : T.M.Cfg, loadParsed (kernel 1) E Λ tcells secs asm.labelOffs = some t0 →
      OwnInit (own (threadAt E Λ.code.lo tcells (loadSyms Λ secs.rodata)) (wakeTh0 Spike.Lib.X64WakeT1.wakeLbs).stack) t0.1.mem ∧
      MemInv G t0.1.mem ∧ (∀ a, (AllocRow.freeR ar.heap ar.cells 0).contains a → t0.1.mem.initVal (wordLoc a) = 0) ∧
      t0.1.mem.initVal (wordLoc ar.ctr) = 0)
    (hstat : Λ.static = fun _ => none)
    (hsub : (Range.mk ar.heap (16 * ar.cells)).Sub Λ.heap) (hal : ar.heap % 16 = 0) :
    ∀ d : Cfg, (target (kernel 1) E).load asm Λ = some d →
      ∃ s0, (wakeS arch).init s0 ∧ RSAH Λ (srcPo 2 arch wakeSrc) wakeSrc G own I H μ ar d s0 := by
  intro d h
  have hl : loadParsed (kernel 1) E Λ tcells secs asm.labelOffs = some d := (load_of_parsed (kernel 1) E Λ hpa hd).symm.trans h
  obtain ⟨ho, hg, hz0, hc0⟩ := hown0 d hl
  exact init_of_loadAHT (P := srcPo 2 arch wakeSrc) (th₀ := wakeTh0 Spike.Lib.X64WakeT1.wakeLbs) hwf hpz hw
    (show progInitT wakeSrc (tidStartT Spike.Lib.X64WakeT1.wakeLbs) by rw [wake_start]) rfl rfl rfl rfl hbox0 hst (freshT hstat) hH0 ho hg
    hstat hsub hal hz0 hc0 hl

end Load

end Spike.Lib.X64WakeLoadT

/-- info: 'Spike.Lib.X64WakeLoadT.wake_initT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.X64WakeLoadT.wake_initT

/-- info: 'Spike.Lib.X64WakeLoadT.l0T_some' does not depend on any axioms -/
#guard_msgs in #print axioms Spike.Lib.X64WakeLoadT.l0T_some

/-- info: 'Spike.Lib.X64WakeLoadT.tcb0_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.X64WakeLoadT.tcb0_range

/-- info: 'Spike.Lib.X64WakeLoadT.inv1_startT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.X64WakeLoadT.inv1_startT

/-- info: 'Spike.Lib.X64WakeLoadT.arenaOK_initT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.X64WakeLoadT.arenaOK_initT

/-- info: 'Spike.Lib.X64WakeLoadT.ctrOff_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.X64WakeLoadT.ctrOff_T

/-- info: 'Spike.Lib.X64WakeLoadT.freshT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.X64WakeLoadT.freshT

/-- info: 'Spike.Lib.X64WakeLoadT.pre_loadAHT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.X64WakeLoadT.pre_loadAHT

/-- info: 'Spike.Lib.X64WakeLoadT.init_of_loadAHT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.X64WakeLoadT.init_of_loadAHT
