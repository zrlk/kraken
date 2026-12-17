/-
**Tail-call blocks alongside a context's body blocks** (AArch64; the twin
of `Spike/Lib/LowerX64/CxBlk3Of.lean`): the results of
`Spike/Lib/LowerA64/Kind2SFacts.lean`, `Spike/Lib/LowerA64/CxBlk2Of.lean`
and `Spike/Lib/LowerA64/UserTgt.lean` for a wider block kind `KindT`: a
`Kind2` block or a tail call's block (the loads `ls` of the words into the
argument registers, the frame's exit, `b f`).

- `KindT`, `kindT_tail`: the block kind; a tail call's block is one;
- `last_jmp_noRet`, `last_jmp_noBl`, `noSlotWr_kindT`: a tail block ends
  in `b f` and writes no slot before it;
- `okBlk_kindT`, `hret_kindT`, `noBl_kindT`: a `KindT` block is covered at
  the frame's offsets (`okBlk_tepi`), returns only to the saved `ra`
  (vacuously for a tail block) and has no `bl`;
- `blkW_sfacts_kTP`, `blkW_sfacts_kT`, `blkW_abSt_kT`, `blkW_w2KT`,
  `cxBlkT_ofW2`: the `KindT` twins of the `Kind2` lemmas;
- `hTg_of_tgOkQBT`, `hTg_of_tgOkBT`: `cxBlkT_ofW2`'s `hTg` from the check.
-/
import Spike.Lib.LowerA64.CxBlk2Of
import Spike.Lib.LowerA64.UserTgt
import Spike.Lib.A64Tail

namespace Spike.Lib.LowerA64

open Kraken Kraken.Promising Kraken.Promising.AArch64
open Scc.Emit.A64 Scc.Lower.InvA64

/-- **A body block or a tail call's block**: `Kind2`, or the loads `ls` of
at most `argRegs.length` words into the argument registers, the frame's
exit and `b f`. -/
def KindT (cx : FnCtx) (blk : List Directive) : Prop :=
  Kind2 cx blk ∨ ∃ (vs : List Scc.IR.Operand) (ls : List Item) (f : Label), vs.length ≤ argRegs.length ∧
    retLoads cx (vs.zip argRegs) = .ok ls ∧ blk = directives (ls ++ cx.leave ++ [jmp f])

/-- **A tail call's block is `KindT`.** -/
theorem kindT_tail {cx : FnCtx} {vs : List Scc.IR.Operand} {ls : List Item} (f : Label)
    (hn : vs.length ≤ argRegs.length) (hl : retLoads cx (vs.zip argRegs) = .ok ls) :
    KindT cx (directives (ls ++ cx.leave ++ [jmp f])) :=
  .inr ⟨vs, ls, f, hn, hl, rfl⟩

section D

open Spike.Lib.A64.Flow (AI classify)

/-- A `b`-ended block ends with no `ret`. -/
theorem last_jmp_noRet (xs : List Item) (f : Label) :
    ∀ d, (directives (xs ++ [jmp f])).getLast? = some d → ∀ r, classify d ≠ some (.ret r) := by
  intro d hd r
  rw [directives_append, List.getLast?_append] at hd
  simp only [directives, jmp, ins, List.filterMap_cons, List.filterMap_nil, List.getLast?_singleton,
    Option.some_or, Option.some.injEq] at hd
  subst hd
  simp [Spike.Lib.A64.Flow.classify]

/-- A `b`-ended block ends with no `bl`. -/
theorem last_jmp_noBl (xs : List Item) (f : Label) :
    ∀ d, (directives (xs ++ [jmp f])).getLast? = some d → ∀ L, classify d ≠ some (.bl L) := by
  intro d hd L
  rw [directives_append, List.getLast?_append] at hd
  simp only [directives, jmp, ins, List.filterMap_cons, List.filterMap_nil, List.getLast?_singleton,
    Option.some_or, Option.some.injEq] at hd
  subst hd
  simp [Spike.Lib.A64.Flow.classify]

/-- **A `KindT` block writes no slot before its last instruction.** -/
theorem noSlotWr_kindT {cx : FnCtx} {blk : List Directive} (hk : KindT cx blk) : noSlotWr blk.dropLast = true := by
  rcases hk with hk | ⟨vs, ls, f, -, hl, rfl⟩
  · exact noSlotWr_kind2 hk
  obtain ⟨d, hd⟩ : ∃ d, directives [jmp f] = [d] := ⟨_, rfl⟩
  rw [directives_append, hd, List.dropLast_concat, directives_append, noSlotWr_append, noSlotWr_retLoads hl,
    Bool.true_and]
  have h := noSlotWr_leave cx
  rw [directives_append, noSlotWr_append, Bool.and_eq_true] at h
  exact h.1

end D

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64
open Spike.Lib (Region)
open Spike.Lib.A64Consumer (SFacts blkPh hret_of_run noRetBlk noRet_false Own Lbl)
open Spike.Lib.A64.Flow (BlkW ND okBlk arun classify AI)
open Spike.Lib.A64 (CodeAt)
open Spike.Lib.A64.Rt (InstOk)
open Spike.Lib.A64.AllocG (dumN)
open Spike.Lib.A64.Flow.Ret0 (StackOff)
open Spike.Lib.A64.Flow.Ret0.Inst (cfacts_c0)
open Scc.Emit.A64 Scc.Lower.InvA64

section K2

variable {exe : _root_.Executable} [Kraken.Executable.ValidLayout exe] {endPc : Int64}
  {prog : List Directive} {lab : Label → Int64} {μ : Marks} {own : Own} {Tk : State → Prop}
  {K : State → State → Prop} {okPc : Nat → Bool} {ph : Nat → Nat} {Λ : Scc.Sem.Layout} {rS : Range} {lbl : Lbl}
  {R : Region} {F : MachineData → Prop} {cx : FnCtx} {fp ra : BitVec 64}

/-- **A `KindT` block is covered** at the frame's offsets (`okBlk_kind2`;
a tail block by `okBlk_retLoads`, `okBlk_tepi`). -/
theorem okBlk_kindT (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0) {blk : List Directive}
    (hk : KindT cx blk) : okBlk (-(cx.frame : Int)) 0 (oF cx) blk = true := by
  rcases hk with hk | ⟨vs, ls, f, -, hl, rfl⟩
  · exact okBlk_kind2 hf h1 h16 hk
  have hge := frame_ge16 hf
  have hF64 : (Int64.ofInt cx.frame).toInt = cx.frame := toInt_ofInt_small (by omega) (by omega)
  show okBlk _ _ ⟨-(cx.frame : Int), []⟩ _ = true
  rw [directives_leaveT hf h1, okBlk_retLoads hf h1 h16 _ _ hl]
  have := okBlk_tepi (F := Int64.ofInt cx.frame) (by rw [hF64]; omega) (by rw [hF64]; omega) f
  rwa [hF64] at this

omit [Kraken.Executable.ValidLayout exe] in
/-- **A `KindT` block returns only to the saved `ra`** (`hret_kind2`; a
tail block has no `ret`, `noRet_of_last`). -/
theorem hret_kindT (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0) {n : ND}
    (hno : n.o = oF cx) (hfj : ∀ σ c, n.J σ c → FrJ fp ra σ.slot) {blk : List Directive} (hk : KindT cx blk) :
    ∀ σ c, n.J σ c → ∀ k (hk : k < blk.length) r, classify blk[k] = some (.ret r) →
      Int64.ofInt ((arun lab (blk.take k) ⟨n.pc, n.o, σ⟩).σ.regs.getRegOrZr r).signed = Int64.ofBitVec ra := by
  rcases hk with hk | ⟨vs, ls, f, hn, hl, rfl⟩
  · exact hret_kind2 hf h1 h16 hno hfj hk
  intro σ c _ k hkl r hr
  exact (noRet_of_last lab (am := ⟨n.pc, n.o, σ⟩)
    (hno ▸ okBlk_kindT hf h1 h16 (kindT_tail f hn hl)) (last_jmp_noRet _ f) k hkl r hr).elim

/-- **A `KindT` block has no `bl`** (`noBl_kind2`; a tail block is covered
and ends in `b f`). -/
theorem noBl_kindT (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0)
    {blk : List Directive} (hk : KindT cx blk) : ∀ k (hk : k < blk.length) L, classify blk[k] ≠ some (.bl L) := by
  rcases hk with hk | ⟨vs, ls, f, hn, hl, rfl⟩
  · exact noBl_kind2 hf h1 h16 hk
  exact noBl_of_last (okBlk_kindT hf h1 h16 (kindT_tail f hn hl)) (last_jmp_noBl _ f)

omit [Kraken.Executable.ValidLayout exe] in
/-- **`SFacts` at a `KindT` block at its code** (`blkW_postO'` at
`dumN n`): a block of a construct or of a `ret` (`hk`), in the code at its
node's pc (`hcode`), passing the phase check there at the saved `ra`
(`hph`), at a node with the frame's offsets (`hno`) whose controls have the
saved pair in their cells (`hfj`). -/
theorem blkW_sfacts_kTP {kp : Nat} (hI : InstOk exe endPc prog lab μ own Tk K okPc ph kp)
    (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0)
    (hR : R.OK) (hal : R.base.toNat % 16 = 0) (hlo : R.lo ≤ -(cx.frame : Int)) (hhi : 0 ≤ R.hi)
    (hl : R.lo % 8 = 0) (hh : R.hi % 8 = 0) (hsub : rS.Sub Λ.stackPool) (hfit : rS.lo + rS.size ≤ 2 ^ 64)
    (hFO : ∀ m, F m → StackOff rS R m) {n : ND} (hno : n.o = oF cx)
    (hfj : ∀ σ c, n.J σ c → FrJ fp ra σ.slot) {blk : List Directive} (hk : KindT cx blk)
    (hcode : ∀ s : State, s.exe = exe → s.endPc = endPc → CodeAt s n.pc blk)
    (hph : blkPh okPc ph (fun _ => false) lab n.pc (Int64.ofBitVec ra) blk = true) :
    BlkW (fun s c => SFacts Λ μ own rS Tk lbl s c) K exe endPc R F (dumN n) blk :=
  blkW_postO' (n := dumN n) (dead := fun _ => false) (ra := Int64.ofBitVec ra) hI hcode
    (hno ▸ okBlk_kindT hf h1 h16 hk) hR hal hlo hhi (fun _ _ h => h.1 ▸ cfacts_c0) hph
    (hret_kindT (n := dumN n) hf h1 h16 hno (fun σ _ ⟨_, c1, hJ1⟩ => hfj σ c1 hJ1) hk)
    (fun _ _ _ => rfl) hl hh hsub hfit hFO

/-- **`SFacts` at a `KindT` block of the code** (`blkW_sfacts_kTP`): a
block of the code predicate `CdC` at the saved return address (`SubCd`,
whole or in two pieces, `AtQ.cdOf`; its phase from the run's check, as
`blkW_w2CP`). -/
theorem blkW_sfacts_kT {kp : Nat} (hI : InstOk exe endPc prog lab μ own Tk K okPc ph kp)
    (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0)
    (hR : R.OK) (hal : R.base.toNat % 16 = 0) (hlo : R.lo ≤ -(cx.frame : Int)) (hhi : 0 ≤ R.hi)
    (hl : R.lo % 8 = 0) (hh : R.hi % 8 = 0) (hsub : rS.Sub Λ.stackPool) (hfit : rS.lo + rS.size ≤ 2 ^ 64)
    (hFO : ∀ m, F m → StackOff rS R m) {n : ND} (hno : n.o = oF cx)
    (hfj : ∀ σ c, n.J σ c → FrJ fp ra σ.slot) {blk : List Directive} (hk : KindT cx blk)
    (hcd : SubCd (CdC prog okPc ph lab (Int64.ofBitVec ra)) n.pc blk) :
    BlkW (fun s c => SFacts Λ μ own rS Tk lbl s c) K exe endPc R F (dumN n) blk := by
  obtain ⟨pc0, pre, post, hc0, hpc⟩ := hcd
  obtain ⟨-, hat, hrun⟩ := CdCQ.sub hc0 hpc.symm
  have hok : okBlk (-(cx.frame : Int)) 0 n.o blk = true := hno ▸ okBlk_kindT hf h1 h16 hk
  have hph := Scc.Cert.Ph1A64.blkPh_of_runPhB (xs := []) (zs := []) (by simpa using hrun)
    (classify_of_okBlk hok)
  rw [show n.pc + Int64.ofNat (4 * ([] : List Directive).length) = n.pc by simp] at hph
  rw [← hI.labOk] at hat
  exact blkW_sfacts_kTP hI hf h1 h16 hR hal hlo hhi hl hh hsub hfit hFO hno hfj hk
    (AtQ.cdOf hI.lays hI.endOk _ _ hat) hph

end K2

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64 Scc.Cert.WideA64
open Spike.Lib (Region FrameRun)
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow (BlkW ND okBlk FStable AI classify arun ofNat4_add ofNat4_succ)
open Spike.Lib.A64 (CodeAt)
open Spike.Lib.A64.Rt (InstOk)
open Spike.Lib.A64.AllocG (dumN)
open Spike.Lib.A64.Flow.Ret0 (StackOff)
open Spike.Lib.A64.WriteAb (Ab)
open Spike.Lib.LowerNode (FrOk2 ZBad SlotRepAt)
open Scc.Emit.A64 Scc.Lower.InvA64

section K2

variable {exe : _root_.Executable} [Kraken.Executable.ValidLayout exe] {endPc : Int64}
  {prog : List Directive} {lab : Label → Int64} {μ : Marks} {own : Own} {Tk : State → Prop}
  {K : State → State → Prop} {okPc : Nat → Bool} {ph : Nat → Nat} {Λ : Scc.Sem.Layout} {rS : Range}
  {R : Region} {F : MachineData → Prop} {cx : FnCtx} {fp ra : BitVec 64}

/-- **A `KindT` block of `CdCLE` keeps the write abort's phase**
(`blkW_abSt_posR` at `hret_kindT`): at a node with the frame's offsets
whose controls have the saved pair (`hfj`), every fall-through a position
off the write abort (`posOff_fall_subCdLE`), the `ret`'s target the saved
`ra`, a position off the write abort (`hraP`), and every label a `b`,
`bl`, `b.cond`, `cbz` or `cbnz` of the block goes to one (`hTg`). -/
theorem blkW_abSt_kT {kp : Nat} (hI : InstOk exe endPc prog lab μ own Tk K okPc ph kp)
    (hpr : Scc.Cert.Rt.A64.Print.printIn prog = true) (habt : Scc.Cert.Rt.A64.Abort.abortIn prog = true)
    (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0) (hR : R.OK)
    (hal : R.base.toNat % 16 = 0) (hlo : R.lo ≤ -(cx.frame : Int)) (hhi : 0 ≤ R.hi)
    {n : ND} (hno : n.o = oF cx) (hfj : ∀ σ c, n.J σ c → FrJ fp ra σ.slot) {blk : List Directive}
    (hk : KindT cx blk) (hcd : SubCd (CdCLE prog okPc ph lab (Int64.ofBitVec ra)) n.pc blk)
    (hraP : PosOff prog lab (Int64.ofBitVec ra))
    (hTg : ∀ k (hk : k < blk.length) L,
      (classify blk[k] = some (.b L) ∨ classify blk[k] = some (.bl L) ∨
        (∃ cc, classify blk[k] = some (.bcond cc L)) ∨ (∃ t, classify blk[k] = some (.cbz t L)) ∨
        ∃ t, classify blk[k] = some (.cbnz t L)) → PosOff prog lab (lab L)) :
    BlkW (fun s _ => AbSt μ (Ab lab) s) (fun _ _ => False) exe endPc R F n blk := by
  have hcd' := hcd
  obtain ⟨pc0, pre, suf, ⟨hc0, -⟩, hpc⟩ := hcd'
  obtain ⟨-, hat, hrun⟩ := CdCQ.sub hc0 hpc.symm
  have hok : okBlk (-(cx.frame : Int)) 0 n.o blk = true := hno ▸ okBlk_kindT hf h1 h16 hk
  have hph := Scc.Cert.Ph1A64.blkPh_of_runPhB (xs := []) (zs := []) (by simpa using hrun)
    (classify_of_okBlk hok)
  rw [show n.pc + Int64.ofNat (4 * ([] : List Directive).length) = n.pc by simp] at hph
  rw [← hI.labOk] at hat
  have hcode := AtQ.cdOf hI.lays hI.endOk _ _ hat
  refine blkW_abSt_posR hI hpr habt hcode hok hR hal hlo hhi hph (hret_kindT hf h1 h16 hno hfj hk) ?_
  intro σ c hJ k hkl a ha t ht
  refine .inl ?_
  have hfall := fun (hj : ∀ L, a ≠ .b L) (hr : ∀ r, a ≠ .ret r) => posOff_fall_subCdLE hcd hkl ha hj hr
  cases a with
  | b L =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hTg k hkl L (.inl ha)
  | bl L =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hTg k hkl L (.inr (.inl ha))
  | bcond cc L =>
    simp only [aiTgts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hTg k hkl L (.inr (.inr (.inl ⟨cc, ha⟩)))
    · exact hfall (fun _ h => nomatch h) (fun _ h => nomatch h)
  | cbz r L =>
    simp only [aiTgts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hTg k hkl L (.inr (.inr (.inr (.inl ⟨r, ha⟩))))
    · exact hfall (fun _ h => nomatch h) (fun _ h => nomatch h)
  | cbnz r L =>
    simp only [aiTgts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hTg k hkl L (.inr (.inr (.inr (.inr ⟨r, ha⟩))))
    · exact hfall (fun _ h => nomatch h) (fun _ h => nomatch h)
  | ret r =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hraP
  | ldr _ _ =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hfall (fun _ h => nomatch h) (fun _ h => nomatch h)
  | str _ _ =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hfall (fun _ h => nomatch h) (fun _ h => nomatch h)
  | reg _ _ =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hfall (fun _ h => nomatch h) (fun _ h => nomatch h)

variable {p : Prog} {rd : TermRun.Word → Prop} {G : Loc → Val → Prop} {ar : Arena} {J : InvS}
  {Dt Ab' : State → Prop} {lbl : Lbl} {lsize : Lsize} {fs : List TermRun.Frame}

/-- **A `KindT` block of the code inside `W2`** at the frames `fs`
(`BlkW.w2` at `blkW_sfacts_kT`, as `blkW_w2BP` but `ret`s allowed): at a
node with the frame's offsets whose controls have the saved pair (`hfj`),
its abort phase (`hab`), placement (`hP`) and controls (`hJ`) given. -/
theorem blkW_w2KT {kp : Nat} (hI : InstOk exe endPc prog lab μ own Tk K okPc ph kp)
    (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0)
    (hR : R.OK) (hal : R.base.toNat % 16 = 0) (hlo : R.lo ≤ -(cx.frame : Int)) (hhi : 0 ≤ R.hi)
    (hl : R.lo % 8 = 0) (hh : R.hi % 8 = 0) (hsub : rS.Sub Λ.stackPool) (hfit : rS.lo + rS.size ≤ 2 ^ 64)
    (hFO : ∀ m, F m → StackOff rS R m) (hp : ProgNoS ZBad p) {n : ND} (hno : n.o = oF cx)
    (hfj : ∀ σ c, n.J σ c → FrJ fp ra σ.slot) {blk : List Directive} (hk : KindT cx blk)
    (hcd : SubCd (CdC prog okPc ph lab (Int64.ofBitVec ra)) n.pc blk)
    (hab : BlkW (fun s _ => AbSt μ Ab' s) (fun _ _ => False) exe endPc R F n blk)
    (hP : BlkW (fun s c => PlacedS Λ lbl s c fs) (fun _ _ => False) exe endPc R F n blk)
    (hJ : ∀ σ c, n.J σ c → (fs = [] → ∀ a, c.term ≠ .ret a) ∧ FrOk2 c fs) :
    BlkW (fun s c => W2 Λ μ p rd G own rS Tk ar J Dt Ab' lbl lsize s c fs) K exe endPc R F n blk := by
  have hS := blkW_sfacts_kT (lbl := lbl) hI hf h1 h16 hR hal hlo hhi hl hh hsub hfit hFO hno hfj hk hcd
  have hok : okBlk (-(cx.frame : Int)) 0 n.o blk = true := hno ▸ okBlk_kindT hf h1 h16 hk
  obtain ⟨pc0, pre, post, hc0, hpc⟩ := hcd
  obtain ⟨-, hat, -⟩ := CdCQ.sub hc0 hpc.symm
  rw [← hI.labOk] at hat
  have hcode : ∀ s : State, s.exe = exe → s.endPc = endPc → CodeAt s n.pc blk :=
    AtQ.cdOf hI.lays hI.endOk _ _ hat
  have hW : BlkW (fun s _ => ∀ L, ¬ WrAt s L) (fun _ _ => False) exe endPc R F n blk :=
    blkW_noWr' hcode hok hR hal hlo hhi
  have hWN : BlkW (fun s _ => (∀ L, ¬ WrAt s L) ∧ abi.atSys s = false) (fun _ _ => False) exe endPc R F n blk :=
    Spike.Lib.A64.AllocG.BlkW.imp hW (blkW_noSys' hcode hok) fun _ _ h1 h2 => ⟨h1, h2⟩
  have hPW : BlkW (fun s c => PlacedS Λ lbl s c fs ∧ (∀ L, ¬ WrAt s L) ∧ abi.atSys s = false)
      (fun _ _ => False) exe endPc R F n blk :=
    Spike.Lib.A64.AllocG.BlkW.imp hP hWN fun _ _ h1 h2 => ⟨h1, h2⟩
  refine BlkW.w2 hp hS ?_ hJ
  exact Spike.Lib.A64.AllocG.BlkW.imp hab hPW fun s c h1 h2 =>
    ⟨h1, h2.1, fun _ _ _ _ => wrOkA_of_noWr h2.2.1, fun h => absurd h (by rw [h2.2.2]; decide)⟩

/-- **A context's body blocks inside `W2`** (`CxBlk2`'s `hW`, `hWp`
unfolded, at `W2`, the write abort `Ab lab` and the immediates `Λ.imms`):
every `KindT` block of a code predicate `Cd` inside `CdCLE` at the saved
`ra` (`hCd`), at a body node and at a checked `+`'s pending store
(`blkW_w2KT` at `blkW_abSt_kT`, the placement `blkW_placedS` /
`blkW_placedS_upd`, the slots inside the frame `slotOff_bounds`), the
node's term no bare `ret` at no frames (the guard), `FrOk2` from the
ghost's (`hG0F`) along the local run. -/
theorem cxBlkT_ofW2 {kp : Nat} (hI : InstOk exe endPc prog lab μ own Tk K okPc ph kp)
    (hpr : Scc.Cert.Rt.A64.Print.printIn prog = true) (habt : Scc.Cert.Rt.A64.Abort.abortIn prog = true)
    (hp : ProgNoS ZBad p) (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0)
    (hFS : FStable R F) (hR : R.OK) (hal : R.base.toNat % 16 = 0) (hlo : R.lo ≤ -(cx.frame : Int))
    (hhi : 0 ≤ R.hi) (hl : R.lo % 8 = 0) (hh : R.hi % 8 = 0) (hsub : rS.Sub Λ.stackPool)
    (hfit : rS.lo + rS.size ≤ 2 ^ 64) (hFO : ∀ m, F m → StackOff rS R m)
    (hfp : ∀ s : State, F s.st.1 → ∃ B, FramesPlacedInI Λ lbl s fs B)
    {G0 : Ctl → Prop} (hG0F : ∀ c0, G0 c0 → FrOk2 c0 fs)
    {Cd : Int64 → List Directive → Prop}
    (hCd : ∀ pc blk, Cd pc blk → CdCLE prog okPc ph lab (Int64.ofBitVec ra) pc blk)
    (hraP : PosOff prog lab (Int64.ofBitVec ra))
    (hTg : ∀ pc blk, SubCd Cd pc blk → KindT cx blk → ∀ k (hk : k < blk.length) L,
      (classify blk[k] = some (.b L) ∨ classify blk[k] = some (.bl L) ∨
        (∃ cc, classify blk[k] = some (.bcond cc L)) ∨ (∃ t, classify blk[k] = some (.cbz t L)) ∨
        ∃ t, classify blk[k] = some (.cbnz t L)) → PosOff prog lab (lab L)) :
    (∀ c0, G0 c0 → ∀ pc t s lits cs bufs blk, SubCd Cd pc blk → KindT cx blk →
      (fs = [] → ∀ a, t ≠ .ret a) →
      BlkW (fun s c => W2 Λ μ p rd G own rS Tk ar J Dt (Ab lab) lbl lsize s c fs) K exe endPc R F
        (bodyN2 p lbl lsize Λ.imms cx fp ra c0 pc t s lits cs bufs) blk) ∧
    (∀ c0, G0 c0 → ∀ pc t s lits cs bufs k blk, SubCd Cd pc blk → KindT cx blk → blk.length ≤ 1 →
      (fs = [] → ∀ a, t ≠ .ret a) →
      BlkW (fun s c => W2 Λ μ p rd G own rS Tk ar J Dt (Ab lab) lbl lsize s c fs) K exe endPc R F
        (pendN2 p lbl lsize Λ.imms cx fp ra c0 pc t s lits cs bufs k) blk) := by
  have hrs : ∀ r k, rsOf cx r = some k → R.Off k := fun r k hr => by
    unfold rsOf at hr
    split at hr
    · rename_i o ho
      cases hr
      obtain ⟨h0, h8, hle⟩ := slotOff_bounds hf ho
      exact ⟨by omega, by omega, by omega⟩
    · cases hr
  refine ⟨fun c0 hg pc t s lits cs bufs blk hcd hk hg' => ?_,
    fun c0 hg pc t s lits cs bufs k blk hcd hk hb1 hg' => ?_⟩
  · have hcdE := hcd.mono hCd
    refine blkW_w2KT (n := bodyN2 p lbl lsize Λ.imms cx fp ra c0 pc t s lits cs bufs)
      hI hf h1 h16 hR hal hlo hhi hl hh hsub hfit hFO hp rfl (fun _ _ h => h.2.1) hk
      (hcdE.mono fun _ _ h => h.toCdC)
      (blkW_abSt_kT (n := bodyN2 p lbl lsize Λ.imms cx fp ra c0 pc t s lits cs bufs)
        hI hpr habt hf h1 h16 hR hal hlo hhi rfl (fun _ _ h => h.2.1) hk hcdE hraP (hTg _ _ hcd hk))
      (blkW_placedS hFS slotRepAt_bodyN2 hrs hfp (noSlotWr_kindT hk)) fun σ c h => ?_
    obtain ⟨⟨L, sm, B, c', hr, hj, -⟩, -, hc0, -⟩ := h
    exact ⟨fun h0 => noRet_of_run hr (by rw [hj.1]; exact hg' h0),
      Spike.Lib.LowerNode.FrOk2.run hp (FrameRun.ofLocal hc0 fs) (hG0F c0 hg)⟩
  · have hcdE := hcd.mono hCd
    refine blkW_w2KT (n := pendN2 p lbl lsize Λ.imms cx fp ra c0 pc t s lits cs bufs k)
      hI hf h1 h16 hR hal hlo hhi hl hh hsub hfit hFO hp rfl (fun _ _ h => h.2.1) hk
      (hcdE.mono fun _ _ h => h.toCdC)
      (blkW_abSt_kT (n := pendN2 p lbl lsize Λ.imms cx fp ra c0 pc t s lits cs bufs k)
        hI hpr habt hf h1 h16 hR hal hlo hhi rfl (fun _ _ h => h.2.1) hk hcdE hraP (hTg _ _ hcd hk))
      (blkW_placedS_upd hFS hb1 slotRepAt_pendN2 hrs hfp) fun σ c h => ?_
    obtain ⟨⟨L, sm, B, c', hr, hj, -⟩, -, hc0, -⟩ := h
    exact ⟨fun h0 => noRet_of_run hr (by rw [hj.1]; exact hg' h0),
      Spike.Lib.LowerNode.FrOk2.run hp (FrameRun.ofLocal hc0 fs) (hG0F c0 hg)⟩


end K2

section T

open Kraken Kraken.Promising Kraken.Promising.AArch64
open Spike.Lib.A64.Flow (AI classify okBlk AM)
open Scc.Cert.Rt.A64 (labelIdx run blockAt InRun labelIdx_spec)
open Spike.Lib.A64.AllocG (abLabs)
open Scc.Emit.A64 Scc.Lower.InvA64
/-- **`cxBlkT_ofW2`'s `hTg` from the check**: at a code predicate each of
whose pieces sits in the run of a label passing `q` and none of the write
abort's (`hQ`, `AtQ`: whole or in two pieces around a fresh label, P5),
every `b`, `b.cond`, `cbz` or `cbnz` of a `KindT` part goes
to a position off the write abort, and it has no `bl`. -/
theorem hTg_of_tgOkQBT {q : Label → Bool} {prog : List Directive} (hc : tgOkQB q prog = true) {cx : FnCtx}
    (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0) {Cd : Int64 → List Directive → Prop}
    {labQ : Label → Int64}
    (hQ : ∀ pc blk, Cd pc blk → AtQ (fun L => q L = true ∧ L ∉ abLabs) prog labQ pc blk)
    (lab : Label → Int64) :
    ∀ pc blk, SubCd Cd pc blk → KindT cx blk → ∀ k (hk : k < blk.length) L,
      (classify blk[k] = some (.b L) ∨ classify blk[k] = some (.bl L) ∨
        (∃ cc, classify blk[k] = some (.bcond cc L)) ∨ (∃ t, classify blk[k] = some (.cbz t L)) ∨
        ∃ t, classify blk[k] = some (.cbnz t L)) → PosOff prog lab (lab L) := by
  rintro pc blk ⟨pc0, pre, suf, hcd, -⟩ hk k hkl L ht
  have hkl' : pre.length + k < (pre ++ blk ++ suf).length := by simp; omega
  have he : (pre ++ blk ++ suf)[pre.length + k] = blk[k] := by
    simp [hkl]
  have hd : dTgt (classify blk[k]) = some L := by
    rcases ht with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp only [h, dTgt]
    exact absurd h (noBl_kindT hf h1 h16 hk k hkl L)
  rw [← he] at hd
  -- the piece holding the part's `k`th instruction, after a label of `q` (P5: one of two)
  generalize pre ++ blk ++ suf = W at hcd hkl' hd
  rcases hQ _ _ hcd with ⟨L0, j, ⟨hq, hL0⟩, -, hb⟩ | ⟨b1, b2, rfl, ⟨L1, j1, ⟨hq1, hL1⟩, -, hb1⟩,
    ⟨L2, j2, ⟨hq2, hL2⟩, -, hb2⟩⟩
  · exact posOff_of_tgtOkB (tgtOkB_of_tgOkQB hc hb hq hL0 hkl' hd) lab
  · by_cases hi : pre.length + k < b1.length
    · rw [List.getElem_append_left hi] at hd
      exact posOff_of_tgtOkB (tgtOkB_of_tgOkQB hc hb1 hq1 hL1 hi hd) lab
    · have hi2 : pre.length + k - b1.length < b2.length := by simp at hkl'; omega
      rw [List.getElem_append_right (by omega)] at hd
      exact posOff_of_tgtOkB (tgtOkB_of_tgOkQB hc hb2 hq2 hL2 hi2 hd) lab

/-- **`cxBlkT_ofW2`'s `hTg` from `tgOkB`** at a code predicate of pieces at
`CdCLE` (`hTg_of_tgOkQBT`, its pieces at `CdCL`'s labels: user functions'
and none of the write abort's). -/
theorem hTg_of_tgOkBT {prog : List Directive} (hc : tgOkB prog = true) {cx : FnCtx}
    (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0) {Cd : Int64 → List Directive → Prop}
    {okPc : Nat → Bool} {ph : Nat → Nat} {lab : Label → Int64} {ra : Int64}
    (hCd : ∀ pc blk, Cd pc blk → CdCLE prog okPc ph lab ra pc blk) (lab' : Label → Int64) :
    ∀ pc blk, SubCd Cd pc blk → KindT cx blk → ∀ k (hk : k < blk.length) L,
      (classify blk[k] = some (.b L) ∨ classify blk[k] = some (.bl L) ∨
        (∃ cc, classify blk[k] = some (.bcond cc L)) ∨ (∃ t, classify blk[k] = some (.cbz t L)) ∨
        ∃ t, classify blk[k] = some (.cbnz t L)) → PosOff prog lab' (lab' L) :=
  hTg_of_tgOkQBT hc hf h1 h16 (fun pc blk h =>
    (hCd pc blk h).1.2.1.mono fun _ ⟨hL, hW⟩ => ⟨hW, hL⟩) lab'

end T

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.okBlk_kindT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.okBlk_kindT

/-- info: 'Spike.Lib.LowerA64.hret_kindT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.hret_kindT

/-- info: 'Spike.Lib.LowerA64.noBl_kindT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.noBl_kindT

/-- info: 'Spike.Lib.LowerA64.noSlotWr_kindT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.noSlotWr_kindT

/-- info: 'Spike.Lib.LowerA64.blkW_sfacts_kT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.blkW_sfacts_kT

/-- info: 'Spike.Lib.LowerA64.blkW_abSt_kT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.blkW_abSt_kT

/-- info: 'Spike.Lib.LowerA64.blkW_w2KT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.blkW_w2KT

/-- info: 'Spike.Lib.LowerA64.cxBlkT_ofW2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.cxBlkT_ofW2

/-- info: 'Spike.Lib.LowerA64.hTg_of_tgOkBT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.hTg_of_tgOkBT
