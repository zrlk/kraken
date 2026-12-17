/-
**Tail-call blocks alongside a context's body blocks** (x86-64): the
results of `Spike/Lib/LowerX64/RetSFacts2.lean`,
`Spike/Lib/LowerX64/CxBlk2Of.lean` and `Spike/Lib/LowerX64/UserTgt.lean`
for a wider block kind `KindT`: a `Kind2` block or a tail call's block
(`tailDirs lw f`, the loads `lw` of at most six words into the argument
registers, the teardown, `jmp f`).

- `KindT`: the block kind;
- `noRetD`, `noRetD_getOp`, `noRetD_getOps`, `noCallD_tail`,
  `noSlotWrD_tail`, `noRetD_tail`: a tail block's directives have no `ret`
  and no `call`, and write no slot;
- `okBlk_kindT`, `hret_kindT`, `noSlotWr_kindT`, `noCall_kindT`: a `KindT`
  block is covered at the frame's offsets (`tailBlk_ok`), returns only to
  the saved `ra` (vacuously for a tail block), writes no slot before its
  last cell and has no `call`;
- `blkW_sfacts_kTP`, `blkW_sfacts_kT`, `blkW_abSt_kT`, `blkW_w2KT`,
  `cxBlkT_ofW2`: the `KindT` twins of the `Kind2` lemmas;
- `hTg_of_tgOkBT`: `cxBlkT_ofW2`'s `hTg` from `tgOkB`;
- `kindT_tail`: a tail call's sized block is `KindT` (with
  `cxBlkT_ofW2`, the shape of `TailPrem3.hWt`).
-/
import Spike.Lib.LowerX64.CxBlk2Of
import Spike.Lib.LowerX64.UserTgt
import Spike.Lib.LowerX64.TailTmpl

namespace Spike.Lib.LowerX64

open Kraken Kraken.Promising Kraken.Promising.X64

/-- **A body block or a tail call's block**: `Kind2`, or the loads `lw`
of at most six words into the argument registers, the teardown and
`jmp f` (`tailDirs`). -/
def KindT (fr : Scc.Emit.X64.Frame) (blk : List (Directive × Nat)) : Prop :=
  Kind2 fr blk ∨ ∃ (ws : List Scc.IR.Operand) (lw : List Scc.Emit.X64.Item) (f : String), ws.length ≤ 6 ∧
    getOps fr (ws.zip Scc.Emit.X64.argRegs) = .ok lw ∧ blk.map (·.1) = tailDirs lw f

section D

open Spike.Lib.X64 (AI classify)
open Scc.Emit.X64 (Item i64 i32 xm xr or_ oi rel mem)

/-- **Directives with no `ret`.** -/
def noRetD (ds : List Directive) : Bool :=
  ds.all fun d => match classify d with
    | some .ret => false
    | _ => true

theorem noRetD_append {a b : List Directive} : noRetD (a ++ b) = (noRetD a && noRetD b) := by
  simp [noRetD, List.all_append]

/-- **An operand's load has no `ret`.** -/
theorem noRetD_getOp {fr : Scc.Emit.X64.Frame} {t : Reg64} {a : Scc.IR.Operand} {l : List Item}
    (ha : getOp fr t a = .ok l) : noRetD (dirs l) = true := by
  rcases getOp_cases ha with ⟨_, _, _, _, hl⟩ | ⟨_, _, hl⟩ <;> rw [hl]
  · rfl
  · simp only [noRetD, List.all_cons, List.all_nil, Bool.and_true, i64, Scc.Emit.X64.op, xr, classify]
    split
    · next a h =>
      split at h
      · cases h
      · cases h
    · rfl

/-- **Operands' loads have no `ret`.** -/
theorem noRetD_getOps {fr : Scc.Emit.X64.Frame} :
    ∀ {l : List (Scc.IR.Operand × Reg64)} {c : List Item}, getOps fr l = .ok c → noRetD (dirs c) = true
  | [], c, h => by cases h; rfl
  | (a, r) :: rest, c, h => by
    simp only [getOps] at h
    obtain ⟨la, ha, h⟩ := exc_bind_ok h
    obtain ⟨lr, hr, h⟩ := exc_bind_ok h
    cases h
    rw [dirs_append, noRetD_append, noRetD_getOp ha, noRetD_getOps hr]; rfl

theorem noRetD_tail {fr : Scc.Emit.X64.Frame} {l : List (Scc.IR.Operand × Reg64)} {lw : List Item}
    (h : getOps fr l = .ok lw) (f : String) : noRetD (tailDirs lw f) = true := by
  rw [tailDirs, dirs_append, noRetD_append, noRetD_getOps h]; rfl

theorem noCallD_tail {fr : Scc.Emit.X64.Frame} {l : List (Scc.IR.Operand × Reg64)} {lw : List Item}
    (h : getOps fr l = .ok lw) (f : String) : noCallD (tailDirs lw f) = true := by
  rw [tailDirs, dirs_append, noCallD_append, noCallD_getOps h]; rfl

theorem noSlotWrD_tail {fr : Scc.Emit.X64.Frame} {l : List (Scc.IR.Operand × Reg64)} {lw : List Item}
    (h : getOps fr l = .ok lw) (f : String) : noSlotWrD (tailDirs lw f) = true := by
  rw [tailDirs, dirs_append, noSlotWrD_append, noSlotWrD_getOps h]; rfl

/-- **A `KindT` block writes no slot before its last.** -/
theorem noSlotWr_kindT {fr : Scc.Emit.X64.Frame} {blk : List (Directive × Nat)} (hk : KindT fr blk) :
    noSlotWr blk.dropLast = true := by
  rcases hk with hk | ⟨ws, lw, f, -, hl, hb⟩
  · exact noSlotWr_kind2 hk
  · exact noSlotWr_dropLast (noSlotWrD_dropLast (hb ▸ noSlotWrD_tail hl f))

/-- **A `KindT` block has no `call`.** -/
theorem noCall_kindT {fr : Scc.Emit.X64.Frame} {blk : List (Directive × Nat)} (hk : KindT fr blk) {k : Nat}
    (hkl : k < blk.length) (L : Label) : classify blk[k].1 ≠ some (.call L) := by
  rcases hk with hk | ⟨ws, lw, f, -, hl, hb⟩
  · exact noCall_kind2 hk hkl L
  have h := List.all_eq_true.mp (hb ▸ noCallD_tail hl f) blk[k].1
    (List.mem_map.mpr ⟨blk[k], List.getElem_mem hkl, rfl⟩)
  intro he
  rw [he] at h
  cases h

/-- **A tail block has no `ret`.** -/
theorem noRet_tail {fr : Scc.Emit.X64.Frame} {blk : List (Directive × Nat)} {ws : List Scc.IR.Operand}
    {lw : List Item} {f : String} (hl : getOps fr (ws.zip Scc.Emit.X64.argRegs) = .ok lw)
    (hb : blk.map (·.1) = tailDirs lw f) {k : Nat} (hkl : k < blk.length) : classify blk[k].1 ≠ some .ret := by
  have h := List.all_eq_true.mp (hb ▸ noRetD_tail hl f) blk[k].1
    (List.mem_map.mpr ⟨blk[k], List.getElem_mem hkl, rfl⟩)
  intro he
  rw [he] at h
  cases h

/-- **A tail call's sized block is `KindT`.** -/
theorem kindT_tail {fr : Scc.Emit.X64.Frame} {ws : List Scc.IR.Operand} {lw : List Item} {f : String}
    {zs : List Nat} (hz : zs.length = (tailDirs lw f).length) (hn : ws.length ≤ 6)
    (hl : getOps fr (ws.zip Scc.Emit.X64.argRegs) = .ok lw) : KindT fr ((tailDirs lw f).zip zs) :=
  .inr ⟨ws, lw, f, hn, hl, List.map_fst_zip (by omega)⟩

end D

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Sem Scc.Sem.X64
open Spike.Lib (Region)
open Spike.Lib.X64Consumer (SFacts blkPh hret_of_run Own Lbl)
open Spike.Lib.X64 (BlkW ND okBlk CodeAt cellOff RW retBlk retBlk_ok retBlk_run classify arun)
open Spike.Lib.X64.Rt (InstOk)
open Spike.Lib.X64.AllocG (dumN)
open Spike.Lib.X64.Flow.Ret0 (StackOff)
open Spike.Lib.X64.Flow.Ret0.Inst (cfacts_c0)
open Scc.Emit.X64 (Item)

section K2

variable {exe : _root_.Executable} [Kraken.Executable.ValidLayout exe] {endPc : Int64}
  {cells : List (Directive × Nat)} {lab : Label → Int64} {μ : Marks} {own : Own} {Tk : State → Prop}
  {K : State → State → Prop} {okPc : Nat → Bool} {ph : Nat → Nat} {Λ : Scc.Sem.Layout} {rS : Range}
  {lbl : Lbl} {R : Region} {F : MachineData → Prop} {fr : Scc.Emit.X64.Frame} {fp ra : BitVec 64}

/-- **A `KindT` block is covered** at the frame's offsets (`okBlk_kind2`,
`tailBlk_ok`). -/
theorem okBlk_kindT (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31) {blk : List (Directive × Nat)}
    (hk : KindT fr blk) : okBlk (-(fr.size : Int)) 16 (oB fr) blk = true := by
  rcases hk with hk | ⟨vs, lw, f, hn, hl, hb⟩
  · exact okBlk_kind2 hf h1 hk
  have hn' : vs.length ≤ Scc.Emit.X64.argRegs.length := by simpa [Scc.Emit.X64.argRegs] using hn
  obtain ⟨rws, -, hd, hoks, -⟩ := getOps_rw hf h1 hl hn'
  have ht := tailDirs_eq (f := f) hd
  have e := zip_fst_snd blk
  rw [hb, ht] at e
  rw [← e]
  exact Spike.Lib.X64.tailBlk_ok (by omega) f hoks (by rw [List.length_map, ← ht, ← hb, List.length_map])

omit [Kraken.Executable.ValidLayout exe] in
/-- **A `KindT` block returns only to the saved `ra`** (`hret_kind2`; a
tail block has no `ret`). -/
theorem hret_kindT (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31) {n : ND} (hno : n.o = oB fr)
    (hfj : ∀ σ c, n.J σ c → FrJ fp ra σ.slot) {blk : List (Directive × Nat)} (hk : KindT fr blk) :
    ∀ σ c, n.J σ c → ∀ k (hk : k < blk.length), classify blk[k].1 = some .ret →
      Int64.ofBitVec ((arun lab (blk.take k) ⟨n.pc, n.o, σ⟩).σ.slot
        (arun lab (blk.take k) ⟨n.pc, n.o, σ⟩).so.sp) = Int64.ofBitVec ra := by
  rcases hk with hk | ⟨vs, lw, f, -, hl, hb⟩
  · exact hret_kind2 hf h1 hno hfj hk
  intro σ c _ k hkl hr
  exact absurd hr (noRet_tail hl hb hkl)

omit [Kraken.Executable.ValidLayout exe] in
/-- **`SFacts` at a `KindT` block at its code** (`blkW_postO'` at
`dumN n`): a block of a construct or of `main`'s `ret` (`hk`), in the code
at its node's pc (`hcode`), passing the phase check there at the saved
`ra` (`hph`), at a node with the frame's offsets (`hno`) whose controls
have the saved pair in their cells (`hfj`). -/
theorem blkW_sfacts_kTP {kp : Nat} (hI : InstOk exe endPc cells lab μ own Tk K okPc ph kp)
    (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    (hR : R.OK) (hR8 : R.base.toNat % 8 = 0) (hlo : R.lo ≤ -(fr.size : Int)) (hhi : 16 ≤ R.hi)
    (hl : R.lo % 8 = 0) (hh : R.hi % 8 = 0) (hsub : rS.Sub Λ.stackPool) (hfit : rS.lo + rS.size ≤ 2 ^ 64)
    (hFO : ∀ m, F m → StackOff rS R m) {n : ND} (hno : n.o = oB fr)
    (hfj : ∀ σ c, n.J σ c → FrJ fp ra σ.slot) {blk : List (Directive × Nat)} (hk : KindT fr blk)
    (hcode : ∀ s : State, s.exe = exe → s.endPc = endPc → CodeAt s n.pc blk)
    (hph : blkPh okPc ph (fun _ => false) lab n.pc (Int64.ofBitVec ra) blk = true) :
    BlkW (fun s c => SFacts Λ μ own rS Tk lbl s c) K exe endPc R F (dumN n) blk :=
  blkW_postO' (n := dumN n) (dead := fun _ => false) (ra := Int64.ofBitVec ra) hI hcode
    (hno ▸ okBlk_kindT hf h1 hk) hR hlo hhi hR8 hl hh (fun _ _ h => h.1 ▸ cfacts_c0) hph
    (hret_kindT (n := dumN n) hf h1 hno (fun σ _ ⟨_, c1, hJ1⟩ => hfj σ c1 hJ1) hk)
    (fun _ _ _ => rfl) hsub hfit hFO

/-- **`SFacts` at a `KindT` block of the code** (`blkW_sfacts_kTP`): a
block of the code predicate `CdC` at the saved return address (`SubCd`,
its phase from the run's check, as `blkW_w2CP`). -/
theorem blkW_sfacts_kT {kp : Nat} (hI : InstOk exe endPc cells lab μ own Tk K okPc ph kp)
    (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    (hR : R.OK) (hR8 : R.base.toNat % 8 = 0) (hlo : R.lo ≤ -(fr.size : Int)) (hhi : 16 ≤ R.hi)
    (hl : R.lo % 8 = 0) (hh : R.hi % 8 = 0) (hsub : rS.Sub Λ.stackPool) (hfit : rS.lo + rS.size ≤ 2 ^ 64)
    (hFO : ∀ m, F m → StackOff rS R m) {n : ND} (hno : n.o = oB fr)
    (hfj : ∀ σ c, n.J σ c → FrJ fp ra σ.slot) {blk : List (Directive × Nat)} (hk : KindT fr blk)
    (hcd : SubCd (CdC cells okPc ph lab (Int64.ofBitVec ra)) n.pc blk) :
    BlkW (fun s c => SFacts Λ μ own rS Tk lbl s c) K exe endPc R F (dumN n) blk := by
  obtain ⟨pc0, pre, post, hc0, hpc⟩ := hcd
  obtain ⟨-, hat, hrun⟩ := CdCQ.sub hc0 hpc
  have hok : okBlk (-(fr.size : Int)) 16 n.o blk = true := hno ▸ okBlk_kindT hf h1 hk
  have hph := Scc.Cert.Ph1X64.blkPh_of_runPhB (xs := []) (zs := []) (by simpa using hrun)
    (classify_of_okBlk hok)
  simp only [List.nil_append, List.append_nil, List.length_nil] at hph
  rw [show cellOff blk 0 = 0 by simp [cellOff], show Int64.ofNat 0 = 0 from rfl, Int64.add_zero] at hph
  have hA1 : ∀ pc b, At1Q (fun _ => True) cells lab pc b →
      ∀ s : State, s.exe = exe → s.endPc = endPc → CodeAt s pc b := by
    rintro _ _ ⟨L, j, off, -, hpc', hb⟩ s hs hn
    have := Scc.Cert.Rt.X64.codeAt_blockAt_lays hI.lays hs (hn.trans hI.endOk) hb
    rwa [hI.labOk, hpc'] at this
  have hcode : ∀ s : State, s.exe = exe → s.endPc = endPc → CodeAt s n.pc blk := by
    rcases hat with h | ⟨b1, b2, rfl, ha1, ha2⟩
    · exact hA1 _ _ h
    · exact fun s hs hn => Spike.Lib.X64.CodeAt.append (hA1 _ _ ha1 s hs hn) (hA1 _ _ ha2 s hs hn)
  exact blkW_sfacts_kTP hI hf h1 hR hR8 hlo hhi hl hh hsub hfit hFO hno hfj hk hcode hph

end K2

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Sem Scc.Sem.X64 Scc.Cert.WideX64
open Spike.Lib (Region FrameRun)
open Spike.Lib.Consumer1 Spike.Lib.X64Consumer Spike.Lib.X64ConsumerS Spike.Lib.X64ConsumerA
open Spike.Lib.X64 (BlkW ND okBlk cellOff FStable AI CodeAt classify arun)
open Spike.Lib.X64.Rt (InstOk)
open Spike.Lib.X64.AllocG (dumN)
open Spike.Lib.X64.Flow.Ret0 (StackOff)
open Spike.Lib.X64.WriteAb (Ab)
open Spike.Lib.LowerNode (FrOk2 ZBad SlotRepAt)

section K2

variable {exe : _root_.Executable} [Kraken.Executable.ValidLayout exe] {endPc : Int64}
  {cells : List (Directive × Nat)} {lab : Label → Int64} {μ : Marks} {own : Own} {Tk : State → Prop}
  {K : State → State → Prop} {okPc : Nat → Bool} {ph : Nat → Nat} {Λ : Scc.Sem.Layout} {rS : Range}
  {R : Region} {F : MachineData → Prop} {fr : Scc.Emit.X64.Frame} {fp ra : BitVec 64}
/-- **A `KindT` block of `CdCLE` keeps the write abort's phase**
(`blkW_abSt_posR` at `hret_kindT`): at a node with the frame's offsets
whose controls have the saved pair (`hfj`), every fall-through a position
off the write abort (`posOff_fall_subCdLE`), the `ret`'s target the saved
`ra`, a position off the write abort (`hraP`), and every label a `jmp`,
`jcc` or `call` of the block goes to one (`hTg`). -/
theorem blkW_abSt_kT {kp : Nat} (hI : InstOk exe endPc cells lab μ own Tk K okPc ph kp)
    (hpr : Scc.Cert.Rt.X64.Print.printIn cells = true) (habt : Scc.Cert.Rt.X64.Abort.abortIn cells = true)
    (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31) (hR : R.OK) (hlo : R.lo ≤ -(fr.size : Int)) (hhi : 16 ≤ R.hi)
    {n : ND} (hno : n.o = oB fr) (hfj : ∀ σ c, n.J σ c → FrJ fp ra σ.slot) {blk : List (Directive × Nat)}
    (hk : KindT fr blk) (hcd : SubCd (CdCLE cells okPc ph lab (Int64.ofBitVec ra)) n.pc blk)
    (hraP : PosOff cells lab (Int64.ofBitVec ra))
    (hTg : ∀ k (hk : k < blk.length) L,
      (classify blk[k].1 = some (.jmp L) ∨ classify blk[k].1 = some (.call L) ∨
        ∃ cc, classify blk[k].1 = some (.jcc cc L)) → PosOff cells lab (lab L)) :
    BlkW (fun s _ => AbSt μ (Ab lab) s) (fun _ _ => False) exe endPc R F n blk := by
  have hcd' := hcd
  obtain ⟨pc0, pre, post, ⟨hc0, -⟩, hpc⟩ := hcd'
  obtain ⟨-, hat, hrun⟩ := CdCQ.sub hc0 hpc
  have hok : okBlk (-(fr.size : Int)) 16 n.o blk = true := hno ▸ okBlk_kindT hf h1 hk
  have hph := Scc.Cert.Ph1X64.blkPh_of_runPhB (xs := []) (zs := []) (by simpa using hrun)
    (classify_of_okBlk hok)
  simp only [List.nil_append, List.append_nil, List.length_nil] at hph
  rw [show cellOff blk 0 = 0 by simp [cellOff], show Int64.ofNat 0 = 0 from rfl, Int64.add_zero] at hph
  have hA1 : ∀ pc b, At1Q (fun L => L ∉ Spike.Lib.X64.AllocG.abLabs ∧ WcL L) cells lab pc b →
      ∀ s : State, s.exe = exe → s.endPc = endPc → CodeAt s pc b := by
    rintro _ _ ⟨L, j, off, -, hpc', hb⟩ s hs hn
    have := Scc.Cert.Rt.X64.codeAt_blockAt_lays hI.lays hs (hn.trans hI.endOk) hb
    rwa [hI.labOk, hpc'] at this
  have hcode : ∀ s : State, s.exe = exe → s.endPc = endPc → CodeAt s n.pc blk := by
    rcases hat with h | ⟨b1, b2, rfl, ha1, ha2⟩
    · exact hA1 _ _ h
    · exact fun s hs hn => Spike.Lib.X64.CodeAt.append (hA1 _ _ ha1 s hs hn) (hA1 _ _ ha2 s hs hn)
  refine blkW_abSt_posR hI hpr habt hcode hok hR hlo (by omega) hph (hret_kindT hf h1 hno hfj hk) ?_
  intro σ c hJ k hkl a ha t ht
  refine .inl ?_
  have hfall := fun (hj : ∀ L, a ≠ .jmp L) (hr : a ≠ .ret) => posOff_fall_subCdLE hcd hkl ha hj hr
  cases a with
  | jmp L =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hTg k hkl L (.inl ha)
  | call L =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hTg k hkl L (.inr (.inl ha))
  | jcc cc L =>
    simp only [aiTgts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hTg k hkl L (.inr (.inr ⟨cc, ha⟩))
    · exact hfall (fun _ h => nomatch h) (fun h => nomatch h)
  | ret =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hraP
  | ld _ _ _ =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hfall (fun _ h => nomatch h) (fun h => nomatch h)
  | st _ _ _ =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hfall (fun _ h => nomatch h) (fun h => nomatch h)
  | push _ =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hfall (fun _ h => nomatch h) (fun h => nomatch h)
  | pop _ =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hfall (fun _ h => nomatch h) (fun h => nomatch h)
  | reg _ _ =>
    simp only [aiTgts, List.mem_singleton] at ht
    exact ht ▸ hfall (fun _ h => nomatch h) (fun h => nomatch h)

variable {p : Prog} {rd : TermRun.Word → Prop} {G : Loc → Val → Prop} {ar : Arena} {J : InvS}
  {Dt Ab' : State → Prop} {lbl : Lbl} {lsize : Lsize} {fs : List TermRun.Frame}

/-- **A `KindT` block of the code inside `W2`** at the frames `fs`
(`BlkW.w2` at `blkW_sfacts_kT`, as `blkW_w2BP` but `ret`s allowed): at a
node with the frame's offsets whose controls have the saved pair (`hfj`),
its abort phase (`hab`), placement (`hP`) and controls (`hJ`) given. -/
theorem blkW_w2KT {kp : Nat} (hI : InstOk exe endPc cells lab μ own Tk K okPc ph kp)
    (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    (hR : R.OK) (hR8 : R.base.toNat % 8 = 0) (hlo : R.lo ≤ -(fr.size : Int)) (hhi : 16 ≤ R.hi)
    (hl : R.lo % 8 = 0) (hh : R.hi % 8 = 0) (hsub : rS.Sub Λ.stackPool) (hfit : rS.lo + rS.size ≤ 2 ^ 64)
    (hFO : ∀ m, F m → StackOff rS R m) (hp : ProgNoS ZBad p) {n : ND} (hno : n.o = oB fr)
    (hfj : ∀ σ c, n.J σ c → FrJ fp ra σ.slot) {blk : List (Directive × Nat)} (hk : KindT fr blk)
    (hcd : SubCd (CdC cells okPc ph lab (Int64.ofBitVec ra)) n.pc blk)
    (hab : BlkW (fun s _ => AbSt μ Ab' s) (fun _ _ => False) exe endPc R F n blk)
    (hP : BlkW (fun s c => PlacedS Λ lbl s c fs) (fun _ _ => False) exe endPc R F n blk)
    (hJ : ∀ σ c, n.J σ c → (fs = [] → ∀ a, c.term ≠ .ret a) ∧ FrOk2 c fs) :
    BlkW (fun s c => W2 Λ μ p rd G own rS Tk ar J Dt Ab' lbl lsize s c fs) K exe endPc R F n blk := by
  have hS := blkW_sfacts_kT (lbl := lbl) hI hf h1 hR hR8 hlo hhi hl hh hsub hfit hFO hno hfj hk hcd
  have hok : okBlk (-(fr.size : Int)) 16 n.o blk = true := hno ▸ okBlk_kindT hf h1 hk
  obtain ⟨pc0, pre, post, hc0, hpc⟩ := hcd
  obtain ⟨-, hat, -⟩ := CdCQ.sub hc0 hpc
  have hA1 : ∀ pc b, At1Q (fun _ => True) cells lab pc b →
      ∀ s : State, s.exe = exe → s.endPc = endPc → CodeAt s pc b := by
    rintro _ _ ⟨L, j, off, -, hpc', hb⟩ s hs hn
    have := Scc.Cert.Rt.X64.codeAt_blockAt_lays hI.lays hs (hn.trans hI.endOk) hb
    rwa [hI.labOk, hpc'] at this
  have hcode : ∀ s : State, s.exe = exe → s.endPc = endPc → CodeAt s n.pc blk := by
    rcases hat with h | ⟨b1, b2, rfl, ha1, ha2⟩
    · exact hA1 _ _ h
    · exact fun s hs hn => Spike.Lib.X64.CodeAt.append (hA1 _ _ ha1 s hs hn) (hA1 _ _ ha2 s hs hn)
  have hW : BlkW (fun s _ => ∀ L, ¬ WrAt s L) (fun _ _ => False) exe endPc R F n blk :=
    blkW_noWr' hcode hok hR hlo (by omega)
  have hWN : BlkW (fun s _ => (∀ L, ¬ WrAt s L) ∧ abi.atSys s = false) (fun _ _ => False) exe endPc R F n blk :=
    Spike.Lib.X64.AllocG.BlkW.imp hW (blkW_noSys' hcode hok) fun _ _ h1 h2 => ⟨h1, h2⟩
  have hPW : BlkW (fun s c => PlacedS Λ lbl s c fs ∧ (∀ L, ¬ WrAt s L) ∧ abi.atSys s = false)
      (fun _ _ => False) exe endPc R F n blk :=
    Spike.Lib.X64.AllocG.BlkW.imp hP hWN fun _ _ h1 h2 => ⟨h1, h2⟩
  refine BlkW.w2 hp hS ?_ hJ
  exact Spike.Lib.X64.AllocG.BlkW.imp hab hPW fun s c h1 h2 =>
    ⟨h1, h2.1, fun _ _ _ _ => wrOkA_of_noWr h2.2.1, fun h => absurd h (by rw [h2.2.2]; decide)⟩

/-- **A context's body blocks inside `W2`** (`CxBlk2`'s `hW`, `hWp`
unfolded, at `W2`, the write abort `Ab lab` and the immediates `Λ.imms`):
every `KindT` block of a code predicate `Cd` inside `CdCLE` at the saved
`ra` (`hCd`), at a body node and at a checked `+`'s pending store
(`blkW_w2KT` at `blkW_abSt_kT`, the placement `blkW_placedS` /
`blkW_placedS_upd`, the slots inside the frame `rsOf_bounds`), the node's
term no bare `ret` at no frames (the guard), `FrOk2` from the ghost's
(`hG0F`) along the local run. -/
theorem cxBlkT_ofW2 {kp : Nat} (hI : InstOk exe endPc cells lab μ own Tk K okPc ph kp)
    (hpr : Scc.Cert.Rt.X64.Print.printIn cells = true) (habt : Scc.Cert.Rt.X64.Abort.abortIn cells = true)
    (hp : ProgNoS ZBad p) (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    (hFS : FStable R F) (hR : R.OK) (hR8 : R.base.toNat % 8 = 0) (hlo : R.lo ≤ -(fr.size : Int))
    (hhi : 16 ≤ R.hi) (hl : R.lo % 8 = 0) (hh : R.hi % 8 = 0) (hsub : rS.Sub Λ.stackPool)
    (hfit : rS.lo + rS.size ≤ 2 ^ 64) (hFO : ∀ m, F m → StackOff rS R m)
    (hfp : ∀ s : State, F s.st.1 → ∃ B, FramesPlacedInI Λ lbl s fs B)
    {G0 : Ctl → Prop} (hG0F : ∀ c0, G0 c0 → FrOk2 c0 fs)
    {Cd : Int64 → List (Directive × Nat) → Prop}
    (hCd : ∀ pc blk, Cd pc blk → CdCLE cells okPc ph lab (Int64.ofBitVec ra) pc blk)
    (hraP : PosOff cells lab (Int64.ofBitVec ra))
    (hTg : ∀ pc blk, SubCd Cd pc blk → KindT fr blk → ∀ k (hk : k < blk.length) L,
      (classify blk[k].1 = some (.jmp L) ∨ classify blk[k].1 = some (.call L) ∨
        ∃ cc, classify blk[k].1 = some (.jcc cc L)) → PosOff cells lab (lab L)) :
    (∀ c0, G0 c0 → ∀ pc t s lits cs bufs blk, SubCd Cd pc blk → KindT fr blk →
      (fs = [] → ∀ a, t ≠ .ret a) →
      BlkW (fun s c => W2 Λ μ p rd G own rS Tk ar J Dt (Ab lab) lbl lsize s c fs) K exe endPc R F
        (bodyN2 p lbl lsize Λ.imms fr fp ra c0 pc t s lits cs bufs) blk) ∧
    (∀ c0, G0 c0 → ∀ pc t s lits cs bufs k blk, SubCd Cd pc blk → KindT fr blk → blk.length ≤ 1 →
      (fs = [] → ∀ a, t ≠ .ret a) →
      BlkW (fun s c => W2 Λ μ p rd G own rS Tk ar J Dt (Ab lab) lbl lsize s c fs) K exe endPc R F
        (pendN2 p lbl lsize Λ.imms fr fp ra c0 pc t s lits cs bufs k) blk) := by
  have hrs : ∀ r k, rsOf fr r = some k → R.Off k := fun r k hr => by
    obtain ⟨h1, h2, h3⟩ := rsOf_bounds hf hr
    exact ⟨h2, by omega, by omega⟩
  refine ⟨fun c0 hg pc t s lits cs bufs blk hcd hk hg' => ?_,
    fun c0 hg pc t s lits cs bufs k blk hcd hk hb1 hg' => ?_⟩
  · have hcdE := hcd.mono hCd
    refine blkW_w2KT (n := bodyN2 p lbl lsize Λ.imms fr fp ra c0 pc t s lits cs bufs)
      hI hf h1 hR hR8 hlo hhi hl hh hsub hfit hFO hp rfl (fun _ _ h => h.2.1) hk
      (hcdE.mono fun _ _ h => h.toCdC)
      (blkW_abSt_kT (n := bodyN2 p lbl lsize Λ.imms fr fp ra c0 pc t s lits cs bufs)
        hI hpr habt hf h1 hR hlo hhi rfl (fun _ _ h => h.2.1) hk hcdE hraP (hTg _ _ hcd hk))
      (blkW_placedS hFS slotRepAt_bodyN2 hrs hfp (noSlotWr_kindT hk)) fun σ c h => ?_
    obtain ⟨⟨L, sm, B, c', hr, hj, -⟩, -, hc0, -⟩ := h
    exact ⟨fun h0 => noRet_of_run hr (by rw [hj.1]; exact hg' h0),
      Spike.Lib.LowerNode.FrOk2.run hp (FrameRun.ofLocal hc0 fs) (hG0F c0 hg)⟩
  · have hcdE := hcd.mono hCd
    refine blkW_w2KT (n := pendN2 p lbl lsize Λ.imms fr fp ra c0 pc t s lits cs bufs k)
      hI hf h1 hR hR8 hlo hhi hl hh hsub hfit hFO hp rfl (fun _ _ h => h.2.1) hk
      (hcdE.mono fun _ _ h => h.toCdC)
      (blkW_abSt_kT (n := pendN2 p lbl lsize Λ.imms fr fp ra c0 pc t s lits cs bufs k)
        hI hpr habt hf h1 hR hlo hhi rfl (fun _ _ h => h.2.1) hk hcdE hraP (hTg _ _ hcd hk))
      (blkW_placedS_upd hFS hb1 slotRepAt_pendN2 hrs hfp) fun σ c h => ?_
    obtain ⟨⟨L, sm, B, c', hr, hj, -⟩, -, hc0, -⟩ := h
    exact ⟨fun h0 => noRet_of_run hr (by rw [hj.1]; exact hg' h0),
      Spike.Lib.LowerNode.FrOk2.run hp (FrameRun.ofLocal hc0 fs) (hG0F c0 hg)⟩


end K2

section T

open Kraken Kraken.Promising Kraken.Promising.X64
open Spike.Lib.X64 (AI classify)
open Scc.Emit.X64 (Item i64 i32 xm xr or_ oi rel mem)
open Scc.Cert.Rt.X64 (labelIdx run blockAt labelIdx_spec)
open Spike.Lib.X64.AllocG (abLabs)
/-! ## `hTg` from the check -/

/-- **A construct's block of a code predicate inside `CdCLE` jumps to
positions off the write abort** (`cxBlkT_ofW2`'s `hTg`), the cells passing
`tgOkB`: the block is in the run of a user function's label `L0` none of the
write abort's (`CdCL`, `blockAt`), whose `jmp`s and `jcc`s go to checked
targets (`posOff_of_tgtOkB`); it has no `call` (`noCall_kindT`). -/
theorem hTg_of_tgOkBT {cells : List (Directive × Nat)} (hc : tgOkB cells = true) {okPc : Nat → Bool}
    {ph : Nat → Nat} {lab : Label → Int64} {ra : Int64} {fr : Scc.Emit.X64.Frame}
    {Cd : Int64 → List (Directive × Nat) → Prop} (hCd : ∀ pc blk, Cd pc blk → CdCLE cells okPc ph lab ra pc blk)
    (lab' : Label → Int64) :
    ∀ pc blk, SubCd Cd pc blk → KindT fr blk → ∀ k (hk : k < blk.length) L,
      (classify blk[k].1 = some (.jmp L) ∨ classify blk[k].1 = some (.call L) ∨
        ∃ cc, classify blk[k].1 = some (.jcc cc L)) → PosOff cells lab' (lab' L) := by
  intro pc blk hsub hk k hkl L hj
  obtain ⟨pc0, pre, post, hcd, -⟩ := hsub
  obtain ⟨⟨-, hat, -⟩, -⟩ := hCd _ _ hcd
  have h1 : blk[k] ∈ pre ++ blk ++ post :=
    List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hkl))
  -- the piece holding the block's `k`th cell, after a label off `abLabs` (P5: one of two)
  obtain ⟨L0, j, off, X, ⟨hL0, hW⟩, hb, h1⟩ : ∃ L0 j off X, (L0 ∉ abLabs ∧ WcL L0) ∧
      blockAt cells L0 j off X = true ∧ blk[k] ∈ X := by
    rcases hat with ⟨L0, j, off, hQ, -, hb⟩ | ⟨b1, b2, e, ⟨L1, j1, o1, hQ1, -, hb1⟩, ⟨L2, j2, o2, hQ2, -, hb2⟩⟩
    · exact ⟨L0, j, off, _, hQ, hb, h1⟩
    · rw [e] at h1
      rcases List.mem_append.mp h1 with h | h
      · exact ⟨L1, j1, o1, _, hQ1, hb1, h⟩
      · exact ⟨L2, j2, o2, _, hQ2, hb2, h⟩
  simp only [blockAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  obtain ⟨⟨hl, -⟩, hb⟩ := hb
  -- the block's `k`th cell is in `L0`'s run
  have hmem : blk[k] ∈ run cells L0 := by
    rw [← hb] at h1
    exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
  -- `label L0` is a cell
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨⟨z, hz⟩, -⟩ := labelIdx_spec hn
  have hcell := List.all_eq_true.mp hc _ (List.mem_of_getElem? hz)
  simp only [hW, hL0, not_false_eq_true, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at hcell
  have ht := List.all_eq_true.mp hcell _ hmem
  rcases hj with hj | hj | ⟨cc, hj⟩
  · rw [hj] at ht; exact posOff_of_tgtOkB ht lab'
  · exact absurd hj (noCall_kindT hk hkl L)
  · rw [hj] at ht; exact posOff_of_tgtOkB ht lab'

end T


end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.okBlk_kindT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.okBlk_kindT

/-- info: 'Spike.Lib.LowerX64.hret_kindT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.hret_kindT

/-- info: 'Spike.Lib.LowerX64.noSlotWr_kindT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.noSlotWr_kindT

/-- info: 'Spike.Lib.LowerX64.noCall_kindT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.noCall_kindT

/-- info: 'Spike.Lib.LowerX64.blkW_sfacts_kT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.blkW_sfacts_kT

/-- info: 'Spike.Lib.LowerX64.blkW_abSt_kT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.blkW_abSt_kT

/-- info: 'Spike.Lib.LowerX64.blkW_w2KT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.blkW_w2KT

/-- info: 'Spike.Lib.LowerX64.cxBlkT_ofW2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.cxBlkT_ofW2

/-- info: 'Spike.Lib.LowerX64.hTg_of_tgOkBT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.hTg_of_tgOkBT
