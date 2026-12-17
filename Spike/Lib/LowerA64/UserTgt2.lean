/-
**The direct branch targets of the user code with tail calls, decided**
(AArch64): `tgOkB` (`Spike/Lib/LowerA64/UserTgt.lean`) asks that every
direct branch of a user run go to a label with a nonempty run; a tail call's
`b wc_g` goes to a function's name, whose label is followed at once by its
stack check's label (`allocOf`, `prologueIn`'s `labelGap … 0`), so its run
is empty and `tgOkB` fails. `tgtOkB2` lets a target pass also when its first
occurrence is followed at once (`labelGap … 0`) by the first occurrence of a
label with a nonempty run: in any layout of the program both labels have one
address (`label_labelGap`), so the target is a position off the write abort
all the same.

- `tgtOkB2`, `tgOkQB2`, `tgOkB2`: the checks with gaps;
- `tgtOkB2_of_tgtOkB`, `tgOkQB2_of_tgOkQB`: the old checks imply the new;
- `posOff_of_tgtOkB2`: a passing target is a position off the write abort
  (in a layout `Lays`);
- `tgtOkB2_of_prologueIn`: a function's name passes, from its prologue's
  placement (`prologueIn`) and a stack check label off the write abort;
- `tgtOkB2_of_tgOkQB2`, `hTg_of_tgOkQB2`, `hTg_of_tgOkB2`,
  `hTg_of_tgOkQBT2`, `hTg_of_tgOkBT2`: `cxBlk2_ofW2`'s and `cxBlkT_ofW2`'s
  `hTg` from the new check (at an `InstOk` layout's labels).
-/
import Spike.Lib.LowerA64.CxBlk3Of
import Spike.Lib.LowerA64.UserInj

namespace Spike.Lib.LowerA64

open Kraken Kraken.Promising Kraken.Promising.AArch64
open Spike.Lib.A64.Flow (AI classify okBlk AM)
open Scc.Cert.Rt.A64 (labelIdx run blockAt InRun labelIdx_spec labelGap Lays label_labelGap)
open Spike.Lib.A64.AllocG (abLabs)
open Scc.Emit.A64 Scc.Lower.InvA64

/-! ## The checks with gaps -/

/-- **A branch target passes with a gap**: it passes `tgtOkB`, or it is none
of the write abort's labels and its first occurrence is followed at once by
the first occurrence of a label `m` passing `tgtOkB`. -/
def tgtOkB2 (prog : List Directive) (L : Label) : Bool :=
  tgtOkB prog L ||
    (!abLabs.contains L && match labelIdx prog L with
      | some i => match prog[i + 1]? with
        | some (.label m) => labelGap prog L m 0 && tgtOkB prog m
        | _ => false
      | none => false)

/-- **Every direct branch of a checked run passes with a gap.** -/
def tgOkQB2 (q : Label → Bool) (prog : List Directive) : Bool :=
  prog.all fun d => match d with
    | .label L0 => !(q L0 && !abLabs.contains L0) ||
        (run prog L0).all fun c => match dTgt (classify c) with
          | some L => tgtOkB2 prog L
          | none => true
    | _ => true

/-- **The check with gaps at the user functions' runs** (`wcL`). -/
def tgOkB2 (prog : List Directive) : Bool := tgOkQB2 wcL prog

theorem tgtOkB2_of_tgtOkB {prog : List Directive} {L : Label} (h : tgtOkB prog L = true) :
    tgtOkB2 prog L = true := by
  simp [tgtOkB2, h]

/-- The old check implies the new. -/
theorem tgOkQB2_of_tgOkQB {q : Label → Bool} {prog : List Directive} (h : tgOkQB q prog = true) :
    tgOkQB2 q prog = true := by
  unfold tgOkQB2
  unfold tgOkQB at h
  refine List.all_eq_true.mpr fun d hd => ?_
  have h1 := List.all_eq_true.mp h d hd
  cases d with
  | label L0 =>
    simp only at h1 ⊢
    rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
    · rw [h2]; rfl
    · refine Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun c hc => ?_))
      have h3 := List.all_eq_true.mp h2 c hc
      split
      · next L hL => rw [hL] at h3; exact tgtOkB2_of_tgtOkB h3
      · rfl
  | instr _ => rfl
  | byteArray _ => rfl
  | zeros _ => rfl

/-- **A passing target is a position off the write abort** in a layout of
the program: at the gap's label `m`, whose address is the target's
(`label_labelGap` at gap `0`). -/
theorem posOff_of_tgtOkB2 {exe : _root_.Executable} [Kraken.Executable.ValidLayout exe] {prog : List Directive}
    {kp : Nat} (hp : Lays exe prog kp) {L : Label} (h : tgtOkB2 prog L = true) :
    PosOff prog (_root_.Executable.labels exe).label ((_root_.Executable.labels exe).label L) := by
  unfold tgtOkB2 at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact posOff_of_tgtOkB h _
  · simp only [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · split at h
      · next m _ =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hg, hm⟩ := h
        have e := label_labelGap hp hg
        rw [Spike.Lib.A64.Flow.ofNat4_zero] at e
        rw [← e]
        exact posOff_of_tgtOkB hm _
      · cases h
    · cases h

/-- **A function's name passes with a gap**, from its prologue's placement
(`prologueIn`: the name's label right before the stack check's, whose run
starts with the check's head) and a stack check label none of the write
abort's. -/
theorem tgtOkB2_of_prologueIn {prog : List Directive} {fn sc entry : Label} {Z lim : Int64} {L : Label}
    {ps : List (XReg × Int64)} (hin : Spike.Lib.A64.Flow.prologueIn prog fn sc entry Z lim L ps = true)
    (hsc : sc ∉ abLabs) (hfn : fn ∉ abLabs) : tgtOkB2 prog fn = true := by
  simp only [Spike.Lib.A64.Flow.prologueIn, Bool.and_eq_true] at hin
  obtain ⟨⟨⟨⟨⟨hgap, hb⟩, -⟩, -⟩, -⟩, -⟩ := hin
  obtain ⟨i, hi, hj⟩ := labelIdx_of_labelGap0 hgap
  have hsci : prog[i + 1]? = some (.label sc) := (labelIdx_spec hj).1
  have hm : tgtOkB prog sc = true := by
    simp only [blockAt, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hs, hrun⟩ := hb
    simp only [tgtOkB, hs, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.contains_eq_mem, decide_eq_false_iff_not]
    refine ⟨fun he => ?_, hsc⟩
    rw [he] at hrun
    simp [Spike.Lib.A64.Flow.chkHead] at hrun
  unfold tgtOkB2
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  refine ⟨hfn, ?_⟩
  rw [hi]
  simp only [hsci, hgap, hm, Bool.and_self]

/-! ## `cxBlk2_ofW2`'s and `cxBlkT_ofW2`'s `hTg` from the check with gaps -/

/-- **The direct targets of a block at a checked label pass with a gap.** -/
theorem tgtOkB2_of_tgOkQB2 {q : Label → Bool} {prog : List Directive} (hc : tgOkQB2 q prog = true) {L0 : Label}
    {j : Nat} {b : List Directive} (hb : blockAt prog L0 j b = true) (hq : q L0 = true) (hL0 : L0 ∉ abLabs)
    {k : Nat} (hk : k < b.length) {L : Label} (ht : dTgt (classify b[k]) = some L) : tgtOkB2 prog L = true := by
  simp only [blockAt, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hs, hrun⟩ := hb
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
  have hmem : Directive.label L0 ∈ prog := List.mem_of_getElem? (labelIdx_spec hi).1
  have hall := List.all_eq_true.mp hc _ hmem
  have hq' : (q L0 && !abLabs.contains L0) = true := by simp [hq, hL0]
  simp only [hq', Bool.not_true, Bool.false_or] at hall
  have hbk : b[k] ∈ run prog L0 := by
    have : b[k] ∈ ((run prog L0).drop j).take b.length := by rw [hrun]; exact List.getElem_mem hk
    exact List.mem_of_mem_drop (List.mem_of_mem_take this)
  have := List.all_eq_true.mp hall _ hbk
  rw [ht] at this
  exact this

variable {exe : _root_.Executable} [Kraken.Executable.ValidLayout exe] {endPc : Int64} {prog : List Directive}
  {lab : Label → Int64} {μ : Scc.Sem.Marks} {own : Spike.Lib.A64Consumer.Own}
  {Tk : State → Prop} {K : State → State → Prop} {okPc : Nat → Bool} {ph : Nat → Nat} {kp : Nat}

/-- **`cxBlk2_ofW2`'s `hTg` from the check with gaps** (`hTg_of_tgOkQB`'s
twin, at the labels `lab` of an `InstOk` layout). -/
theorem hTg_of_tgOkQB2 (hI : Spike.Lib.A64.Rt.InstOk exe endPc prog lab μ own Tk K okPc ph kp)
    {q : Label → Bool} (hc : tgOkQB2 q prog = true) {cx : FnCtx}
    (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0) {Cd : Int64 → List Directive → Prop}
    {labQ : Label → Int64}
    (hQ : ∀ pc blk, Cd pc blk → AtQ (fun L => q L = true ∧ L ∉ abLabs) prog labQ pc blk) :
    ∀ pc blk, SubCd Cd pc blk → Kind2 cx blk → ∀ k (hk : k < blk.length) L,
      (classify blk[k] = some (.b L) ∨ classify blk[k] = some (.bl L) ∨
        (∃ cc, classify blk[k] = some (.bcond cc L)) ∨ (∃ t, classify blk[k] = some (.cbz t L)) ∨
        ∃ t, classify blk[k] = some (.cbnz t L)) → PosOff prog lab (lab L) := by
  rintro pc blk ⟨pc0, pre, suf, hcd, -⟩ hk k hkl L ht
  rw [← hI.labOk]
  have hkl' : pre.length + k < (pre ++ blk ++ suf).length := by simp; omega
  have he : (pre ++ blk ++ suf)[pre.length + k] = blk[k] := by
    simp [hkl]
  have hd : dTgt (classify blk[k]) = some L := by
    rcases ht with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp only [h, dTgt]
    exact absurd h (noBl_kind2 hf h1 h16 hk k hkl L)
  rw [← he] at hd
  generalize pre ++ blk ++ suf = W at hcd hkl' hd
  rcases hQ _ _ hcd with ⟨L0, j, ⟨hq, hL0⟩, -, hb⟩ | ⟨b1, b2, rfl, ⟨L1, j1, ⟨hq1, hL1⟩, -, hb1⟩,
    ⟨L2, j2, ⟨hq2, hL2⟩, -, hb2⟩⟩
  · exact posOff_of_tgtOkB2 hI.lays (tgtOkB2_of_tgOkQB2 hc hb hq hL0 hkl' hd)
  · by_cases hi : pre.length + k < b1.length
    · rw [List.getElem_append_left hi] at hd
      exact posOff_of_tgtOkB2 hI.lays (tgtOkB2_of_tgOkQB2 hc hb1 hq1 hL1 hi hd)
    · have hi2 : pre.length + k - b1.length < b2.length := by simp at hkl'; omega
      rw [List.getElem_append_right (by omega)] at hd
      exact posOff_of_tgtOkB2 hI.lays (tgtOkB2_of_tgOkQB2 hc hb2 hq2 hL2 hi2 hd)

/-- **`cxBlk2_ofW2`'s `hTg` from `tgOkB2`** at a code predicate of pieces
at `CdCLE` (`hTg_of_tgOkB`'s twin). -/
theorem hTg_of_tgOkB2 (hI : Spike.Lib.A64.Rt.InstOk exe endPc prog lab μ own Tk K okPc ph kp)
    (hc : tgOkB2 prog = true) {cx : FnCtx}
    (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0) {Cd : Int64 → List Directive → Prop}
    {okPc' : Nat → Bool} {ph' : Nat → Nat} {lab' : Label → Int64} {ra : Int64}
    (hCd : ∀ pc blk, Cd pc blk → CdCLE prog okPc' ph' lab' ra pc blk) :
    ∀ pc blk, SubCd Cd pc blk → Kind2 cx blk → ∀ k (hk : k < blk.length) L,
      (classify blk[k] = some (.b L) ∨ classify blk[k] = some (.bl L) ∨
        (∃ cc, classify blk[k] = some (.bcond cc L)) ∨ (∃ t, classify blk[k] = some (.cbz t L)) ∨
        ∃ t, classify blk[k] = some (.cbnz t L)) → PosOff prog lab (lab L) :=
  hTg_of_tgOkQB2 hI hc hf h1 h16 (fun pc blk h =>
    (hCd pc blk h).1.2.1.mono fun _ ⟨hL, hW⟩ => ⟨hW, hL⟩)

/-- **`cxBlkT_ofW2`'s `hTg` from the check with gaps** (`hTg_of_tgOkQBT`'s
twin, at the labels `lab` of an `InstOk` layout). -/
theorem hTg_of_tgOkQBT2 (hI : Spike.Lib.A64.Rt.InstOk exe endPc prog lab μ own Tk K okPc ph kp)
    {q : Label → Bool} (hc : tgOkQB2 q prog = true) {cx : FnCtx}
    (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0) {Cd : Int64 → List Directive → Prop}
    {labQ : Label → Int64}
    (hQ : ∀ pc blk, Cd pc blk → AtQ (fun L => q L = true ∧ L ∉ abLabs) prog labQ pc blk) :
    ∀ pc blk, SubCd Cd pc blk → KindT cx blk → ∀ k (hk : k < blk.length) L,
      (classify blk[k] = some (.b L) ∨ classify blk[k] = some (.bl L) ∨
        (∃ cc, classify blk[k] = some (.bcond cc L)) ∨ (∃ t, classify blk[k] = some (.cbz t L)) ∨
        ∃ t, classify blk[k] = some (.cbnz t L)) → PosOff prog lab (lab L) := by
  rintro pc blk ⟨pc0, pre, suf, hcd, -⟩ hk k hkl L ht
  rw [← hI.labOk]
  have hkl' : pre.length + k < (pre ++ blk ++ suf).length := by simp; omega
  have he : (pre ++ blk ++ suf)[pre.length + k] = blk[k] := by
    simp [hkl]
  have hd : dTgt (classify blk[k]) = some L := by
    rcases ht with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp only [h, dTgt]
    exact absurd h (noBl_kindT hf h1 h16 hk k hkl L)
  rw [← he] at hd
  generalize pre ++ blk ++ suf = W at hcd hkl' hd
  rcases hQ _ _ hcd with ⟨L0, j, ⟨hq, hL0⟩, -, hb⟩ | ⟨b1, b2, rfl, ⟨L1, j1, ⟨hq1, hL1⟩, -, hb1⟩,
    ⟨L2, j2, ⟨hq2, hL2⟩, -, hb2⟩⟩
  · exact posOff_of_tgtOkB2 hI.lays (tgtOkB2_of_tgOkQB2 hc hb hq hL0 hkl' hd)
  · by_cases hi : pre.length + k < b1.length
    · rw [List.getElem_append_left hi] at hd
      exact posOff_of_tgtOkB2 hI.lays (tgtOkB2_of_tgOkQB2 hc hb1 hq1 hL1 hi hd)
    · have hi2 : pre.length + k - b1.length < b2.length := by simp at hkl'; omega
      rw [List.getElem_append_right (by omega)] at hd
      exact posOff_of_tgtOkB2 hI.lays (tgtOkB2_of_tgOkQB2 hc hb2 hq2 hL2 hi2 hd)

/-- **`cxBlkT_ofW2`'s `hTg` from `tgOkB2`** at a code predicate of pieces
at `CdCLE` (`hTg_of_tgOkBT`'s twin). -/
theorem hTg_of_tgOkBT2 (hI : Spike.Lib.A64.Rt.InstOk exe endPc prog lab μ own Tk K okPc ph kp)
    (hc : tgOkB2 prog = true) {cx : FnCtx}
    (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0) {Cd : Int64 → List Directive → Prop}
    {okPc' : Nat → Bool} {ph' : Nat → Nat} {lab' : Label → Int64} {ra : Int64}
    (hCd : ∀ pc blk, Cd pc blk → CdCLE prog okPc' ph' lab' ra pc blk) :
    ∀ pc blk, SubCd Cd pc blk → KindT cx blk → ∀ k (hk : k < blk.length) L,
      (classify blk[k] = some (.b L) ∨ classify blk[k] = some (.bl L) ∨
        (∃ cc, classify blk[k] = some (.bcond cc L)) ∨ (∃ t, classify blk[k] = some (.cbz t L)) ∨
        ∃ t, classify blk[k] = some (.cbnz t L)) → PosOff prog lab (lab L) :=
  hTg_of_tgOkQBT2 hI hc hf h1 h16 (fun pc blk h =>
    (hCd pc blk h).1.2.1.mono fun _ ⟨hL, hW⟩ => ⟨hW, hL⟩)

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.posOff_of_tgtOkB2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.posOff_of_tgtOkB2

/-- info: 'Spike.Lib.LowerA64.tgtOkB2_of_prologueIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.tgtOkB2_of_prologueIn

/-- info: 'Spike.Lib.LowerA64.hTg_of_tgOkBT2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.hTg_of_tgOkBT2

/-- info: 'Spike.Lib.LowerA64.hTg_of_tgOkB2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.hTg_of_tgOkB2
