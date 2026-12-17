/-
**The branch-target check with gaps from a local invariant** (AArch64): the
twin of `Spike/Lib/LowerA64/G1TgSeg.lean` at `tgOkB2`
(`Spike/Lib/LowerA64/UserTgt2.lean`): a direct branch of a user run goes to a
user label of the program, as there, or to a target `Tg` known to pass
`tgtOkB2` (a tail call's callee's name, from the placement check).

- `TgInvAt2`, `TgInv2`, `run_ne_nil_of_tgInv2`, `tgOkB2_of_tgInv2`;
- `UserPart2`, `PartOk2`, `PartOk.toPartOk2`, `tgInvAt_part2`, `tgInv2_of_parts`.
-/
import Spike.Lib.LowerA64.G1TgSeg
import Spike.Lib.LowerA64.UserTgt2

namespace Spike.Lib.LowerA64

open Kraken Kraken.Promising Kraken.Promising.AArch64
open Spike.Lib.A64.Flow (classify AI)
open Scc.Cert.Rt.A64 (labelIdx run isIns labelIdx_spec)
open Spike.Lib.A64.AllocG (abLabs)

/-! ## The local invariant -/

/-- **The local invariant at index `i`**: if the `i`th directive is a user
label (`wcL`, none of the write abort's), the next one is an instruction,
and every direct branch of the instructions after it (up to the next label
or data) goes to a user label of the program. -/
def TgInvAt2 (Tg : Label → Prop) (prog : List Directive) (i : Nat) : Prop :=
  ∀ L0, prog[i]? = some (.label L0) → wcL L0 = true → L0 ∉ abLabs →
    (∃ d, prog[i + 1]? = some d ∧ isIns d = true) ∧
    ∀ d ∈ (prog.drop (i + 1)).takeWhile isIns, ∀ T, dirTgt d = some T →
      (wcL T = true ∧ T ∉ abLabs ∧ Directive.label T ∈ prog) ∨ Tg T

/-- **The local invariant** at every index. -/
def TgInv2 (Tg : Label → Prop) (prog : List Directive) : Prop := ∀ i, TgInvAt2 Tg prog i

/-- **The run after a user label is nonempty** under the invariant. -/
theorem run_ne_nil_of_tgInv2 {Tg : Label → Prop} {prog : List Directive} (h : TgInv2 Tg prog) {T : Label}
    (hT : Directive.label T ∈ prog) (hw : wcL T = true) (hab : T ∉ abLabs) : run prog T ≠ [] := by
  obtain ⟨m, hm⟩ := labelIdx_of_mem hT
  obtain ⟨d, hd, hi⟩ := (h m T (labelIdx_spec hm).1 hw hab).1
  unfold run
  rw [hm]
  show List.takeWhile isIns (prog.drop (m + 1)) ≠ []
  have h0 : (prog.drop (m + 1))[0]? = some d := by rw [List.getElem?_drop]; simpa using hd
  cases hdrop : prog.drop (m + 1) with
  | nil => rw [hdrop] at h0; cases h0
  | cons x xs =>
    rw [hdrop] at h0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    rw [List.takeWhile_cons_of_pos hi]
    simp

/-- **The check from the local invariant.** -/
theorem tgOkB2_of_tgInv2 {Tg : Label → Prop} {prog : List Directive} (h : TgInv2 Tg prog)
    (hTg : ∀ T, Tg T → tgtOkB2 prog T = true) : tgOkB2 prog = true := by
  unfold tgOkB2 tgOkQB2
  refine List.all_eq_true.mpr fun d hd => ?_
  cases d with
  | label L0 =>
    show (!(wcL L0 && !abLabs.contains L0) || (run prog L0).all fun c => match dTgt (classify c) with
      | some L => tgtOkB2 prog L
      | none => true) = true
    cases hq : (wcL L0 && !abLabs.contains L0)
    · rfl
    · rw [Bool.not_true, Bool.false_or]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hq
      obtain ⟨n, hn⟩ := labelIdx_of_mem hd
      obtain ⟨-, hblk⟩ := h n L0 (labelIdx_spec hn).1 hq.1 hq.2
      refine List.all_eq_true.mpr fun c hc => ?_
      unfold run at hc
      rw [hn] at hc
      rw [dTgt_classify]
      split
      · next T hT =>
        rcases hblk c hc T hT with ⟨hw, hab, hmem⟩ | hT'
        · obtain ⟨m, hm⟩ := labelIdx_of_mem hmem
          have hne := run_ne_nil_of_tgInv2 h hmem hw hab
          refine tgtOkB2_of_tgtOkB ?_
          simp only [tgtOkB, hm, Option.isSome_some, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
            List.isEmpty_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not]
          exact ⟨hne, hab⟩
        · exact hTg T hT'
      · rfl
  | instr _ => rfl
  | byteArray _ => rfl
  | zeros _ => rfl

/-! ## The invariant from the segments -/

/-- **A user function's segment**: its name's label (no user label) then
a list in which every label is followed by an instruction, ending with an
instruction, every direct branch of it going to a user label of the list. -/
def UserPart2 (Tg : Label → Prop) (P : List Directive) : Prop :=
  ∃ name P', P = .label name :: P' ∧ wcL name = false ∧ labFollowed P' = true ∧
    (∀ d, P'.getLast? = some d → isIns d = true) ∧
    ∀ d ∈ P', ∀ T, dirTgt d = some T → (wcL T = true ∧ T ∉ abLabs ∧ Directive.label T ∈ P') ∨ Tg T

/-- **A segment of the output**: with no user label, or a user function's. -/
def PartOk2 (Tg : Label → Prop) (P : List Directive) : Prop :=
  (∀ L, Directive.label L ∈ P → wcL L = false) ∨ UserPart2 Tg P

/-- **The invariant at the indices of one segment**: the program is
`A ++ P ++ B`, `P` a segment (`PartOk`) and `B` empty or starting with a
label (or data). -/
theorem tgInvAt_part2 {Tg : Label → Prop} {prog A P B : List Directive} (hprog : prog = A ++ (P ++ B)) (hP : PartOk2 Tg P)
    (hB : ∀ b, B.head? = some b → isIns b = false) {i : Nat} (hi : i < P.length) :
    TgInvAt2 Tg prog (A.length + i) := by
  intro L0 hL0 hw hab
  have hPi : P[i]? = some (.label L0) := by
    rw [hprog, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi] at hL0
    exact hL0
  rcases hP with hno | ⟨name, P', rfl, hname, hfol, hlast, htg⟩
  · exact absurd hw (by rw [hno L0 (List.mem_of_getElem? hPi)]; decide)
  · cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Directive.label.injEq] at hPi
      subst hPi
      rw [hname] at hw
      cases hw
    | succ i =>
      simp only [List.getElem?_cons_succ] at hPi
      obtain ⟨d, hd, hdi⟩ := labFollowed_last_of_label hfol hlast hPi
      have hi1 : i + 1 < P'.length := (List.getElem?_eq_some_iff.mp hd).1
      have hd' : prog[A.length + (i + 1) + 1]? = some d := by
        rw [hprog, show A.length + (i + 1) + 1 = A.length + (i + 1 + 1) by omega,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp only [List.length_cons]; omega), List.getElem?_cons_succ]
        exact hd
      refine ⟨⟨d, hd', hdi⟩, fun c hc T hT => ?_⟩
      have hc' : c ∈ P'.drop (i + 1) := by
        rw [hprog, show A.length + (i + 1) + 1 = A.length + (i + 1 + 1) by omega,
          List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
          Nat.add_sub_cancel_left,
          List.drop_append_of_le_length (by simp only [List.length_cons]; omega), List.drop_succ_cons] at hc
        exact mem_takeWhile_append hB hc
      rcases htg c (List.mem_of_mem_drop hc') T hT with ⟨hwT, habT, hmemT⟩ | hT'
      · exact .inl ⟨hwT, habT, by rw [hprog]; simp [hmemT]⟩
      · exact .inr hT'

/-- **The invariant from the segments**: the program is a prefix `A` whose
indices pass, then segments each passing `PartOk` and each starting with a
label (or data, or empty). -/
theorem tgInv2_of_parts {Tg : Label → Prop} (prog : List Directive) :
    ∀ (A : List Directive) (parts : List (List Directive)), prog = A ++ parts.flatten →
      (∀ i, i < A.length → TgInvAt2 Tg prog i) → (∀ P ∈ parts, PartOk2 Tg P) →
      (∀ P ∈ parts, ∀ d, P.head? = some d → isIns d = false) → TgInv2 Tg prog
  | A, [], hprog, hA, _, _ => by
    intro i L0 hL0
    have hlen : prog.length = A.length := by rw [hprog]; simp
    exact hA i (hlen ▸ (List.getElem?_eq_some_iff.mp hL0).1) L0 hL0
  | A, P :: parts, hprog, hA, hok, hstart => by
    refine tgInv2_of_parts prog (A ++ P) parts (by rw [hprog, List.flatten_cons, List.append_assoc]) ?_
      (fun Q hQ => hok Q (List.mem_cons_of_mem _ hQ)) (fun Q hQ => hstart Q (List.mem_cons_of_mem _ hQ))
    intro i hi
    rw [List.length_append] at hi
    by_cases hiA : i < A.length
    · exact hA i hiA
    · obtain ⟨j, rfl⟩ : ∃ j, i = A.length + j := ⟨i - A.length, by omega⟩
      refine tgInvAt_part2 (B := parts.flatten) (by rw [hprog, List.flatten_cons])
        (hok P (List.mem_cons_self ..)) ?_ (by omega)
      intro b hb
      obtain ⟨Q, hQ, hbQ⟩ : ∃ Q ∈ parts, Q.head? = some b := by
        clear hprog hA hok hstart hi hiA
        induction parts with
        | nil => simp at hb
        | cons Q qs ih =>
          rw [List.flatten_cons] at hb
          cases Q with
          | nil =>
            obtain ⟨Q', hQ', h⟩ := ih (by simpa using hb)
            exact ⟨Q', List.mem_cons_of_mem _ hQ', h⟩
          | cons q Q' => exact ⟨q :: Q', List.mem_cons_self .., by simpa using hb⟩
      exact hstart Q (List.mem_cons_of_mem _ hQ) b hbQ

/-- A segment of the old kind is one of the new. -/
theorem PartOk.toPartOk2 {Tg : Label → Prop} {P : List Directive} (h : PartOk P) : PartOk2 Tg P := by
  rcases h with h | ⟨name, P', hP, hn, hf, hl, ht⟩
  · exact .inl h
  · exact .inr ⟨name, P', hP, hn, hf, hl, fun d hd T hT => .inl (ht d hd T hT)⟩

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.tgOkB2_of_tgInv2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.tgOkB2_of_tgInv2

/-- info: 'Spike.Lib.LowerA64.tgInv2_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.tgInv2_of_parts
