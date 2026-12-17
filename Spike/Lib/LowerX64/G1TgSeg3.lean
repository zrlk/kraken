/-
**The branch-target check with tail calls** (x86-64): `G1TgSeg`'s local
invariant (`TgInv`) lets a direct jump go to a user label of the program
only; a tail call of an `Accepted3a` program jumps to its callee's name
(`wc_g`, `UsrN`), which is no user label. `TgInv3` lets a direct jump of a
user run go, besides, to a label of the program every occurrence of which is
followed by a non-label (`LabFol`): whichever occurrence is the first, its run
is nonempty.

The invariant follows from the segments (`tgInv3_of_parts`): a prefix and
segments with no user label nor user name (`NoUW`: the header, the runtime's
functions and the tail, by their names), or user functions' (`UserPart3`):
`UserPart`, its name followed by a non-label, its direct jumps going to user
labels of its own or to targets `Tg` that are user names of the program.
Every label of a user function's segment is followed by a non-label, so every
occurrence of a user name is.

- `UsrN`, `LabFol`, `TgInvAt3`, `TgInv3`, `tgOkB_of_tgInv3`;
- `NoUW`, `UserPart3`, `PartOk3`, `idx_of_parts`, `tgInv3_of_parts`.
-/
import Spike.Lib.LowerX64.G1TgSeg

namespace Spike.Lib.LowerX64

open Kraken
open Spike.Lib.X64 (AI classify classify_sound)
open Scc.Cert.Rt.X64 (labelIdx run labelIdx_spec)
open Spike.Lib.X64.AllocG (abLabs)

/-! ## The invariant -/

/-- **A user name**: it starts `wc_` (`Scc.Lower.Names.user`). -/
def UsrN (L : Label) : Prop := L.toList.take 3 = "wc_".toList

/-- **Every occurrence of the label `T` is followed by a non-label.** -/
def LabFol (prog : List Directive) (T : Label) : Prop :=
  ∀ j, prog[j]? = some (.label T) → ∃ d, prog[j + 1]? = some d ∧ nLab d = true

/-- **The local invariant at index `i`, with tail calls**: `TgInvAt`, each
direct jump of the run going to a label of the program none of the write
abort's, a user label or one every occurrence of which is followed by a
non-label. -/
def TgInvAt3 (prog : List Directive) (i : Nat) : Prop :=
  ∀ L0, prog[i]? = some (.label L0) → WcL L0 → L0 ∉ abLabs →
    (∃ d, prog[i + 1]? = some d ∧ nLab d = true) ∧
    ∀ d ∈ (prog.drop (i + 1)).takeWhile nLab, ∀ T, dirTgt d = some T →
      T ∉ abLabs ∧ Directive.label T ∈ prog ∧ (WcL T ∨ LabFol prog T)

/-- **The local invariant with tail calls** at every index. -/
def TgInv3 (prog : List Directive) : Prop := ∀ i, TgInvAt3 prog i

/-- **The run after a label is nonempty** where its first occurrence is
followed by a non-label. -/
theorem run_ne_nil_of_next {cells : List (Directive × Nat)} {T : Label}
    (hT : Directive.label T ∈ cells.map (·.1))
    (hn : ∀ m, (cells.map (·.1))[m]? = some (.label T) → ∃ d, (cells.map (·.1))[m + 1]? = some d ∧ nLab d = true) :
    run cells T ≠ [] := by
  obtain ⟨m, hm⟩ := labelIdx_of_mem hT
  obtain ⟨⟨z, hz⟩, -⟩ := labelIdx_spec hm
  obtain ⟨d, hd, hi⟩ := hn m (getElem?_map_fst hz)
  unfold run
  rw [hm]
  intro he
  have he' := congrArg (List.map (·.1)) he
  rw [run_map] at he'
  have h0 : ((cells.map (·.1)).drop (m + 1))[0]? = some d := by rw [List.getElem?_drop]; simpa using hd
  cases hdrop : (cells.map (·.1)).drop (m + 1) with
  | nil => rw [hdrop] at h0; cases h0
  | cons x xs =>
    rw [hdrop] at h0 he'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    rw [List.takeWhile_cons_of_pos hi] at he'
    cases he'

/-- **The check from the local invariant with tail calls.** -/
theorem tgOkB_of_tgInv3 {cells : List (Directive × Nat)} (h : TgInv3 (cells.map (·.1))) : tgOkB cells = true := by
  unfold tgOkB
  refine List.all_eq_true.mpr fun c hc => ?_
  obtain ⟨d, z⟩ := c
  cases d with
  | label L0 =>
    show (!(decide (WcL L0) && decide (L0 ∉ abLabs)) || (run cells L0).all fun c' =>
      match classify c'.1 with
      | some (.jmp L) => tgtOkB cells L
      | some (.jcc _ L) => tgtOkB cells L
      | _ => true) = true
    by_cases hq : WcL L0 ∧ L0 ∉ abLabs
    · rw [decide_eq_true hq.1, decide_eq_true hq.2, Bool.and_true, Bool.not_true, Bool.false_or]
      have hd : Directive.label L0 ∈ cells.map (·.1) := List.mem_map.mpr ⟨_, hc, rfl⟩
      obtain ⟨n, hn⟩ := labelIdx_of_mem hd
      obtain ⟨⟨z0, hz0⟩, -⟩ := labelIdx_spec hn
      obtain ⟨-, hblk⟩ := h n L0 (getElem?_map_fst hz0) hq.1 hq.2
      refine List.all_eq_true.mpr fun c hc => ?_
      unfold run at hc
      rw [hn] at hc
      have hc' : c.1 ∈ ((cells.map (·.1)).drop (n + 1)).takeWhile nLab := by
        rw [← run_map]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
      have key : ∀ T, dirTgt c.1 = some T → tgtOkB cells T = true := by
        intro T hT
        obtain ⟨hab, hmem, hwf⟩ := hblk c.1 hc' T hT
        obtain ⟨m, hm⟩ := labelIdx_of_mem hmem
        have hne : run cells T ≠ [] := by
          rcases hwf with hw | hf
          · exact run_ne_nil_of_next hmem fun m' hm' => (h m' T hm' hw hab).1
          · exact run_ne_nil_of_next hmem hf
        simp only [tgtOkB, hm, Option.isSome_some, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff, decide_eq_true_eq]
        exact ⟨hne, hab⟩
      split
      · next L hL => exact key L (dirTgt_of_classify (.inl hL))
      · next cc L hL => exact key L (dirTgt_of_classify (.inr ⟨cc, hL⟩))
      · rfl
    · have : (decide (WcL L0) && decide (L0 ∉ abLabs)) = false := by
        cases h1 : decide (WcL L0) <;> cases h2 : decide (L0 ∉ abLabs) <;> simp_all
      rw [this]; rfl
  | instr _ => rfl
  | byteArray _ => rfl

/-! ## The invariant from the segments -/

/-- **A segment with no user label nor user name** (the header, the
runtime's functions, the tail). -/
def NoUW (P : List Directive) : Prop := ∀ L, Directive.label L ∈ P → ¬ WcL L ∧ ¬ UsrN L

/-- **A user function's segment, with tail calls to `Ns`**: its name, a
user name, followed by a non-label, then a list in which every label is
followed by a non-label, ending with a non-label; every direct jump goes to
a user label of the list or to a user name of `Ns`, none of the write
abort's. -/
def UserPart3 (Ns : List Label) (P : List Directive) : Prop :=
  ∃ name P', P = .label name :: P' ∧ ¬ WcL name ∧ UsrN name ∧ labFollowed P' = true ∧
    (∃ d, P'.head? = some d ∧ nLab d = true) ∧ (∀ d, P'.getLast? = some d → nLab d = true) ∧
    ∀ d ∈ P', ∀ T, dirTgt d = some T → T ∉ abLabs ∧
      ((WcL T ∧ Directive.label T ∈ P') ∨ (UsrN T ∧ T ∈ Ns))

/-- **A segment of the output, with tail calls.** -/
def PartOk3 (Ns : List Label) (P : List Directive) : Prop := NoUW P ∨ UserPart3 Ns P

/-- **An index past the prefix is in one segment**: the program is
`B ++ (P ++ rest.flatten)`, `P` and the segments of `rest` among `parts`. -/
theorem idx_of_parts : ∀ (A : List Directive) (parts : List (List Directive)) (j : Nat), A.length ≤ j →
    j < A.length + parts.flatten.length →
    ∃ (B P : List Directive) (rest : List (List Directive)), P ∈ parts ∧ (∀ Q ∈ rest, Q ∈ parts) ∧
      A ++ parts.flatten = B ++ (P ++ rest.flatten) ∧
      B.length ≤ j ∧ j < B.length + P.length
  | A, [], j, h1, h2 => by simp at h2; omega
  | A, P :: ps, j, h1, h2 => by
    by_cases hj : j < A.length + P.length
    · exact ⟨A, P, ps, List.mem_cons_self .., fun Q hQ => List.mem_cons_of_mem _ hQ,
        by rw [List.flatten_cons], h1, hj⟩
    · obtain ⟨B, Q, rest, hQ, hr, he, hb1, hb2⟩ := idx_of_parts (A ++ P) ps j
        (by rw [List.length_append]; omega)
        (by rw [List.length_append]; simp only [List.flatten_cons, List.length_append] at h2; omega)
      exact ⟨B, Q, rest, List.mem_cons_of_mem _ hQ, fun Q' hQ' => List.mem_cons_of_mem _ (hr Q' hQ'),
        by rw [List.flatten_cons, ← List.append_assoc, he], hb1, hb2⟩

/-- The head of the segments' concatenation is a segment's head. -/
theorem head_flatten : ∀ {parts : List (List Directive)} {b : Directive}, parts.flatten.head? = some b →
    ∃ Q ∈ parts, Q.head? = some b
  | [], b, hb => by simp at hb
  | Q :: qs, b, hb => by
    rw [List.flatten_cons] at hb
    cases Q with
    | nil =>
      obtain ⟨Q', hQ', h⟩ := head_flatten (by simpa using hb)
      exact ⟨Q', List.mem_cons_of_mem _ hQ', h⟩
    | cons q Q' => exact ⟨q :: Q', List.mem_cons_self .., by simpa using hb⟩

/-- **A label of a user segment, a user label or a user name, is followed in
it by a non-label.** -/
theorem userPart3_next {Ns : List Label} {P : List Directive} (hP : UserPart3 Ns P) {k : Nat} {L : Label}
    (hk : P[k]? = some (.label L)) : ∃ d, P[k + 1]? = some d ∧ nLab d = true := by
  obtain ⟨name, P', rfl, -, -, hfol, ⟨d0, hd0, hn0⟩, hlast, -⟩ := hP
  cases k with
  | zero =>
    refine ⟨d0, ?_, hn0⟩
    simp only [List.getElem?_cons_succ]
    cases P' with
    | nil => cases hd0
    | cons x xs => simpa using hd0
  | succ k =>
    simp only [List.getElem?_cons_succ] at hk ⊢
    exact labFollowed_last_of_label hfol hlast hk

section parts
variable {prog A : List Directive} {parts : List (List Directive)} {Ns : List Label}
  (hprog : prog = A ++ parts.flatten) (hA : NoUW A) (hok : ∀ P ∈ parts, PartOk3 Ns P)
  (hstart : ∀ P ∈ parts, ∀ d, P.head? = some d → nLab d = false)

include hprog hA hok in
/-- **A user label or user name of the program is in a user segment**,
followed there by a non-label. -/
theorem next_of_parts {j : Nat} {L : Label} (hj : prog[j]? = some (.label L)) (hL : WcL L ∨ UsrN L) :
    ∃ (B P : List Directive) (rest : List (List Directive)), UserPart3 Ns P ∧
      prog = B ++ (P ++ rest.flatten) ∧ (∀ Q ∈ rest, Q ∈ parts) ∧
      ∃ k, j = B.length + k ∧ P[k]? = some (.label L) := by
  have hjl : j < prog.length := (List.getElem?_eq_some_iff.mp hj).1
  by_cases hjA : j < A.length
  · rw [hprog, List.getElem?_append_left hjA] at hj
    have := hA L (List.mem_of_getElem? hj)
    rcases hL with hL | hL
    · exact absurd hL this.1
    · exact absurd hL this.2
  · obtain ⟨B, P, rest, hP, hr, he, hb1, hb2⟩ := idx_of_parts A parts j (by omega)
      (by rw [hprog, List.length_append] at hjl; omega)
    rw [← hprog] at he
    have hPk : P[j - B.length]? = some (.label L) := by
      rw [he, List.getElem?_append_right hb1, List.getElem?_append_left (by omega)] at hj
      exact hj
    rcases hok P hP with hno | hu
    · have := hno L (List.mem_of_getElem? hPk)
      rcases hL with hL | hL
      · exact absurd hL this.1
      · exact absurd hL this.2
    · exact ⟨B, P, rest, hu, he, hr, j - B.length, by omega, hPk⟩

include hprog hA hok in
/-- **Every occurrence of a user name of the program is followed by a
non-label.** -/
theorem labFol_of_parts {T : Label} (hT : UsrN T) : LabFol prog T := by
  intro j hj
  obtain ⟨B, P, rest, hu, he, -, k, rfl, hk⟩ := next_of_parts hprog hA hok hj (.inr hT)
  obtain ⟨d, hd, hn⟩ := userPart3_next hu hk
  refine ⟨d, ?_, hn⟩
  rw [he, show B.length + k + 1 = B.length + (k + 1) by omega, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).1]
  exact hd

include hprog hA hok hstart in
/-- **The invariant with tail calls from the segments**: a prefix and
segments with no user label nor user name, or user segments whose tail
targets `Ns` are labels of the program. -/
theorem tgInv3_of_parts (hNs : ∀ T ∈ Ns, Directive.label T ∈ prog) : TgInv3 prog := by
  intro i L0 hL0 hw hab
  obtain ⟨B, P, rest, hu, he, hr, k, rfl, hk⟩ := next_of_parts hprog hA hok hL0 (.inl hw)
  obtain ⟨d, hd, hn⟩ := userPart3_next hu hk
  have hk1 : k + 1 < P.length := (List.getElem?_eq_some_iff.mp hd).1
  refine ⟨⟨d, ?_, hn⟩, fun c hc T hT => ?_⟩
  · rw [he, show B.length + k + 1 = B.length + (k + 1) by omega, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left hk1]
    exact hd
  · have hc' : c ∈ P.drop (k + 1) := by
      rw [he, show B.length + k + 1 = B.length + (k + 1) by omega, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left,
        List.drop_append_of_le_length (by omega)] at hc
      refine mem_takeWhile_append (fun b hb => ?_) hc
      obtain ⟨Q, hQ, hbQ⟩ := head_flatten hb
      exact hstart Q (hr Q hQ) b hbQ
    obtain ⟨name, P', rfl, hname, -, -, -, -, htg⟩ := hu
    have hcP : c ∈ P' := by
      cases k with
      | zero => simpa using hc'
      | succ k => exact List.mem_of_mem_drop (by simpa using hc')
    obtain ⟨habT, hloc | ⟨hU, hN⟩⟩ := htg c hcP T hT
    · exact ⟨habT, by rw [he]; simp [hloc.2], .inl hloc.1⟩
    · exact ⟨habT, hNs T hN, .inr (labFol_of_parts hprog hA hok hU)⟩

end parts

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.tgOkB_of_tgInv3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.tgOkB_of_tgInv3

/-- info: 'Spike.Lib.LowerX64.tgInv3_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.tgInv3_of_parts
