import Binman.R1H

/-!
# The bound on handler pins, with separate handler slots

A handler cannot copy, so its slow path pins an untouched object of the evacuation set. With
separate handler slots and the rule of `Binman/R1H.lean` (no object of the evacuation set is
handler-reachable at choose), every handler pin in a cycle pins an object of the evacuation set
that became handler-reachable, while untouched, after that cycle's choose.

The ghost system `ReachG` runs `StepS` and keeps two sets, both emptied at choose: `G`, the
objects of the evacuation set seen handler-reachable and untouched in some state since choose
(`HNew`), and `P`, the objects pinned since choose by a handler's slow path (`HPin`). The
theorem: `P ⊆ G` (`ReachG.inv`). So the handler pins in one cycle are at most the number of
distinct objects in `G` (`handler_pins_le`), and there are none when no object of the evacuation
set becomes handler-reachable after choose. Every run of `StepS` has its ghost run
(`ReachS.ghost`).
-/

namespace Binman

open Classical

noncomputable section

variable (C : Cfg) (D : Design) (HS : Nat → Prop)

/-- An untouched object of the evacuation set, reachable from the handlers' roots. -/
def HNew (s : St) (a : Nat) : Prop :=
  HRchS C HS s a ∧ s.ev (C.reg a) ∧ s.rs a = .untouched

/-- The step from `s` to `s'` is a handler's slow path, in the relocation epoch, that meets the
untouched object `y` of the evacuation set (and pins it, `HPin.pinned`). -/
def HPin (s s' : St) (y : Nat) : Prop :=
  ¬ isMark s.ep ∧ s.ev (C.reg y) ∧ s.rs y = .untouched ∧
    ∃ t a f j sr e o, s.pc t true = .slow a f j sr (.ptr y e o) ∧
      s' = slSt C s t true a f j sr y e o

/-- `StepS` with the two ghost sets, emptied at choose. -/
inductive ReachG : St → (Nat → Prop) → (Nat → Prop) → Prop
  | init : ReachG init (fun _ => False) (fun _ => False)
  | chg {s s' : St} {l : Lbl} {G P : Nat → Prop} : ReachG s G P → StepS C D HS s l s' →
      s.cp = .ended → s'.cp = .chosen → ReachG s' (fun _ => False) (fun _ => False)
  | nxt {s s' : St} {l : Lbl} {G P : Nat → Prop} : ReachG s G P → StepS C D HS s l s' →
      ¬ (s.cp = .ended ∧ s'.cp = .chosen) →
      ReachG s' (fun a => G a ∨ HNew C HS s' a) (fun y => P y ∨ HPin C s s' y)

variable {C D HS}

/-- A step into the copy cycle is a choose: no object of the new evacuation set is
handler-reachable after it. -/
theorem StepS.chosen {s s' : St} {l : Lbl} (hst : StepS C D HS s l s') (h1 : s.cp = .ended)
    (h2 : s'.cp = .chosen) : ∀ a, s'.ev (C.reg a) → ¬ HRchS C HS s' a := by
  cases hst
  case ch E _ _ _ hg => exact hg
  all_goals exfalso
  all_goals first
    | (simp [slSt, hlSt, alSt, exSt, pkPSt, wkSt, spSt, healToBuf, healToQ, h1] at h2; done)
    | (revert h2; (try dsimp only [ldSt, trSt, scC]); split <;> simp [h1])

theorem HPin.pinned {s s' : St} {y : Nat} (h : HPin C s s' y) : s'.rs y = .pinned := by
  obtain ⟨hm, he, hu, t, a, f, j, sr, e, o, _, rfl⟩ := h
  simp [slSt, hm, he, hu]

/-- A handler's slow path names a handler-reachable object. -/
theorem hrchS_slow {s : St} {t a f j : Nat} {sr : Ref} {y e o : Nat} (ht : t < C.nt)
    (hp : s.pc t true = .slow a f j sr (.ptr y e o)) (hu : s.rs y = .untouched) :
    HRchS C HS s y := by
  have h := RchG.pslow (C := C) (sl := fun t i => if HS i then s.slot t i else .null)
    (cl' := s.cl) (pc' := fun t h => if h = true then s.pc t true else .idle)
    (q' := fun _ => False) (bf := fun _ _ => False) (fl := s.fld) (rs' := s.rs)
    t true a f j sr y e o ht (by simp [hp])
  have hf : fwdR s.rs y = y := by unfold fwdR; rw [hu]
  rw [hf] at h
  exact h

/-- Handler reachability changes only through the handlers' roots, the fields or forwarding:
a step that leaves the closures, the handler slots, the handlers' loads in flight, the fields and
forwarding alone makes nothing newly handler-reachable. -/
theorem hrchS_frame {s s' : St} (hsl : ∀ t i, HS i → s'.slot t i = s.slot t i) (hcl : s'.cl = s.cl)
    (hpc : ∀ t, s'.pc t true = s.pc t true) (hfl : s'.fld = s.fld)
    (hfw : ∀ a, fwdR s'.rs a = fwdR s.rs a) : ∀ a, HRchS C HS s' a → HRchS C HS s a := by
  intro a h
  induction h with
  | slot t i a e o ht h =>
    rw [hfw]; refine RchG.slot t i a e o ht ?_
    by_cases hi : HS i
    · simp only [hi, ↓reduceIte] at h ⊢; rw [← hsl t i hi]; exact h
    · simp only [hi, ↓reduceIte] at h; cases h
  | cl c k a e o hc h => rw [hfw]; exact RchG.cl c k a e o hc (hcl ▸ h)
  | pslow t h a f j sr x e o ht hp =>
    rw [hfw]; refine RchG.pslow t h a f j sr x e o ht ?_
    cases h
    · simp at hp
    · simp only [↓reduceIte] at hp ⊢; rw [← hpc t]; exact hp
  | pheal t h a f j sr v x e o ht hp =>
    rw [hfw]; refine RchG.pheal t h a f j sr v x e o ht ?_
    cases h
    · simp at hp
    · simp only [↓reduceIte] at hp ⊢; rw [← hpc t]; exact hp
  | src1 t h a f j v x e o ht hp =>
    rw [hfw]; refine RchG.src1 t h a f j v x e o ht ?_
    cases h
    · simp at hp
    · simp only [↓reduceIte] at hp ⊢; rw [← hpc t]; exact hp
  | src2 t h a f j v w x e o ht hp =>
    rw [hfw]; refine RchG.src2 t h a f j v w x e o ht ?_
    cases h
    · simp at hp
    · simp only [↓reduceIte] at hp ⊢; rw [← hpc t]; exact hp
  | que x h => exact h.elim
  | bufd c x _ h => exact h.elim
  | fld x f a e o _ h ih => rw [hfw]; exact RchG.fld x f a e o ih (hfl ▸ h)

/-- An object becomes handler-reachable only by a step that writes a handler slot, a closure, a
handler's load in flight or a field, or changes forwarding. -/
theorem hrchS_new {s s' : St} {a : Nat} (hn : HRchS C HS s' a) (ho : ¬ HRchS C HS s a) :
    (∃ t i, HS i ∧ s'.slot t i ≠ s.slot t i) ∨ s'.cl ≠ s.cl ∨
      (∃ t, s'.pc t true ≠ s.pc t true) ∨ s'.fld ≠ s.fld ∨ (∃ b, fwdR s'.rs b ≠ fwdR s.rs b) := by
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, not_exists, not_and, not_not] at hc
  exact ho (hrchS_frame (fun t i hi => hc.1 t i hi) hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 a hn)

theorem ReachG.reach {s : St} {G P : Nat → Prop} (h : ReachG C D HS s G P) : ReachS C D HS s := by
  induction h with
  | init => exact .init
  | chg _ hst _ _ ih => exact .step ih hst
  | nxt _ hst _ ih => exact .step ih hst

/-- Every run of the guarded system has its ghost run. -/
theorem ReachS.ghost {s : St} (h : ReachS C D HS s) : ∃ G P, ReachG C D HS s G P := by
  induction h with
  | init => exact ⟨_, _, .init⟩
  | @step s s' l _ hst ih =>
    obtain ⟨G, P, hg⟩ := ih
    by_cases hc : s.cp = .ended ∧ s'.cp = .chosen
    · exact ⟨_, _, .chg hg hst hc.1 hc.2⟩
    · exact ⟨_, _, .nxt hg hst hc⟩

/-- **Handler pins are bounded by the objects that became handler-reachable.** Since the last
choose, every object a handler's slow path pinned is an object of the evacuation set that was
handler-reachable and untouched in some state after that choose. -/
theorem ReachG.inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} {G P : Nat → Prop}
    (h : ReachG C D HS s G P) : (∀ a, HNew C HS s a → G a) ∧ (∀ y, P y → G y) := by
  induction h with
  | init => exact ⟨fun a ha => by obtain ⟨_, h, _⟩ := ha; exact h, fun _ h => h⟩
  | chg _ hst h1 h2 _ => exact ⟨fun a ha => StepS.chosen hst h1 h2 a ha.2.1 ha.1, fun _ h => h⟩
  | nxt hg _ _ ih =>
    refine ⟨fun a ha => .inr ha, fun y hy => ?_⟩
    rcases hy with hy | ⟨_, he, hu, t, a, f, j, sr, e, o, hp, _⟩
    · exact .inl (ih.2 y hy)
    · have I := Inv.ofReach hf4 hf5 hg.reach.base
      have ht : t < C.nt := (I.ep.pend t true (by simp [hp])).1
      exact .inl (ih.1 y ⟨hrchS_slow ht hp hu, he, hu⟩)

/-- **The count.** The distinct objects pinned by handlers since the last choose are no more
than the objects of the evacuation set that became handler-reachable, while untouched, since
then. -/
theorem handler_pins_le (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} {G P : Nat → Prop}
    (h : ReachG C D HS s G P) {l g : List Nat} (hl : l.Nodup) (hP : ∀ y ∈ l, P y)
    (hg : ∀ a, G a → a ∈ g) : l.length ≤ g.length :=
  hl.length_le_of_subset (fun y hy => hg y ((h.inv hf4 hf5).2 y (hP y hy)))

/-- No handler pins when no object of the evacuation set becomes handler-reachable after
choose. -/
theorem handler_pins_none (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} {G P : Nat → Prop}
    (h : ReachG C D HS s G P) (hg : ∀ a, ¬ G a) : ∀ y, ¬ P y :=
  fun y hy => hg y ((h.inv hf4 hf5).2 y hy)

end

end Binman
