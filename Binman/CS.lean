import Binman.InvStep

/-!
# Mutator compare-and-swap and reference compare

The base model has no mutator compare-and-swap and no reference compare; its only
compare-and-swap is the heal's (`hlSt`, on the whole reference). This file adds both as an
extension of the step relation (`StepC`); the base steps are untouched.

A mutator observes a reference only as a word: the address and the colour (`Ref.word`). Its
compare-and-swap of field `f` of the object named by slot `i`, expecting the word of slot `k`
and storing slot `j`, is lowered as:

1. a compare-and-swap of the exact word (`csOk`: the field holds the word of slot `k`, slot `j`
   is stored, success; `csNo`: it does not, nothing is written);
2. on a mismatch, a load of the field through the barrier into a scratch slot (the base steps
   `ld`, `sl`, `hl`: the heal decision is the thread's mask, design choice (b); the heal
   compare-and-swap interleaves with every other step);
3. a reference compare (`eqr`, `Ref.sameMod`: equal addresses, colours ignored, null only to
   null) of the loaded value with slot `k`: if equal, the loaded value becomes the expected
   value (`mv`) and the compare-and-swap is retried; else it fails.

A successful compare-and-swap is a store (`Step.st`) with one more guard, and `csNo` and
`eqr` change nothing, so every run is a run of the base model (`ReachC.reach`) and every
invariant and theorem carries over.

Results, for a context of a running thread, across ragged windows (its mask is the global
epoch or the one before; nothing here assumes it is current):

* `eq_sound` (EQ-sound): two references in its slots (not deep) compare equal modulo colour iff
  they denote the same object (ghost identity);
* `cs_sound` (CS-sound, success): the word compare succeeds only if the field denotes the same
  object as the expected reference;
* `cs_fail_sound` (CS-sound, failure): the loaded value compares unequal to the expected one
  only if the object it denotes differs from the expected one; with `slSt_heal` (the healed value keeps
  the identity of the value read) this is the identity of the word read.

Together: the lowering has the value semantics of a compare-and-swap of object identities.
-/

namespace Binman

open Classical

noncomputable section

/-- The word a mutator observes: none for null, else the address and the colour. -/
def Ref.word : Ref → Option (Nat × Col)
  | .null => none
  | .ptr a e _ => some (a, colOf e)

/-- Equal modulo colour: equal addresses; null only to null. -/
def Ref.sameMod : Ref → Ref → Bool
  | .null, .null => true
  | .ptr a _ _, .ptr b _ _ => a == b
  | _, _ => false

/-- The ghost identity a reference denotes (none for null). -/
def Ref.ident : Ref → Option Nat
  | .null => none
  | .ptr _ _ o => some o

variable (C : Cfg) (D : Design)

/-- The steps: the base steps, the word compare-and-swap, the reference compare. -/
inductive StepC : St → Lbl → St → Prop
  | base {s : St} {l : Lbl} {s' : St} : Step C D s l s' → StepC s l s'
  /-- the word compare-and-swap succeeds: field `f` of the object named by slot `i` holds
  exactly the word of slot `k`; slot `j` is stored -/
  | csOk (s : St) (t : Nat) (h : Bool) (i f k j a e o : Nat) :
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j → ¬ s.deep t k → s.slot t i = .ptr a e o →
      f < C.nf → (s.fld a f).word = (s.slot t k).word →
      StepC s { mu := fun y => y = a } { s with fld := upd s.fld a (upd (s.fld a) f (s.slot t j)) }
  /-- the word compare-and-swap fails: nothing is written -/
  | csNo (s : St) (t : Nat) (h : Bool) (i f k a e o : Nat) :
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t k → s.slot t i = .ptr a e o →
      (s.fld a f).word ≠ (s.slot t k).word → StepC s { mu := fun y => y = a } s
  /-- the reference compare of slots `i` and `j` (its result is `sameMod`) -/
  | eqr (s : St) (t : Nat) (h : Bool) (i j : Nat) :
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j → StepC s {} s

inductive ReachC : St → Prop
  | init : ReachC init
  | step {s s' : St} {l : Lbl} : ReachC s → StepC C D s l s' → ReachC s'

variable {C D}

/-- Every step is a base step or changes nothing. -/
theorem StepC.toStep {s s' : St} {l : Lbl} (h : StepC C D s l s') : Step C D s l s' ∨ s' = s := by
  cases h with
  | base hs => exact .inl hs
  | csOk t h i f k j a e o hc hi hj _ hs hf _ => exact .inl (Step.st _ t h i f j a e o hc hi hj hs hf)
  | csNo => exact .inr rfl
  | eqr => exact .inr rfl

/-- Every run is a run of the base model. -/
theorem ReachC.reach {s : St} (h : ReachC C D s) : Reach C D s := by
  induction h with
  | init => exact .init
  | step _ hst ih =>
    rcases hst.toStep with hs | rfl
    · exact .step ih hs
    · exact ih

/-- Every run of the base model is a run of the extension. -/
theorem ReachC.ofReach {s : St} (h : Reach C D s) : ReachC C D s := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact .step ih (.base hs)

/-- In a state satisfying the invariant, a slot (not deep) of a running thread names an unmoved, reachable object, and its ghost
identity is that object's. -/
theorem slot_ident {s : St} (I : Inv C s)
    {t i a e o : Nat} (hr : s.runs C t) (hd : ¬ s.deep t i) (hs : s.slot t i = .ptr a e o) :
    s.oid a = o ∧ Rch C s a ∧ s.fwdA a = a := by
  obtain ⟨-, hfw, hrc, -⟩ := slot_cur I.ep I.r hr hd hs
  have h := I.r.oidref _ (.inl (.inl ⟨t, i, hr.1, rfl⟩)) _ _ _ hs
  rw [hfw] at h
  exact ⟨h, hrc, hfw⟩

/-- **EQ-sound.** Two references in slots (not deep) of a running thread compare equal modulo
colour iff they denote the same object. -/
theorem eq_sound {s : St} (I : Inv C s)
    {t i j : Nat} (hr : s.runs C t) (hi : ¬ s.deep t i) (hj : ¬ s.deep t j) :
    (s.slot t i).sameMod (s.slot t j) = true ↔ (s.slot t i).ident = (s.slot t j).ident := by
  cases h1 : s.slot t i with
  | null =>
    cases h2 : s.slot t j with
    | null => simp [Ref.sameMod, Ref.ident]
    | ptr b e' o' => simp [Ref.sameMod, Ref.ident]
  | ptr a e o =>
    cases h2 : s.slot t j with
    | null => simp [Ref.sameMod, Ref.ident]
    | ptr b e' o' =>
      obtain ⟨ha, hra, -⟩ := slot_ident I hr hi h1
      obtain ⟨hb, hrb, -⟩ := slot_ident I hr hj h2
      simp only [Ref.sameMod, Ref.ident, beq_iff_eq, Option.some.injEq]
      constructor
      · intro hab; subst hab; exact ha.symm.trans hb
      · intro hoo; exact I.r.oidinj a b hra hrb (ha.trans (hoo.trans hb.symm))

/-- **CS-sound, success.** If field `f` of the object named by a slot of a running thread holds
the word of another of its slots, both denote the same object. -/
theorem cs_sound {s : St} (I : Inv C s)
    {t i k f a e o : Nat} (hr : s.runs C t) (hi : ¬ s.deep t i)
    (hs : s.slot t i = .ptr a e o) (hw : (s.fld a f).word = (s.slot t k).word) :
    (s.fld a f).ident = (s.slot t k).ident := by
  obtain ⟨-, hra, -⟩ := slot_ident I hr hi hs
  have hvL : LRef C s (s.fld a f) := .inr ⟨a, f, hra, rfl⟩
  cases h1 : s.fld a f with
  | null =>
    cases h2 : s.slot t k with
    | null => rfl
    | ptr b e' o' => rw [h1, h2] at hw; simp [Ref.word] at hw
  | ptr x ev ov =>
    cases h2 : s.slot t k with
    | null => rw [h1, h2] at hw; simp [Ref.word] at hw
    | ptr y er or' =>
      rw [h1, h2] at hw
      simp only [Ref.word, Option.some.injEq, Prod.mk.injEq] at hw
      have o1 := I.r.oidref _ hvL _ _ _ h1
      have o2 := I.r.oidref _ (.inl (.inl ⟨t, k, hr.1, rfl⟩)) _ _ _ h2
      simp only [Ref.ident, Option.some.injEq]
      rw [← o1, ← o2, hw.1]

/-- **CS-sound, failure.** A value loaded into a slot of a running thread compares unequal
modulo colour to the expected reference (another slot) only if they denote different objects. -/
theorem cs_fail_sound {s : St} (I : Inv C s)
    {t j k : Nat} (hr : s.runs C t) (hj : ¬ s.deep t j) (hk : ¬ s.deep t k)
    (hne : (s.slot t j).sameMod (s.slot t k) = false) :
    (s.slot t j).ident ≠ (s.slot t k).ident := by
  intro he
  have := (eq_sound I hr hj hk).mpr he
  rw [hne] at this; cases this

/-- The slow path computes the healed value with the read value's identity. -/
theorem slSt_heal {s : St} {t : Nat} {h : Bool} {a f j : Nat} {sr : Ref} {x e o : Nat} :
    (slSt C s t h a f j sr x e o).pc t h = .heal a f j sr (.ptr x e o) (.ptr (s.fwdA x) s.ep o) := by
  simp [slSt]

/-- **CS-sound** for a whole run of the extension: in every reachable state, both directions. -/
theorem cs_sound_reach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (hR : ReachC C D s)
    {t i k f a e o : Nat} (hr : s.runs C t) (hi : ¬ s.deep t i) (hk : ¬ s.deep t k)
    (hs : s.slot t i = .ptr a e o) :
    ((s.fld a f).word = (s.slot t k).word → (s.fld a f).ident = (s.slot t k).ident) ∧
    (∀ j, ¬ s.deep t j → (s.slot t j).sameMod (s.slot t k) = false →
      (s.slot t j).ident ≠ (s.slot t k).ident) :=
  ⟨cs_sound (Inv.ofReach hf4 hf5 hR.reach) hr hi hs,
   fun _ hj hne => cs_fail_sound (Inv.ofReach hf4 hf5 hR.reach) hr hj hk hne⟩

end

end Binman
