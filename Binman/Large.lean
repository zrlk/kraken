import Binman.Theorems

/-! # Large objects across regions (never moved)

A large object has its head (header, mark bit, the fields the model's `ld`/`st` reach) at an
address of an ordinary region and a tail in a region of its own (`LCfg.tl`). The tail holds no
head, so it holds no mark bit. The large-object space records which regions are held as tails
(`H`).

Two designs for releasing a tail region (`fx`):
* `false`, as written: choose's free test ("no mark bit in the region, not young") applied to
  every region, tails included.
* `true`, the fix: the large-object space is swept by head mark. A tail is released only after
  its head has been freed (choose frees the head's region when no mark bit is set in it), the
  ordinary allocator never hands out an address in a held region, and no large object (head or
  tail) is ever in the evacuation set.

`CexLarge` shows the first design frees the tail of a marked, reachable large object; here the
fix is shown to keep every live large object's tail held and free of other objects.
-/

namespace Binman

open Classical

/-- Which addresses are large-object heads, and the tail region of each. -/
structure LCfg where
  big : Nat → Prop
  tl : Nat → Nat

variable (C : Cfg) (D : Design) (LC : LCfg)

/-- A base step creates no large object and puts no new object in a held tail region. -/
def Fresh (H : Nat → Prop) (s s' : St) : Prop :=
  ∀ b, ¬ s.live b → s'.live b → ¬ H (C.reg b) ∧ ¬ LC.big b

/-- No held tail region and no large head's region is in the evacuation set. -/
def NoEv (H : Nat → Prop) (s' : St) : Prop :=
  ∀ r, s'.ev r → ¬ H r ∧ ∀ a, LC.big a → C.reg a ≠ r

/-- The model's steps with a large-object space; `fx`: tails released by head mark. -/
inductive StepL (fx : Bool) : St × (Nat → Prop) → Lbl → St × (Nat → Prop) → Prop
  | base {s s' : St} {l : Lbl} (H : Nat → Prop) : Step C D s l s' → Fresh C LC H s s' →
      NoEv C LC H s' → StepL fx (s, H) l (s', H)
  /-- allocation of a large object: the head as `al`, the tail region taken empty -/
  | lal (s : St) (H : Nat → Prop) (t j a : Nat) :
      s.ctxOK C t false → ¬ s.deep t j → s.avail C a → (∀ u, C.tid u ≠ a) → LC.big a →
      ¬ H (C.reg a) → ¬ H (LC.tl a) → C.reg a ≠ LC.tl a → (∀ b, s.live b → C.reg b ≠ LC.tl a) →
      ¬ s.ev (LC.tl a) →
      StepL fx (s, H) {} (alSt C D s t j a, upd H (LC.tl a) True)
  /-- release of a tail region -/
  | lrel (s : St) (H : Nat → Prop) (r : Nat) :
      H r →
      (fx = true → ∀ a, LC.big a → LC.tl a = r → ¬ s.live a) →
      (fx = false → s.cp = .ended ∧ (∀ a, C.reg a = r → ¬ s.mark a) ∧ ¬ s.young r) →
      StepL fx (s, H) {} (s, upd H r False)
  /-- a running thread reads or writes a field in the tail, through a usable reference -/
  | lld (s : St) (H : Nat → Prop) (t i a e o : Nat) :
      s.ctxOK C t false → ¬ s.deep t i → s.slot t i = .ptr a e o → LC.big a →
      StepL fx (s, H) { mu := fun y => y = a } (s, H)

inductive ReachL (fx : Bool) : St × (Nat → Prop) → Prop
  | init : ReachL fx (Binman.init, fun _ => False)
  | step {sk sk' : St × (Nat → Prop)} {l : Lbl} :
      ReachL fx sk → StepL C D LC fx sk l sk' → ReachL fx sk'

/-- The large-object invariant: a live large object's tail is held, and a held region holds
no object. -/
def LInv (s : St) (H : Nat → Prop) : Prop :=
  (∀ a, LC.big a → s.live a → H (LC.tl a)) ∧ (∀ r b, H r → s.live b → C.reg b ≠ r)

variable {C D LC}

/-- **Projection.** In either design every reachable heap is a reachable state of the model. -/
theorem reachL_reach {fx : Bool} {sk : St × (Nat → Prop)} (h : ReachL C D LC fx sk) :
    Reach C D sk.1 := by
  induction h with
  | init => exact .init
  | step _ hst ih =>
    cases hst with
    | base H h _ _ => exact .step ih h
    | lal s H t j a hc hd hav htid => exact .step ih (Step.al s t j a hc hd hav htid)
    | lrel => exact ih
    | lld => exact ih

theorem LInv.base {H : Nat → Prop} {s s' : St} (I : LInv C LC s H) (hf : Fresh C LC H s s') :
    LInv C LC s' H := by
  refine ⟨fun a hb hl => ?_, fun r b hr hl => ?_⟩
  · by_cases h0 : s.live a
    · exact I.1 a hb h0
    · exact absurd hb (hf a h0 hl).2
  · by_cases h0 : s.live b
    · exact I.2 r b hr h0
    · intro he; exact (hf b h0 hl).1 (he ▸ hr)

theorem LInv.lal {H : Nat → Prop} {s : St} {t j a : Nat} (I : LInv C LC s H)
    (hrH : ¬ H (C.reg a)) (hne : C.reg a ≠ LC.tl a) (hemp : ∀ b, s.live b → C.reg b ≠ LC.tl a) :
    LInv C LC (alSt C D s t j a) (upd H (LC.tl a) True) := by
  refine ⟨fun a' hb hl => ?_, fun r b hr hl => ?_⟩
  · by_cases ha : a' = a
    · subst ha; simp [upd]
    · have h0 : s.live a' := by simpa [alSt, upd, ha] using hl
      have := I.1 a' hb h0
      by_cases hr : LC.tl a' = LC.tl a <;> simp [upd, hr, this]
  · by_cases hrt : r = LC.tl a
    · subst hrt
      by_cases hb : b = a
      · subst hb; exact hne
      · exact hemp b (by simpa [alSt, upd, hb] using hl)
    · have hr0 : H r := by simpa [upd, hrt] using hr
      by_cases hb : b = a
      · subst hb; intro he; exact hrH (he ▸ hr0)
      · exact I.2 r b hr0 (by simpa [alSt, upd, hb] using hl)

theorem LInv.lrel {H : Nat → Prop} {s : St} {r : Nat} (I : LInv C LC s H)
    (hd : ∀ a, LC.big a → LC.tl a = r → ¬ s.live a) : LInv C LC s (upd H r False) := by
  refine ⟨fun a hb hl => ?_, fun r' b hr hl => ?_⟩
  · have hne : LC.tl a ≠ r := fun he => hd a hb he hl
    simp [upd, hne, I.1 a hb hl]
  · by_cases h : r' = r
    · subst h; simp [upd] at hr
    · exact I.2 r' b (by simpa [upd, h] using hr) hl

/-- **The fix is an invariant.** With tails released by head mark, every reachable state has
every live large object's tail region held, and no object in a held region. -/
theorem LInv.ofReach {sk : St × (Nat → Prop)} (h : ReachL C D LC true sk) : LInv C LC sk.1 sk.2 := by
  induction h with
  | init => exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  | step _ hst ih =>
    cases hst with
    | base H _ hf _ => exact ih.base hf
    | lal s H t j a _ _ _ _ _ hrH _ hne hemp => exact ih.lal hrH hne hemp
    | lrel s H r _ hd _ => exact ih.lrel (hd rfl)
    | lld => exact ih

/-- **No live large object loses its tail** (fix on): its tail region stays held, and no other
object is ever placed in it. -/
theorem large_keep {s : St} {H : Nat → Prop} (h : ReachL C D LC true (s, H)) {a : Nat}
    (hb : LC.big a) (hl : s.live a) : H (LC.tl a) ∧ ∀ b, s.live b → C.reg b ≠ LC.tl a :=
  have I := LInv.ofReach h
  ⟨I.1 a hb hl, fun b hb' => I.2 _ b (I.1 a hb hl) hb'⟩

/-- A reachable large object (in particular every marked one at the end of marking, T2) keeps
its tail (fixes F4, F5 and the large-object fix on). -/
theorem large_rch (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} {H : Nat → Prop}
    (h : ReachL C D LC true (s, H)) {a : Nat} (hb : LC.big a) (hr : Rch C s a) :
    H (LC.tl a) ∧ ∀ b, s.live b → C.reg b ≠ LC.tl a :=
  large_keep h hb ((T2 hf4 hf5 (reachL_reach h)).1 a hr)

/-- **T1 for large objects.** Every access (fixes F4, F5 and the large-object fix on), tail
accesses included, is to a live, unmoved address; once copying may have started, an object of
the evacuation set it uses is pinned; and a tail access finds its region held and holding no
other object. -/
theorem large_T1 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {H H' : Nat → Prop}
    {l : Lbl} (hR : ReachL C D LC true (s, H)) (hst : StepL C D LC true (s, H) l (s', H'))
    {a : Nat} (ha : l.mu a) :
    s.live a ∧ ¬ s.moved a ∧ ((s.cp = .copy ∨ s.cp = .done) → s.ev (C.reg a) → s.rs a = .pinned) ∧
    (LC.big a → H (LC.tl a) ∧ ∀ b, s.live b → C.reg b ≠ LC.tl a) := by
  have hT1 : s.live a ∧ ¬ s.moved a ∧
      ((s.cp = .copy ∨ s.cp = .done) → s.ev (C.reg a) → s.rs a = .pinned) := by
    cases hst with
    | base _ h _ _ => exact T1 hf4 hf5 (reachL_reach hR) h ha
    | lal => exact False.elim ha
    | lrel => exact False.elim ha
    | lld _ _ t i a' e o hc hd hs _ =>
      have : a = a' := ha
      subst this
      exact T1 hf4 hf5 (reachL_reach hR) (Step.ld s t false i 0 i a e o hc hd hd hs) rfl
  exact ⟨hT1.1, hT1.2.1, hT1.2.2, fun hb => large_keep hR hb hT1.1⟩

/-- **Never evacuated**: in every reachable state of either design, no held tail
region and no large head's region is in the evacuation set. -/
theorem large_noev {fx : Bool} {sk : St × (Nat → Prop)} (h : ReachL C D LC fx sk) :
    NoEv C LC sk.2 sk.1 := by
  induction h with
  | init => intro r hr; exact absurd hr (by simp [Binman.init])
  | step _ hst ih =>
    cases hst with
    | base H _ _ hn => exact hn
    | lal s H t j a _ _ _ _ _ _ _ _ _ hev =>
      intro r hr
      have hr' : s.ev r := by simpa [alSt] using hr
      refine ⟨fun hH => ?_, (ih r hr').2⟩
      by_cases he : r = LC.tl a
      · subst he; exact hev hr'
      · exact (ih r hr').1 (by simpa [upd, he] using hH)
    | lrel s H r0 =>
      intro r hr
      refine ⟨fun hH => ?_, (ih r hr).2⟩
      by_cases he : r = r0
      · subst he; simp [upd] at hH
      · exact (ih r hr).1 (by simpa [upd, he] using hH)
    | lld => exact ih

end Binman
