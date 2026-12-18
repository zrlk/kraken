import Binman.Theorems

/-! # Derived pointers (rule V-3)

A thread's root table lists derived pairs: a derived pointer (an interior address, not a
reference: it carries no colour, the barrier never sees it, tracing does not follow it) and the
slot holding its base. The model keeps, per thread `t` and derived register `j`, the pair
`dp t j = some (i, a)`: base slot `i`, raw address `a`. A derived pointer is formed from a
non-deep base (`dmk`) and used for a raw access (`dld`: a load through address `a`).

**Rule V-3**: whenever the base slot is rewritten with a reference to the same object (a heal:
the checkpoint, a frame crossing the frontier, the collector's scan, the wake-up), the derived
pointer is rebuilt from the new base (`dpNext`). When the base slot is overwritten with another
object, the pair ends (`none`). A pinned root is healed to the same address, so the rebuild is
the identity (`rebuild_pinned`). Spawn as written (`dpKeep`) keeps the old address.

The system with derived pointers projects onto the model (`reachD_inv`): every access through a
derived pointer is an ordinary load through its base, and T1 holds for it (`derived_T1`).
`CexDer` shows the rule is needed.
-/

namespace Binman

open Classical

/-- Derived pairs: `dp t j = some (i, a)`: thread `t`'s derived register `j`, base slot `i`,
raw address `a`. -/
abbrev DP := Nat → Nat → Option (Nat × Nat)

/-- Rule V-3: rebuild each derived pointer from its (new) base when the base slot still names
the same object; end the pair otherwise. -/
def dpNext (s s' : St) (dp : DP) : DP := fun t j =>
  match dp t j with
  | some (i, _) =>
    match s.slot t i, s'.slot t i with
    | .ptr _ _ o, .ptr b _ o' => if o = o' then some (i, b) else none
    | _, _ => none
  | none => none

/-- As written: derived pointers are left as they are (a pair ends only when its base slot
is overwritten with another object). -/
def dpKeep (s s' : St) (dp : DP) : DP := fun t j =>
  match dp t j with
  | some (i, a) =>
    match s.slot t i, s'.slot t i with
    | .ptr _ _ o, .ptr _ _ o' => if o = o' then some (i, a) else none
    | _, _ => none
  | none => none

def dpU : Bool → St → St → DP → DP
  | true => dpNext
  | false => dpKeep

variable (C : Cfg) (D : Design)

/-- The model's steps with derived pointers; `rb`: rule V-3 on (`true`) or as written. -/
inductive StepD (rb : Bool) : St × DP → Lbl → St × DP → Prop
  | base {s s' : St} {l : Lbl} (dp : DP) : Step C D s l s' →
      StepD rb (s, dp) l (s', dpU rb s s' dp)
  | dmk (s : St) (dp : DP) (t i j a e o : Nat) :
      s.ctxOK C t false → ¬ s.deep t i → s.slot t i = .ptr a e o →
      StepD rb (s, dp) {} (s, upd dp t (upd (dp t) j (some (i, a))))
  | dld (s : St) (dp : DP) (t : Nat) (h : Bool) (j i a f k : Nat) :
      s.ctxOK C t h → dp t j = some (i, a) → ¬ s.deep t i → ¬ s.deep t k →
      StepD rb (s, dp) { mu := fun y => y = a }
        (ldSt s t h a f k (s.slot t i), dpU rb s (ldSt s t h a f k (s.slot t i)) dp)

inductive ReachD (rb : Bool) : St × DP → Prop
  | init : ReachD rb (Binman.init, fun _ _ => none)
  | step {sd sd' : St × DP} {l : Lbl} : ReachD rb sd → StepD C D rb sd l sd' → ReachD rb sd'

/-- A derived pointer holds the address its base slot names. -/
def DInv (s : St) (dp : DP) : Prop :=
  ∀ t j i a, dp t j = some (i, a) → ∃ e o, s.slot t i = .ptr a e o

variable {C D}

theorem dpNext_inv {s s' : St} {dp : DP} : DInv s' (dpNext s s' dp) := by
  intro t j i b h
  simp only [dpNext] at h
  split at h
  · split at h
    · rename_i h2
      split at h
      · cases h; exact ⟨_, _, h2⟩
      · cases h
    · cases h
  · cases h

theorem DInv.dmk {s : St} {dp : DP} {t i j a e o : Nat} (I : DInv s dp)
    (hs : s.slot t i = .ptr a e o) : DInv s (upd dp t (upd (dp t) j (some (i, a)))) := by
  intro t' j' i' a' h
  by_cases ht : t' = t
  · subst ht
    by_cases hj : j' = j
    · subst hj; simp [upd] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨e, o, hs⟩
    · simp [upd, hj] at h; exact I _ _ _ _ h
  · simp [upd, ht] at h; exact I _ _ _ _ h

/-- **Projection.** Under rule V-3 every reachable state of the system with derived pointers
is a reachable state of the model, and every derived pointer holds its base's address. -/
theorem reachD_inv {sd : St × DP} (h : ReachD C D true sd) :
    Reach C D sd.1 ∧ DInv sd.1 sd.2 := by
  induction h with
  | init => exact ⟨.init, fun _ _ _ _ h => by cases h⟩
  | step _ hst ih =>
    cases hst with
    | base dp h => exact ⟨.step ih.1 h, dpNext_inv⟩
    | dmk s dp t i j a e o _ _ hs => exact ⟨ih.1, ih.2.dmk hs⟩
    | dld s dp t h j i a f k hc hd hi hk =>
      obtain ⟨e, o, hs⟩ := ih.2 t j i a hd
      exact ⟨.step ih.1 (Step.ld s t h i f k a e o hc hi hk hs), dpNext_inv⟩

/-- **T1 for derived pointers.** Under rule V-3 (fixes F4 and F5 on), every access, a raw
access through a derived pointer included, is to an address that is live and not moved; once
copying may have started, an object of the evacuation set it uses is pinned. -/
theorem derived_T1 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {dp dp' : DP}
    {l : Lbl} (hR : ReachD C D true (s, dp)) (hst : StepD C D true (s, dp) l (s', dp'))
    {a : Nat} (ha : l.mu a) :
    s.live a ∧ ¬ s.moved a ∧ ((s.cp = .copy ∨ s.cp = .done) → s.ev (C.reg a) → s.rs a = .pinned) := by
  obtain ⟨hR', I⟩ := reachD_inv hR
  cases hst with
  | base _ h => exact T1 hf4 hf5 hR' h ha
  | dmk => exact False.elim ha
  | dld _ _ t h j i a' f k hc hd hi hk =>
    obtain ⟨e, o, hs⟩ := I t j i a' hd
    have ha' : a = a' := ha
    subst ha'
    exact T1 hf4 hf5 hR' (Step.ld s t h i f k a e o hc hi hk hs) rfl

/-- A pinned (or untouched) base is healed to the same address: rebuilding its derived
pointers changes nothing. -/
theorem rebuild_pinned {s : St} {a e o : Nat} (h : s.rs a = .pinned ∨ s.rs a = .untouched) :
    s.healR (.ptr a e o) = .ptr a s.ep o := by
  rcases h with h | h <;> simp [St.healR, St.fwdA, fwdR, h]

end Binman
