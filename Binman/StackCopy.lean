import Binman.Theorems

/-! # Stack copies under the frontier lock (S-7)

The kernel copies a thread's stack (growth) in C, at a safe point of the thread, which stays in
kernel text until the copy ends: the old range is intact until one switch point. The model
splits the copy into its start (`kS`: the frame words are read, a snapshot of the old range)
and its switch (`kW`: the new range, holding the snapshot, becomes the stack). The frontier
(`deep`) is a TCB field adjusted by the stack delta at the switch: it is not copied with the
frames. Between start and switch the rest of the system runs.

**The frontier lock** (`lk = true`): the copy holds the thread's frontier lock from start to
switch. The thread itself is in kernel text and the collector skips a thread whose frontier
lock is held (no frame heal `frC`, no scan `scP`), so no step changes the frames or the
frontier of a thread under copy (`Frozen`; `frC_blocked` shows the frontier heal is one of the
excluded steps). Without the lock (`CexStk`) a collector worker heals a frame in the old range
after its word was copied; the switch reinstates the unhealed word with the frontier already
past it, and the thread then uses a moved object.
-/

namespace Binman

open Classical

/-- Copies in progress: `K t = some sn`: thread `t`'s stack is being copied; `sn` holds the
frame words read so far (the whole stack, read at the start). -/
abbrev KS := Nat → Option (Nat → Ref)

/-- No frame word and no frontier mark of a thread under copy changes. -/
def Frozen (K : KS) (s s' : St) : Prop :=
  ∀ t sn, K t = some sn → s'.slot t = s.slot t ∧ s'.deep t = s.deep t

variable (C : Cfg) (D : Design)

/-- The model's steps with non-atomic stack copies; `lk`: the frontier lock held by the copy. -/
inductive StepK (lk : Bool) : St × KS → Lbl → St × KS → Prop
  | base {s s' : St} {l : Lbl} (K : KS) : Step C D s l s' → (lk = true → Frozen K s s') →
      StepK lk (s, K) l (s', K)
  | kS (s : St) (K : KS) (t : Nat) :
      s.ctxOK C t false → K t = none →
      StepK lk (s, K) {} (s, upd K t (some (s.slot t)))
  | kW (s : St) (K : KS) (t : Nat) (sn : Nat → Ref) :
      K t = some sn →
      StepK lk (s, K) {} ({ s with slot := upd s.slot t sn }, upd K t none)

inductive ReachK (lk : Bool) : St × KS → Prop
  | init : ReachK lk (Binman.init, fun _ => none)
  | step {sk sk' : St × KS} {l : Lbl} : ReachK lk sk → StepK C D lk sk l sk' → ReachK lk sk'

/-- A copy's snapshot equals the frames it was read from. -/
def KInv (s : St) (K : KS) : Prop := ∀ t sn, K t = some sn → sn = s.slot t

variable {C D}

theorem upd_self {α β : Sort _} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; unfold upd; by_cases h : x = a <;> simp [h]

theorem KInv.upd_none {s : St} {K : KS} {t : Nat} (I : KInv s K) : KInv s (upd K t none) := by
  intro t' sn h
  by_cases ht : t' = t
  · subst ht; simp [upd] at h
  · simp [upd, ht] at h; exact I _ _ h

/-- **Projection.** Under the frontier lock every reachable state of the system with stack
copies is a reachable state of the model, and every copy in progress holds exactly the current
frames: the switch changes nothing. -/
theorem reachK_inv {sk : St × KS} (h : ReachK C D true sk) : Reach C D sk.1 ∧ KInv sk.1 sk.2 := by
  induction h with
  | init => exact ⟨.init, fun _ _ h => by cases h⟩
  | step _ hst ih =>
    cases hst with
    | base K h hf =>
      refine ⟨.step ih.1 h, fun t sn hk => ?_⟩
      rw [(hf rfl t sn hk).1]; exact ih.2 t sn hk
    | kS s K t _ _ =>
      refine ⟨ih.1, fun t' sn h => ?_⟩
      by_cases ht : t' = t
      · subst ht; simp [upd] at h; exact h.symm
      · simp [upd, ht] at h; exact ih.2 _ _ h
    | kW s K t sn hk =>
      have e : sn = s.slot t := ih.2 t sn hk
      have e2 : ({ s with slot := upd s.slot t sn } : St) = s := by
        rw [e, upd_self]
      simp only [e2]
      exact ⟨ih.1, ih.2.upd_none⟩

/-- **T1 with stack copies.** Under the frontier lock (fixes F4 and F5 on), every access is to
an address that is live and not moved; once copying may have started, an object of the
evacuation set it uses is pinned. -/
theorem stack_T1 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {K K' : KS}
    {l : Lbl} (hR : ReachK C D true (s, K)) (hst : StepK C D true (s, K) l (s', K'))
    {a : Nat} (ha : l.mu a) :
    s.live a ∧ ¬ s.moved a ∧ ((s.cp = .copy ∨ s.cp = .done) → s.ev (C.reg a) → s.rs a = .pinned) := by
  cases hst with
  | base _ h _ => exact T1 hf4 hf5 (reachK_inv hR).1 h ha
  | kS => exact False.elim ha
  | kW => exact False.elim ha

/-- The lock excludes the collector's frontier heal on a thread under copy. -/
theorem frC_blocked {s : St} {K : KS} {t i : Nat} {sn : Nat → Ref} (hk : K t = some sn)
    (hd : s.deep t i) :
    ¬ Frozen K s (let s1 := healToQ C s (fun r => r = s.slot t i)
      { s1 with
        slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
        deep := upd s.deep t (upd (s.deep t) i False) }) := by
  intro hf
  have h := congrFun (hf t sn hk).2 i
  simp [upd] at h
  exact h hd

end Binman
