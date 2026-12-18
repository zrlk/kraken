import Binman.Theorems

/-!
# Torn reads of a trace word, and the abandoned slow path

A reader that holds nothing on a region may read a cell torn: it observes the region's protocol
word, loads the cell's words with plain loads, fences, and re-reads the protocol word; `validate`
succeeds only if the word did not change. Until then the words are opaque: no address is derived
from them, nothing is dereferenced, and the barrier is not applied to them.

For a trace word this file models the reader as follows.

* The load of the cell is the base load `ld` of the field, taken at the moment of the load: the
  barrier's verdict depends only on the value read and the context's mask, and the mask cannot
  change in the window, because the window holds no safe point (below).
* `validate` succeeding (`tok`) changes nothing: the value read goes on as a base load's result
  (a slot, or a slow path in flight).
* `validate` failing discards the value: if it took the fast path its slot is dropped (the base
  step `nul`); if it took the slow path, the slow path is abandoned before its push (`tab`, the one
  new transition: the load in flight becomes idle, nothing else changes).

**Rule R-TB (runtime and compiler obligation).** Between the torn load and `validate` there is no
safe point: no checkpoint of the reading thread, no switch on its CPU, no resume onto that CPU,
and no safe point of the final round's wave for it (`NoSP`). The window has no call, no
allocation and no back edge.

**What this file proves, and what it does not.** The value read is put into a slot or a load in
flight, which the invariant counts as a root; a runtime keeps it in a register that is not a
root. The slot model is therefore stronger than the register runtime and is not a model of it:
a load in flight keeps marking from ending, a register does not. No theorem here depends on
`NoSP` (the proofs go through without it). What is proved is that the base model with the
abandon step added keeps the invariant. That R-TB suffices for the register runtime is proved
in `Binman/TornReg.lean` (GUARDS, TB-R); that it is needed is `CexTB.use_after_free`.

**Theorem (`InvTB.ofReach`).** Every reachable state of the system with torn reads (`StepTB`)
satisfies the base invariant, so T1-T5 hold (`T1TB`, `T2TB`, `T3TB`, `T4TB`, `T5TB`): these are
the base theorems with the abandon step added, not theorems about torn reads held in registers.
The base steps are base steps; the abandon step removes a load in flight, which only removes a
root.

Why the window cannot outlive the stale value's object: freeing an object needs a completed
marking round (an evacuated region is freed at the end of the next marking), and each round
waits for every running thread to pass a safe point after the round's start (its wave) and every
handshake waits for its checkpoint. R-TB keeps both outside the window.
-/

namespace Binman

open Classical

noncomputable section

/-- The state with torn-read windows: the base state and, per context, the slot an open torn
read delivered into. -/
structure STB where
  s : St
  tw : Nat → Bool → Option Nat

/-- A CPU on which some context has an open torn-read window. -/
def STB.blk (S : STB) (c : Nat) : Prop := ∃ t h j, S.tw t h = some j ∧ S.s.cpu t = c

/-- Rule R-TB for a base step from `S` to `s'`: no thread on a CPU with an open window (before or
after the step) is checkpointed, parked, resumed or moved, and no thread with an open window
passes a safe point of the final round's wave. -/
structure NoSP (S : STB) (s' : St) : Prop where
  seen : ∀ u, (S.blk (S.s.cpu u) ∨ S.blk (s'.cpu u)) → s'.seen u = S.s.seen u
  parked : ∀ u, (S.blk (S.s.cpu u) ∨ S.blk (s'.cpu u)) → (s'.parked u ↔ S.s.parked u)
  cpu : ∀ u, (S.blk (S.s.cpu u) ∨ S.blk (s'.cpu u)) → s'.cpu u = S.s.cpu u
  rack : ∀ t h j, S.tw t h = some j → s'.rack t → S.s.rack t

/-- The abandoned slow path: the load in flight of context `(t, h)` becomes idle. -/
def abSt (s : St) (t : Nat) (h : Bool) : St := { s with pc := upd s.pc t (upd (s.pc t) h .idle) }

variable (C : Cfg) (D : Design)

/-- The steps of the system with torn reads. -/
inductive StepTB : STB → Lbl → STB → Prop
  /-- a base step, under R-TB -/
  | base (S : STB) (l : Lbl) (s' : St) :
      Step C D S.s l s' → NoSP S s' → StepTB S l { S with s := s' }
  /-- a torn load of field `f` of the object of slot `i` into slot `j`: the base load, and the
  window opens -/
  | tl (S : STB) (t : Nat) (h : Bool) (i f j a e o : Nat) :
      S.tw t h = none → S.s.ctxOK C t h → ¬ S.s.deep t i → ¬ S.s.deep t j →
      S.s.slot t i = .ptr a e o →
      StepTB S { mu := fun y => y = a }
        ⟨ldSt S.s t h a f j (S.s.slot t i), upd S.tw t (upd (S.tw t) h (some j))⟩
  /-- `validate` succeeds: the window closes -/
  | tok (S : STB) (t : Nat) (h : Bool) (j : Nat) :
      S.tw t h = some j → StepTB S {} { S with tw := upd S.tw t (upd (S.tw t) h none) }
  /-- `validate` fails after a slow-path verdict: the slow path is abandoned before its push and
  the window closes (after a fast-path verdict the slot is dropped by the base `nul`) -/
  | tab (S : STB) (t : Nat) (h : Bool) (j a f : Nat) (sr v : Ref) :
      S.tw t h = some j → S.s.pc t h = .slow a f j sr v →
      StepTB S {} ⟨abSt S.s t h, upd S.tw t (upd (S.tw t) h none)⟩

/-- The initial state. -/
def initTB : STB := ⟨Binman.init, fun _ _ => none⟩

/-- Reachable states of the system with torn reads. -/
inductive ReachTB : STB → Prop
  | init : ReachTB initTB
  | step {S S' : STB} {l : Lbl} : ReachTB S → StepTB C D S l S' → ReachTB S'

variable {C D}

/-! ## The abandoned slow path keeps the invariant -/

section ab

variable {s : St} {t : Nat} {h : Bool}

theorem abSt_pc (u : Nat) (k : Bool) :
    (abSt s t h).pc u k = .idle ∨ (abSt s t h).pc u k = s.pc u k := by
  show upd s.pc t (upd (s.pc t) h .idle) u k = .idle ∨
    upd s.pc t (upd (s.pc t) h .idle) u k = s.pc u k
  rw [upd2_eq]; split
  · exact .inl rfl
  · exact .inr rfl

theorem abSt_slow {u : Nat} {k : Bool} {a f j : Nat} {sr v : Ref}
    (hx : (abSt s t h).pc u k = .slow a f j sr v) : s.pc u k = .slow a f j sr v := by
  rcases abSt_pc (s := s) (t := t) (h := h) u k with e | e <;> rw [e] at hx
  · cases hx
  · exact hx

theorem abSt_heal {u : Nat} {k : Bool} {a f j : Nat} {sr v w : Ref}
    (hx : (abSt s t h).pc u k = .heal a f j sr v w) : s.pc u k = .heal a f j sr v w := by
  rcases abSt_pc (s := s) (t := t) (h := h) u k with e | e <;> rw [e] at hx
  · cases hx
  · exact hx

theorem abSt_root {r : Ref} (hr : Root C (abSt s t h) r) : Root C s r := by
  rcases hr with h1 | h1 | ⟨u, k, a, f, j, sr, v, hu, hp, hr⟩ | ⟨u, k, a, f, j, sr, v, w, hu, hp, hr⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl ⟨u, k, a, f, j, sr, v, hu, abSt_slow hp, hr⟩))
  · exact .inr (.inr (.inr ⟨u, k, a, f, j, sr, v, w, hu, abSt_heal hp, hr⟩))

theorem abSt_rch {y : Nat} (hy : Rch C (abSt s t h) y) : Rch C s y := by
  have := rch_mono (C := C) (s := s) (s' := abSt s t h) (fun _ => False)
    (fun r a e o hr he => .inl (Rch.ofRoot (abSt_root hr) he))
    (fun x hx => .inl (Rch.ofEntry hx))
    (fun x f a e o hx hf => by
      rcases hx with hx | hx
      · exact .inl (Rch.ofLRef (r := s.fld x f) (.inr ⟨x, f, hx, rfl⟩) hf)
      · exact hx.elim) y hy
  rcases this with h1 | h1
  · exact h1
  · exact h1.elim

theorem abSt_lref {r : Ref} (hr : LRef C (abSt s t h) r) : LRef C s r := by
  rcases hr with h1 | ⟨x, f, hx, hf⟩
  · exact .inl (abSt_root h1)
  · exact .inr ⟨x, f, abSt_rch hx, hf⟩

theorem AllRefs.ab {P : Ref → Prop} (H : AllRefs s P) : AllRefs (abSt s t h) P :=
  ⟨H.1, H.2.1, H.2.2.1, fun u k a f j sr v hx => H.2.2.2.1 u k a f j sr v (abSt_slow hx),
    fun u k a f j sr v w hx => H.2.2.2.2 u k a f j sr v w (abSt_heal hx)⟩

theorem EpInv.ab (E : EpInv C s) : EpInv C (abSt s t h) :=
  { E with
    pend := fun u k hne => by
      rcases abSt_pc (s := s) (t := t) (h := h) u k with e | e
      · exact absurd e hne
      · exact E.pend u k (by rw [← e]; exact hne) }

theorem ScanInv.ab (S : ScanInv C s) : ScanInv C (abSt s t h) :=
  { S with
    vslow := fun u k a f j sr v hx => S.vslow u k a f j sr v (abSt_slow hx)
    vheal := fun u k a f j sr v w hx => S.vheal u k a f j sr v w (abSt_heal hx) }

theorem RInv.ab (I : RInv C s) : RInv C (abSt s t h) :=
  { I with
    le := I.le.ab
    ok := I.ok.ab
    win := fun r hr => I.win r (abSt_lref hr)
    fslow := fun u k a f j sr v hx => I.fslow u k a f j sr v (abSt_slow hx)
    fheal := fun u k a f j sr v w hx => I.fheal u k a f j sr v w (abSt_heal hx)
    psrc := ⟨fun u k a f j sr v hx => I.psrc.1 u k a f j sr v (abSt_slow hx),
      fun u k a f j sr v w hx => I.psrc.2 u k a f j sr v w (abSt_heal hx)⟩
    black := fun hm x hx hmx f => I.black hm x (abSt_rch hx) hmx f
    cop := fun x b hc => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x b hc
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12.ab,
        fun r hr e o => c13 r (abSt_lref hr) e o, fun hb => c14 (abSt_rch hb)⟩
    r2 := fun h2 => (I.r2 h2).imp id (fun hh =>
      ⟨hh.1, fun u k a f j sr v hx => hh.2 u k a f j sr v (abSt_slow hx)⟩)
    fin := fun hcp => ⟨(I.fin hcp).1, fun u k a f j sr v hx =>
      (I.fin hcp).2 u k a f j sr v (abSt_slow hx)⟩
    post := fun hp x hx => I.post hp x (abSt_rch hx)
    live := fun x hx => I.live x (abSt_rch hx)
    oidref := fun r hr => I.oidref r (abSt_lref hr)
    oidinj := fun a b ha hb => I.oidinj a b (abSt_rch ha) (abSt_rch hb) }

end ab

/-! ## Every reachable state satisfies the invariant -/

/-- Every reachable state of the system with torn reads satisfies the base invariant. -/
theorem InvTB.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : STB} (h : ReachTB C D S) :
    Inv C S.s ∧ ScanInv C S.s ∧ TInv C S.s := by
  induction h with
  | init => exact ⟨Inv.ofInit, ScanInv.ofInit, fun _ h => h⟩
  | step _ hst ih =>
    obtain ⟨I, Sc, T⟩ := ih
    cases hst with
    | base l s' hs _ => exact ⟨Inv.step hf4 hf5 I Sc T hs, ScanInv.step I.ep I.r Sc hs, TInv.step T hs⟩
    | tl t h i f j a e o _ hc hi hj hsl =>
      have hs := Step.ld (C := C) (D := D) _ t h i f j a e o hc hi hj hsl
      exact ⟨Inv.step hf4 hf5 I Sc T hs, ScanInv.step I.ep I.r Sc hs, TInv.step T hs⟩
    | tok => exact ⟨I, Sc, T⟩
    | tab t h j a f sr v _ _ => exact ⟨⟨I.ep.ab, I.r.ab⟩, Sc.ab, T⟩

/-- The base step behind a step with torn reads, if it is not a window's close. -/
theorem StepTB.toStep {S S' : STB} {l : Lbl} (h : StepTB C D S l S') :
    Step C D S.s l S'.s ∨ (l = {} ∧ (S'.s = S.s ∨ ∃ t h, S'.s = abSt S.s t h)) := by
  cases h with
  | base l s' hs _ => exact .inl hs
  | tl t h i f j a e o _ hc hi hj hsl => exact .inl (Step.ld _ t h i f j a e o hc hi hj hsl)
  | tok => exact .inr ⟨rfl, .inl rfl⟩
  | tab t h j a f sr v _ _ => exact .inr ⟨rfl, .inr ⟨t, h, rfl⟩⟩

/-! ## The safety theorems over the system with torn reads -/

/-- **T1** for the base model with the abandon step added (the value read is a root, not a
register). -/
theorem T1TB (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : STB} {l : Lbl} (hR : ReachTB C D S)
    (hst : StepTB C D S l S') {a : Nat} (ha : l.mu a) :
    S.s.live a ∧ ¬ S.s.moved a ∧
      ((S.s.cp = .copy ∨ S.s.cp = .done) → S.s.ev (C.reg a) → S.s.rs a = .pinned) := by
  obtain ⟨I, _, T⟩ := InvTB.ofReach hf4 hf5 hR
  rcases hst.toStep with hs | ⟨rfl, _⟩
  · exact T1_inv I T hs ha
  · exact ha.elim

/-- **T2** for the base model with the abandon step added (the value read is a root, not a
register). -/
theorem T2TB (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : STB} (hR : ReachTB C D S) :
    (∀ x, Rch C S.s x → S.s.live x) ∧
    (postMark S.s → ∀ x, Rch C S.s x → S.s.mark x ∨ S.s.young (C.reg x)) ∧
    ((S.s.cp = .ended ∨ S.s.cp = .chosen) → ∀ x, Rch C S.s x → S.s.mark x) :=
  T2_inv (InvTB.ofReach hf4 hf5 hR).1

/-- **T3** for the base model with the abandon step added (the value read is a root, not a
register). -/
theorem T3TB (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : STB} (hR : ReachTB C D S)
    {t i j a1 e1 o1 a2 e2 o2 : Nat}
    (hr : S.s.runs C t) (hi : ¬ S.s.deep t i) (hj : ¬ S.s.deep t j)
    (h1 : S.s.slot t i = .ptr a1 e1 o1) (h2 : S.s.slot t j = .ptr a2 e2 o2) :
    S.s.oid a1 = o1 ∧ S.s.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) :=
  T3_inv (InvTB.ofReach hf4 hf5 hR).1 hr hi hj h1 h2

/-- **T4** for the base model with the abandon step added (the value read is a root, not a
register). -/
theorem T4TB (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : STB} (hR : ReachTB C D S)
    (h2 : S.s.rstage = 2) (hra : ∀ t, t < C.nt → S.s.rack t)
    (hc : ∀ c, c < C.nc → S.s.cnt c = S.s.r0 c) (hcc : S.s.ccnt = S.s.rc0) :
    (∀ x, Rch C S.s x → S.s.mark x) ∧ noSlow S.s ∧ entMarked C S.s :=
  T4_inv (InvTB.ofReach hf4 hf5 hR).1 h2 hra hc hcc

/-- **T5** for the base model with the abandon step added (the value read is a root, not a
register). -/
theorem T5TB (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : STB} {l : Lbl} (hR : ReachTB C D S)
    (hst : StepTB C D S l S') {a : Nat} (ha : l.mu a ∨ l.co a ∨ l.hd a) : S.s.live a := by
  obtain ⟨I, Sc, T⟩ := InvTB.ofReach hf4 hf5 hR
  rcases hst.toStep with hs | ⟨rfl, _⟩
  · exact T5_inv I Sc T hs ha
  · rcases ha with h | h | h <;> exact h.elim

/-- Every state of the base model is a state of the system with torn reads. -/
theorem Reach.toTB {s : St} (h : Reach C D s) : ReachTB C D ⟨s, fun _ _ => none⟩ := by
  induction h with
  | init => exact .init
  | step _ hst ih =>
    refine .step ih (.base _ _ _ hst ⟨?_, ?_, ?_, ?_⟩) <;>
      first
      | (intro u hu; rcases hu with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h)
      | (intro t h j hj; cases hj)

end

end Binman
