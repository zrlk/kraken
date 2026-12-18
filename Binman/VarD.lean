import Binman.Theorems

/-!
# Variant (d): a thread copies a small object itself

In a relocation epoch, when the slow path of a context (a thread, or a handler over it) meets
an object of the evacuation set that is neither pinned nor moved, variant (a) pins it. Variant
(d) lets the context copy the object instead and race to install the copy, as the mutators of
ZGC do. The copy is the mutator's own work; the install is the same compare-and-swap on the old
object's header as the collector's.

**The claim.** In this model at most one copy of an object is in flight: the copy step is a
claim on the header (untouched and unclaimed to claimed, a compare-and-swap), so the collector
and the threads share the one record `St.cop` of copies made and not yet installed. The install
is the existing step `ins` (claimed and untouched to moved). A pin still wins against a claim:
the install then fails and the copy is discarded. Copies that race without a claim (several
copies of one object at once, the first install wins) are not modelled here.

**The rule for when a context may copy.** `early = true` is the rule as first written: a context
copies whenever its slow path would pin (any relocation epoch, so also before the H3 handshake
is complete). `Binman/CexD.lean` shows that this loses a store. `early = false` adds rule D-1:
a context copies only once the collector has published that the H3 handshake is complete
(`cp = copy`); before that, it pins as in variant (a).

With rule D-1 the thread's copy step has exactly the effect of the collector's copy step, and
its guard implies the collector's: every reachable state of variant (d) is a reachable state of
variant (a) (`ReachVD.reach`), so T2, T3, T4 and T6 carry over unchanged. T1 and T5 speak of
steps; they are restated for the steps of variant (d) (`T1d`, `T5d`): the copy step is the one
mutator access to an unpinned object of the evacuation set, and it happens only under the
claim, while the object is untouched.

The size bound ("small") is a cost rule; the model has no object sizes.
-/

namespace Binman

open Classical

noncomputable section

variable (C : Cfg) (D : Design)

/-- A context's copy of `x` to the free address `b`, with the claim (the same effect as the
collector's copy step `cpy`). -/
def tcpSt (s : St) (x b : Nat) : St :=
  { s with live := upd s.live b True, fld := upd s.fld b (s.fld x),
           oid := upd s.oid b (s.oid x), mark := upd s.mark b True,
           cop := upd s.cop x (some b) }

/-- The steps of variant (d): the steps of the base model, and the copy by a context in its
slow path. Its guard: the context is in the slow path of a load that returned `x`; copying is
allowed (`cp = copy`, or with `early` also while H3 is in progress); `x` is in the evacuation
set, marked, untouched (header) and unclaimed (the claim compare-and-swap succeeds); `b` is
free memory outside the evacuation set (obligation P4, the thread's own allocation buffer). The
context reads the data of `x` (`mu`) and compare-and-swaps its header (`hd`). -/
inductive StepVD (early : Bool) : St → Lbl → St → Prop
  | base {s : St} {l : Lbl} {s' : St} : Step C D s l s' → StepVD early s l s'
  | tcp (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) (x e o b : Nat) :
      s.pc t h = .slow a f j sr (.ptr x e o) →
      (s.cp = .copy ∨ (early = true ∧ s.cp = .h3wait)) →
      s.ev (C.reg x) → s.mark x → s.rs x = .untouched → s.cop x = none → s.avail C b →
      (∀ u, C.tid u ≠ b) →
      StepVD early s { mu := fun y => y = x, hd := fun y => y = x } (tcpSt s x b)

/-- Reachable states of variant (d). -/
inductive ReachVD (early : Bool) : St → Prop
  | init : ReachVD early init
  | step {s s' : St} {l : Lbl} : ReachVD early s → StepVD C D early s l s' → ReachVD early s'

end

variable {C : Cfg} {D : Design}

/-- With rule D-1 a context's copy is a collector copy step. -/
theorem tcp_is_cpy {s : St} {x b : Nat} (hc : s.cp = .copy) (hev : s.ev (C.reg x))
    (hm : s.mark x) (hrs : s.rs x = .untouched) (hco : s.cop x = none) (hav : s.avail C b)
    (ht : ∀ u, C.tid u ≠ b) :
    Step C D s { co := fun y => y = x } (tcpSt s x b) :=
  Step.cpy s x b hc hev hm hrs hco hav ht

/-- Every reachable state of the base model is reachable in variant (d). -/
theorem ReachVD.ofReach {early : Bool} {s : St} (h : Reach C D s) : ReachVD C D early s := by
  induction h with
  | init => exact .init
  | step _ hst ih => exact .step ih (.base hst)

/-- **Simulation**: with rule D-1, every reachable state of variant (d) is a reachable state of
the base model. -/
theorem ReachVD.reach {s : St} (h : ReachVD C D false s) : Reach C D s := by
  induction h with
  | init => exact .init
  | step _ hst ih =>
    cases hst with
    | base h => exact .step ih h
    | tcp t h a f j sr x e o b _ hcp hev hm hrs hco hav htd =>
      rcases hcp with hc | ⟨hc, _⟩
      · exact .step ih (tcp_is_cpy hc hev hm hrs hco hav htd)
      · cases hc

/-- The whole invariant holds in variant (d) with rule D-1. -/
theorem Inv.ofReachD (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St}
    (h : ReachVD C D false s) : Inv C s :=
  Inv.ofReach hf4 hf5 h.reach

/-- **T1 for variant (d)**: a mutator context reads or writes only through an address that is
live and not moved; once copying may have started, an object of the evacuation set it accesses
is pinned, or the access is the context's own copy of it: the object is untouched and was
unclaimed, the step claims it, and the copy holds the object's fields. -/
theorem T1d (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hR : ReachVD C D false s) (hst : StepVD C D false s l s') {a : Nat} (ha : l.mu a) :
    s.live a ∧ ¬ s.moved a ∧ ((s.cp = .copy ∨ s.cp = .done) → s.ev (C.reg a) →
      s.rs a = .pinned ∨
      (s.rs a = .untouched ∧ s.cop a = none ∧ ∃ b, s'.cop a = some b ∧ s'.fld b = s.fld a)) := by
  cases hst with
  | base h =>
    obtain ⟨h1, h2, h3⟩ := T1 hf4 hf5 hR.reach h ha
    exact ⟨h1, h2, fun hc hev => .inl (h3 hc hev)⟩
  | tcp t h a' f j sr x e o b _ _ hev hm hrs hco _ _ =>
    have hax : a = x := ha
    subst hax
    obtain ⟨_, I⟩ := Inv.ofReachD hf4 hf5 hR
    refine ⟨(I.markL a hm).resolve_right (fun h => h.2 hev), ?_,
      fun _ _ => .inr ⟨hrs, hco, b, ?_, ?_⟩⟩
    · rintro ⟨c, hc⟩; rw [hrs] at hc; cases hc
    · simp [tcpSt]
    · simp [tcpSt]

/-- **T5 for variant (d)**: no step touches a freed address. -/
theorem T5d (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hR : ReachVD C D false s) (hst : StepVD C D false s l s') {a : Nat}
    (ha : l.mu a ∨ l.co a ∨ l.hd a) : s.live a := by
  cases hst with
  | base h => exact T5 hf4 hf5 hR.reach h ha
  | tcp t h a' f j sr x e o b _ _ hev hm _ _ _ _ =>
    have hax : a = x := by
      rcases ha with h | h | h
      · exact h
      · exact False.elim h
      · exact h
    subst hax
    obtain ⟨_, I⟩ := Inv.ofReachD hf4 hf5 hR
    exact (I.markL a hm).resolve_right (fun h => h.2 hev)

/-- **T2 for variant (d)**. -/
theorem T2d (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (hR : ReachVD C D false s) :
    (∀ x, Rch C s x → s.live x) ∧
    (postMark s → ∀ x, Rch C s x → s.mark x ∨ s.young (C.reg x)) ∧
    ((s.cp = .ended ∨ s.cp = .chosen) → ∀ x, Rch C s x → s.mark x) :=
  T2 hf4 hf5 hR.reach

/-- **T3 for variant (d)**. -/
theorem T3d (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (hR : ReachVD C D false s)
    {t i j a1 e1 o1 a2 e2 o2 : Nat}
    (hr : s.runs C t) (hi : ¬ s.deep t i) (hj : ¬ s.deep t j)
    (h1 : s.slot t i = .ptr a1 e1 o1) (h2 : s.slot t j = .ptr a2 e2 o2) :
    s.oid a1 = o1 ∧ s.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) :=
  T3 hf4 hf5 hR.reach hr hi hj h1 h2

/-- **T4 for variant (d)**. -/
theorem T4d (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (hR : ReachVD C D false s)
    (h2 : s.rstage = 2) (hra : ∀ t, t < C.nt → s.rack t) (hc : ∀ c, c < C.nc → s.cnt c = s.r0 c)
    (hcc : s.ccnt = s.rc0) :
    (∀ x, Rch C s x → s.mark x) ∧ noSlow s ∧ entMarked C s :=
  T4 hf4 hf5 hR.reach h2 hra hc hcc

/-- **T6 for variant (d)**: the slow path (pin or forward, and push) is that of variant (a)
(T6); the copy step does not read the mask either, and its guard reads only the global
collector phase, the header, the mark bit and the context's own program counter. -/
theorem T6d_copy (s : St) (x b : Nat) (m : Nat → Nat) :
    tcpSt { s with seen := m } x b = { tcpSt s x b with seen := m } := rfl

end Binman
