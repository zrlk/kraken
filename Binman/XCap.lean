import Binman.CexX

/-!
# Bounded mark buffers (G5)

The buffers of `Binman/XBuf.lean` have a capacity `K`. The push of step 1 reads the top index of
its own buffer; a write of step 2 lands at the index read.

* **The design** (`StepKC K false`): step 1 is taken only when the top read is below `K` (the
  capacity check). When the context finds its buffer full (top = `K`) it fails over to draining:
  `ovf` moves both buffers of its CPU into the collector's queue, under G2 (no push in flight on
  the CPU), and the push is retried. `ReachKC.toX`: every step is a step of `StepX true true`
  (`ovf` is the drain `fl`), so the simulation and T1 to T5 carry over (`ReachKC.sim`). `CapInv`:
  every top index is at most `K`, every push in flight read an index below `K`, and nothing is
  written at or beyond `K` (`ReachKC.cap`): no write past the end, and by `InvX` no lost entry.
* **Naive drop** (`StepKC K true`): step 1 may read a full buffer; the entry is then dropped (not
  written, top unchanged) and the push still counted. `lost_drop` (`K = 1`, one thread, F4 and F5
  on, G1 and G2 kept): the thread's slow path pushes `Y` into a full buffer and heals the field
  it loaded, so nothing pushes `Y` again; the round ends with `Y` reachable from the thread's slot
  and unmarked (T2 false), and choose frees it (`lost_drop_freed`).

A handler whose buffer is full while its thread is inside a push cannot drain under G2: `ovf` is
not enabled then (see GUARDS, G5).
-/

namespace Binman

open Classical

noncomputable section

/-- Step 2 with a capacity: the entries are written only below `K` (beyond, they are dropped). -/
def wrK (K : Nat) (S : SX) (c : Nat) (k : Bool) (p : PX) : SX :=
  if p.k < K then wrX true S c k p
  else { S with pf := up2 S.pf c k (some { p with w := true }) }

/-- Step 3 with a capacity: a dropped entry leaves the top index as it was; the push is counted. -/
def bumpK (K : Nat) (S : SX) (c : Nat) (k : Bool) (p : PX) : SX :=
  if p.k < K then bumpX true true S c k p
  else { S with cn := up2 S.cn c k (p.n + p.d), pf := up2 S.pf c k none }

variable (C : Cfg) (D : Design)

/-- The steps with capacity `K`. `dr = false`: the design (capacity check, fail over to draining).
`dr = true`: naive drop when full. Separate buffers and counters, G1 and G2 as in `StepX`. -/
inductive StepKC (K : Nat) (dr : Bool) : SX → Lbl → SX → Prop
  | quiet {S : SX} {l : Lbl} {s' : St} :
      Step C D S.s l s' → s'.buf = S.s.buf → s'.cnt = S.s.cnt → obsFree S.s s' →
      StepKC K dr S l { S with s := s' }
  /-- step 1, with the capacity check (G5) unless `dr` -/
  | push {S : SX} {l : Lbl} {s' : St} (c : Nat) (k : Bool) (E : Nat → Prop) (d : Nat) :
      Step C D S.s l s' → obsFree S.s s' → c < C.nc →
      (∀ c', c' ≠ c → s'.buf c' = S.s.buf c' ∧ s'.cnt c' = S.s.cnt c') →
      (∀ x, s'.buf c x ↔ S.s.buf c x ∨ E x) → s'.cnt c = S.s.cnt c + d →
      S.pf c k = none → (dr = false → S.top c k < K) →
      StepKC K dr S l (pushX true true S s' c k E d)
  | wr (S : SX) (c : Nat) (k : Bool) (p : PX) :
      S.pf c k = some p → p.w = false → StepKC K dr S {} (wrK K S c k p)
  | bump (S : SX) (c : Nat) (k : Bool) (p : PX) :
      S.pf c k = some p → p.w = true → StepKC K dr S {} (bumpK K S c k p)
  /-- the collector's drain (G2) -/
  | fl (S : SX) (c : Nat) : c < C.nc → S.idle c → StepKC K dr S {} (flX S c)
  /-- fail over to draining: a context that finds its buffer full drains both buffers of its
  CPU into the collector's queue (G2) -/
  | ovf (S : SX) (c : Nat) (k : Bool) :
      c < C.nc → S.top c k = K → S.idle c → StepKC K dr S {} (flX S c)
  | rS (S : SX) : S.s.cp = .trace → S.s.rstage = 0 → StepKC K dr S {} (rSX S)
  | rB5 (S : SX) (c : Nat) :
      D.f5 = true → S.s.rstage = 1 → c < C.nc → S.idle c → S.top c false = 0 →
      S.top c true = 0 → StepKC K dr S {} (rB5X S c)
  | rE5 (S : SX) :
      D.f5 = true → S.s.rstage = 2 → (∀ t, t < C.nt → S.s.rack t) →
      (∀ c, c < C.nc → S.idle c ∧ S.cnv c = S.r0x c) → S.s.ccnt = S.s.rc0 → S.s.sc = none →
      StepKC K dr S {} (rE5X S)
  | h3 (S : SX) :
      S.s.cp = .chosen → S.s.hsDone C → (∀ c, c < C.nc → S.idle c) → StepKC K dr S {} (h3X S)

inductive ReachKC (K : Nat) (dr : Bool) : SX → Prop
  | init : ReachKC K dr SX.init
  | step {S S' : SX} {l : Lbl} : ReachKC K dr S → StepKC C D K dr S l S' → ReachKC K dr S'

/-- The capacity invariant: no top index beyond `K`, every push in flight read an index below
`K`, and no entry at or beyond `K`. -/
structure CapInv (K : Nat) (S : SX) : Prop where
  top : ∀ c k, S.top c k ≤ K
  pf : ∀ c k p, S.pf c k = some p → p.k < K
  arr : ∀ c k i x, S.arr c k i x → i < K

variable {C D}

theorem CapInv.init (K : Nat) : CapInv K SX.init := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [SX.init]

/-- **Simulation.** Every reachable state of the design is a reachable state of `StepX true true`
(so `ReachX.sim`, `InvX` and T1 to T5 apply), and satisfies the capacity invariant. -/
theorem ReachKC.sim {K : Nat} {S : SX} (h : ReachKC C D K false S) :
    ReachX C D true true S ∧ CapInv K S := by
  induction h with
  | init => exact ⟨.init, CapInv.init K⟩
  | @step S0 S1 l _ hst ih =>
    obtain ⟨hX, I⟩ := ih
    have IX := hX.sim.2
    cases hst with
    | quiet hs hb hc hob => exact ⟨.step hX (StepX.quiet hs hb hc hob), I.top, I.pf, I.arr⟩
    | push c k E d hs hob hc hoth hb hn hpf hcap =>
      refine ⟨.step hX (StepX.push c k E d hs hob hc hoth hb hn hpf), ?_, ?_, I.arr⟩
      · intro c1 k1; exact I.top c1 k1
      · intro c1 k1 p hp
        simp only [pushX, up2_eq] at hp
        split at hp
        · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hp; simpa using hcap rfl
        · exact I.pf c1 k1 p hp
    | wr c k p hp hw =>
      have hk := I.pf c k p hp
      have e : wrK K S0 c k p = wrX true S0 c k p := by simp [wrK, hk]
      rw [e]
      refine ⟨.step hX (StepX.wr S0 c k p hp hw), I.top, ?_, ?_⟩
      · intro c1 k1 p1 hp1
        simp only [wrX, up2_eq] at hp1
        split at hp1
        · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hp1; exact hk
        · exact I.pf c1 k1 p1 hp1
      · intro c1 k1 i x hx
        simp only [wrX, up2_eq, ixd_true] at hx
        split at hx
        · rename_i h; obtain ⟨rfl, rfl⟩ := h
          by_cases hi : i = p.k
          · subst hi; exact hk
          · simp [upd, hi] at hx; exact I.arr c1 k1 i x hx
        · exact I.arr c1 k1 i x hx
    | bump c k p hp hw =>
      have hk := I.pf c k p hp
      have e : bumpK K S0 c k p = bumpX true true S0 c k p := by simp [bumpK, hk]
      rw [e]
      refine ⟨.step hX (StepX.bump S0 c k p hp hw), ?_, ?_, I.arr⟩
      · intro c1 k1
        simp only [bumpX, up2_eq, ixd_true]
        split
        · omega
        · exact I.top c1 k1
      · intro c1 k1 p1 hp1
        simp only [bumpX, up2_eq] at hp1
        split at hp1
        · cases hp1
        · exact I.pf c1 k1 p1 hp1
    | fl c hc hi =>
      refine ⟨.step hX (StepX.fl S0 c hc hi), ?_, I.pf, I.arr⟩
      intro c1 k1
      simp only [flX]
      by_cases h : c1 = c
      · subst h; simp
      · rw [upd_ne _ _ h]; exact I.top c1 k1
    | ovf c k hc _ hi =>
      refine ⟨.step hX (StepX.fl S0 c hc hi), ?_, I.pf, I.arr⟩
      intro c1 k1
      simp only [flX]
      by_cases h : c1 = c
      · subst h; simp
      · rw [upd_ne _ _ h]; exact I.top c1 k1
    | rS h1 h2 => exact ⟨.step hX (StepX.rS S0 h1 h2), I.top, I.pf, I.arr⟩
    | rB5 c hf h1 hc hi ht0 ht1 =>
      exact ⟨.step hX (StepX.rB5 S0 c hf h1 hc hi ht0 ht1), I.top, I.pf, I.arr⟩
    | rE5 hf h2 hra hcn hcc hsc =>
      exact ⟨.step hX (StepX.rE5 S0 hf h2 hra hcn hcc hsc), I.top, I.pf, I.arr⟩
    | h3 h1 h2 hi =>
      refine ⟨.step hX (StepX.h3 S0 h1 h2 hi), ?_, I.pf, I.arr⟩
      intro c1 k1; simp [h3X]

theorem ReachKC.reach {K : Nat} {S : SX} (h : ReachKC C D K false S) : Reach C D S.s :=
  h.sim.1.reach

/-- No lost entry: in the design, the ghost buffer of every CPU is the visible entries (below
the top, hence below `K`) and the entries of the pushes in flight. -/
theorem ReachKC.noLoss {K : Nat} {S : SX} (h : ReachKC C D K false S) (c x : Nat) :
    S.s.buf c x ↔ (∃ k i, i < S.top c k ∧ i < K ∧ S.arr c k i x) ∨
      ∃ k p, S.pf c k = some p ∧ p.E x := by
  obtain ⟨hX, I⟩ := h.sim
  rw [hX.sim.2.buf]
  simp only [SX.vis]
  constructor
  · rintro (⟨k, i, hi, hx⟩ | h2)
    · exact Or.inl ⟨k, i, hi, I.arr c k i x hx, hx⟩
    · exact Or.inr h2
  · rintro (⟨k, i, hi, -, hx⟩ | h2)
    · exact Or.inl ⟨k, i, hi, hx⟩
    · exact Or.inr h2

/-- No write past the end: every write of the design lands below `K`. -/
theorem ReachKC.cap {K : Nat} {S : SX} (h : ReachKC C D K false S) : CapInv K S := h.sim.2

theorem T2k (hf4 : D.f4 = true) (hf5 : D.f5 = true) {K : Nat} {S : SX}
    (hR : ReachKC C D K false S) :
    (∀ x, Rch C S.s x → S.s.live x) ∧
    (postMark S.s → ∀ x, Rch C S.s x → S.s.mark x ∨ S.s.young (C.reg x)) ∧
    ((S.s.cp = .ended ∨ S.s.cp = .chosen) → ∀ x, Rch C S.s x → S.s.mark x) :=
  T2 hf4 hf5 hR.reach

/-- The labels of the steps that access an object are base steps. -/
theorem StepKC.base {K : Nat} {dr : Bool} {S S' : SX} {l : Lbl} (h : StepKC C D K dr S l S')
    {a : Nat} (ha : l.mu a ∨ l.co a ∨ l.hd a) : ∃ s', Step C D S.s l s' ∧ S'.s = s' := by
  cases h with
  | quiet hs => exact ⟨_, hs, rfl⟩
  | push c k E d hs => exact ⟨_, hs, rfl⟩
  | _ => simp at ha

theorem T1k (hf4 : D.f4 = true) (hf5 : D.f5 = true) {K : Nat} {S S' : SX} {l : Lbl}
    (hR : ReachKC C D K false S) (hst : StepKC C D K false S l S') {a : Nat} (ha : l.mu a) :
    S.s.live a ∧ ¬ S.s.moved a ∧
      ((S.s.cp = .copy ∨ S.s.cp = .done) → S.s.ev (C.reg a) → S.s.rs a = .pinned) := by
  obtain ⟨_, hs, -⟩ := hst.base (Or.inl ha)
  exact T1 hf4 hf5 hR.reach hs ha

theorem T4k (hf4 : D.f4 = true) (hf5 : D.f5 = true) {K : Nat} {S : SX}
    (hR : ReachKC C D K false S) (h2 : S.s.rstage = 2) (hra : ∀ t, t < C.nt → S.s.rack t)
    (hc : ∀ c, c < C.nc → S.idle c ∧ S.cnv c = S.r0x c) (hcc : S.s.ccnt = S.s.rc0) :
    (∀ x, Rch C S.s x → S.s.mark x) ∧ noSlow S.s ∧ entMarked C S.s :=
  T4x hf4 hf5 hR.sim.1 h2 hra hc hcc

theorem T5k (hf4 : D.f4 = true) (hf5 : D.f5 = true) {K : Nat} {S S' : SX} {l : Lbl}
    (hR : ReachKC C D K false S) (hst : StepKC C D K false S l S') {a : Nat}
    (ha : l.mu a ∨ l.co a ∨ l.hd a) : S.s.live a := by
  obtain ⟨_, hs, -⟩ := hst.base ha
  exact T5 hf4 hf5 hR.reach hs ha

end

end Binman
