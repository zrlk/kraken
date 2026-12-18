import Binman.Theorems

/-!
# Separate mark buffers for thread and handler context

The base model pushes onto a CPU's mark buffer, and bumps its push counter, in one atomic step.
Here a push is split into three steps, and a handler may run between them on the same CPU:

1. **read**: the pushing context reads the top index of its buffer and its counter. The base step
   (the slow path, the allocation, the root heal) happens here, in full: the ghost base state
   records the entries as buffered and the push as counted;
2. **write** (`wr`): the entries are written at the top index that was read;
3. **bump** (`bump`): the top index read plus one, and the counter read plus the pushes, are
   written back.

Each CPU has two buffers and two counters, indexed by a `Bool`: `false` for thread context (the
kernel at a safe point uses it too), `true` for handler context. The switches `sb` and `sc`
select whether the buffers and the counters are separate (`true`) or one per CPU shared by both
contexts (`false`): `StepX true true` is the design (separate buffers and separate counters),
`StepX false true` shares the buffer, `StepX true false` shares the counter.

Guards (both checked by the runtime, not assumed):
* **G1**: per CPU and context, at most one push is in flight (`pf c k = none` at a read).
  A handler runs with interrupts off, so no handler interrupts a handler's push; a thread is not
  preempted inside a push (no safe point inside a slow path, an allocation or a root heal).
* **G2**: the collector's drain of CPU `c` (`fl`), the round's observation of `c` (`rB5`), the
  final counter comparison (`rE5`) and the discard at H3 (`h3`) act only when no push is in flight
  on `c` (`SX.idle`). They run on `c` at a safe point with interrupts off.
The round's start (`rS`) reads the counters remotely, with pushes in flight; it needs no guard.

`ReachX.sim`: every reachable state of `StepX true true` maps onto a reachable state of the base
model (its ghost base state), so T1 to T6 carry over (`T1x` to `T5x`); the concrete buffers and
counters are tied to the ghost ones by `InvX`. Counterexamples for the shared variants are in
`Binman/CexX.lean`, a witness of an interleaved push in `Binman/WitnessX.lean`.
-/

namespace Binman

open Classical

noncomputable section

/-- A push in flight: the top index read, the counter read, the number of pushes counted, the
entries, and whether they are written. -/
structure PX where
  k : Nat
  n : Nat
  d : Nat
  E : Nat → Prop
  w : Bool

/-- Point update of a function of a CPU and a context. -/
def up2 {β : Sort _} (f : Nat → Bool → β) (c : Nat) (k : Bool) (v : β) : Nat → Bool → β :=
  upd f c (upd (f c) k v)

/-- A state: the ghost base state, the buffers (per CPU and index, an array of entry sets), their
top indices, the counters, the pushes in flight (per CPU and context) and the counters read at
the round's start. -/
structure SX where
  s : St
  arr : Nat → Bool → Nat → Nat → Prop
  top : Nat → Bool → Nat
  cn : Nat → Bool → Nat
  pf : Nat → Bool → Option PX
  r0x : Nat → Nat

namespace SX

/-- The entries visible in CPU `c`'s buffers: below a top index. -/
def vis (S : SX) (c x : Nat) : Prop := ∃ k i, i < S.top c k ∧ S.arr c k i x

/-- The counter of CPU `c` as the collector reads it. -/
def cnv (S : SX) (c : Nat) : Nat := S.cn c false + S.cn c true

/-- No push in flight on CPU `c` (G2). -/
def idle (S : SX) (c : Nat) : Prop := S.pf c false = none ∧ S.pf c true = none

end SX

def SX.init : SX :=
  ⟨Binman.init, fun _ _ _ _ => False, fun _ _ => 0, fun _ _ => 0, fun _ _ => none, fun _ => 0⟩

/-- The buffer or counter a context uses: its own if separate, else index `false`. -/
def ixd (sep k : Bool) : Bool := if sep then k else false

/-- A base step that neither starts, observes nor ends the final round, nor discards the
buffers (those steps have their own concrete rules). -/
def obsFree (s s' : St) : Prop :=
  s'.r0 = s.r0 ∧ s'.rbuf = s.rbuf ∧ ¬ (s.rstage = 0 ∧ s'.rstage = 1) ∧
  (s'.cp = .ended → s.cp = .ended) ∧ (s'.cp = .h3wait → s.cp = .h3wait)

/-- Step 1 of a push by context `k` on CPU `c`: the base step to `s'`, the read of the top and
the counter. -/
def pushX (sb sc : Bool) (S : SX) (s' : St) (c : Nat) (k : Bool) (E : Nat → Prop) (d : Nat) : SX :=
  { S with s := s',
           pf := up2 S.pf c k (some ⟨S.top c (ixd sb k), S.cn c (ixd sc k), d, E, false⟩) }

/-- Step 2: write the entries at the top index read. -/
def wrX (sb : Bool) (S : SX) (c : Nat) (k : Bool) (p : PX) : SX :=
  { S with arr := up2 S.arr c (ixd sb k) (upd (S.arr c (ixd sb k)) p.k p.E),
           pf := up2 S.pf c k (some { p with w := true }) }

/-- Step 3: write the top index read plus one and the counter read plus the pushes. -/
def bumpX (sb sc : Bool) (S : SX) (c : Nat) (k : Bool) (p : PX) : SX :=
  { S with top := up2 S.top c (ixd sb k) (p.k + 1),
           cn := up2 S.cn c (ixd sc k) (p.n + p.d),
           pf := up2 S.pf c k none }

/-- The collector drains CPU `c`'s buffers into its queue. -/
def flX (S : SX) (c : Nat) : SX :=
  { S with s := { S.s with q := fun x => S.s.q x ∨ S.vis c x,
                           buf := upd S.s.buf c (fun _ => False) },
           top := upd S.top c (fun _ => 0) }

/-- The round starts: the counters are read (remotely). -/
def rSX (S : SX) : SX :=
  { S with s := { S.s with rstage := 1, r0 := S.s.cnt, rc0 := S.s.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False },
           r0x := S.cnv }

def rB5X (S : SX) (c : Nat) : SX := { S with s := { S.s with rbuf := upd S.s.rbuf c True } }

def rE5X (S : SX) : SX := { S with s := { S.s with cp := .ended, rstage := 0 } }

def h3X (S : SX) : SX :=
  { S with s := { S.s with ep := S.s.ep + 1, cp := .h3wait, q := fun _ => False,
                           buf := fun _ _ => False },
           top := fun _ _ => 0 }

variable (C : Cfg) (D : Design)

/-- The steps. -/
inductive StepX (sb sc : Bool) : SX → Lbl → SX → Prop
  /-- a base step that does not touch a buffer or a counter -/
  | quiet {S : SX} {l : Lbl} {s' : St} :
      Step C D S.s l s' → s'.buf = S.s.buf → s'.cnt = S.s.cnt → obsFree S.s s' →
      StepX sb sc S l { S with s := s' }
  /-- step 1 of a push: a base step that adds the entries `E` to CPU `c`'s buffer and counts
  `d` pushes, by context `k` (G1: none of its pushes in flight) -/
  | push {S : SX} {l : Lbl} {s' : St} (c : Nat) (k : Bool) (E : Nat → Prop) (d : Nat) :
      Step C D S.s l s' → obsFree S.s s' → c < C.nc →
      (∀ c', c' ≠ c → s'.buf c' = S.s.buf c' ∧ s'.cnt c' = S.s.cnt c') →
      (∀ x, s'.buf c x ↔ S.s.buf c x ∨ E x) → s'.cnt c = S.s.cnt c + d →
      S.pf c k = none →
      StepX sb sc S l (pushX sb sc S s' c k E d)
  | wr (S : SX) (c : Nat) (k : Bool) (p : PX) :
      S.pf c k = some p → p.w = false → StepX sb sc S {} (wrX sb S c k p)
  | bump (S : SX) (c : Nat) (k : Bool) (p : PX) :
      S.pf c k = some p → p.w = true → StepX sb sc S {} (bumpX sb sc S c k p)
  /-- the drain (G2) -/
  | fl (S : SX) (c : Nat) : c < C.nc → S.idle c → StepX sb sc S {} (flX S c)
  | rS (S : SX) : S.s.cp = .trace → S.s.rstage = 0 → StepX sb sc S {} (rSX S)
  /-- the observation (G2): both top indices are zero -/
  | rB5 (S : SX) (c : Nat) :
      D.f5 = true → S.s.rstage = 1 → c < C.nc → S.idle c → S.top c false = 0 →
      S.top c true = 0 → StepX sb sc S {} (rB5X S c)
  /-- the end of the round: the counters compared (G2) -/
  | rE5 (S : SX) :
      D.f5 = true → S.s.rstage = 2 → (∀ t, t < C.nt → S.s.rack t) →
      (∀ c, c < C.nc → S.idle c ∧ S.cnv c = S.r0x c) → S.s.ccnt = S.s.rc0 → S.s.sc = none →
      StepX sb sc S {} (rE5X S)
  /-- H3 discards the buffers (G2) -/
  | h3 (S : SX) :
      S.s.cp = .chosen → S.s.hsDone C → (∀ c, c < C.nc → S.idle c) → StepX sb sc S {} (h3X S)

inductive ReachX (sb sc : Bool) : SX → Prop
  | init : ReachX sb sc SX.init
  | step {S S' : SX} {l : Lbl} : ReachX sb sc S → StepX C D sb sc S l S' → ReachX sb sc S'

/-- Pushes counted but not yet written back. -/
def pd : Option PX → Nat
  | none => 0
  | some p => p.d

/-- The concrete buffers and counters against the ghost ones (separate buffers and counters). -/
structure InvX (S : SX) : Prop where
  pnc : ∀ c k p, S.pf c k = some p → c < C.nc
  buf : ∀ c x, S.s.buf c x ↔ S.vis c x ∨ ∃ k p, S.pf c k = some p ∧ p.E x
  cnt : ∀ c, S.s.cnt c = S.cnv c + pd (S.pf c false) + pd (S.pf c true)
  rd : ∀ c k p, S.pf c k = some p → p.k = S.top c k ∧ p.n = S.cn c k
  wr : ∀ c k p, S.pf c k = some p → p.w = true → ∀ x, S.arr c k p.k x ↔ p.E x
  r0 : ∀ c, S.r0x c ≤ S.s.r0 c ∧ S.s.r0 c ≤ S.s.cnt c

variable {C D}

@[simp] theorem ixd_true (k : Bool) : ixd true k = k := by simp [ixd]
@[simp] theorem ixd_false (k : Bool) : ixd false k = false := by simp [ixd]

theorem up2_eq {β : Sort _} (f : Nat → Bool → β) (c c' : Nat) (k k' : Bool) (v : β) :
    up2 f c k v c' k' = if c' = c ∧ k' = k then v else f c' k' := by
  by_cases h1 : c' = c <;> by_cases h2 : k' = k <;> simp [up2, upd, h1, h2]

theorem InvX.idle_buf {S : SX} (I : InvX C S) {c : Nat} (h : S.idle c) (x : Nat) :
    S.s.buf c x ↔ S.vis c x := by
  rw [I.buf]; constructor
  · rintro (h1 | ⟨k, p, hp, _⟩)
    · exact h1
    · cases k
      · rw [h.1] at hp; cases hp
      · rw [h.2] at hp; cases hp
  · exact Or.inl

theorem InvX.idle_cnt {S : SX} (I : InvX C S) {c : Nat} (h : S.idle c) :
    S.s.cnt c = S.cnv c := by
  rw [I.cnt, h.1, h.2]; rfl

theorem InvX.init : InvX C SX.init := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [SX.init, Binman.init, SX.vis, SX.cnv, pd]

theorem vis_top0 {S : SX} {c : Nat} (h0 : S.top c false = 0) (h1 : S.top c true = 0) (x : Nat) :
    ¬ S.vis c x := by
  rintro ⟨k, i, hi, _⟩; cases k
  · rw [h0] at hi; omega
  · rw [h1] at hi; omega

theorem InvX.push {S : SX} (I : InvX C S) {s' : St} {c : Nat} {k : Bool} {E : Nat → Prop}
    {d : Nat} (hob : obsFree S.s s') (hc : c < C.nc)
    (hoth : ∀ c', c' ≠ c → s'.buf c' = S.s.buf c' ∧ s'.cnt c' = S.s.cnt c')
    (hb : ∀ x, s'.buf c x ↔ S.s.buf c x ∨ E x) (hn : s'.cnt c = S.s.cnt c + d)
    (hpf : S.pf c k = none) : InvX C (pushX true true S s' c k E d) := by
  obtain ⟨hr0, -, -, -, -⟩ := hob
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 k1 p hp
    simp only [pushX, up2_eq] at hp
    split at hp
    · rename_i h; rw [h.1]; exact hc
    · exact I.pnc c1 k1 p hp
  · intro c1 x
    simp only [pushX, SX.vis, up2_eq]
    by_cases h1 : c1 = c
    · subst h1
      rw [hb, I.buf]; simp only [SX.vis]
      constructor
      · rintro ((hv | ⟨k1, p, hp, hx⟩) | hE)
        · exact Or.inl hv
        · refine Or.inr ⟨k1, p, ?_, hx⟩
          have : k1 ≠ k := by rintro rfl; rw [hpf] at hp; cases hp
          simp [this, hp]
        · exact Or.inr ⟨k, ⟨S.top c1 k, S.cn c1 k, d, E, false⟩, by simp, hE⟩
      · rintro (hv | ⟨k1, p, hp, hx⟩)
        · exact Or.inl (Or.inl hv)
        · by_cases hk : k1 = k
          · subst hk; simp at hp; subst hp; exact Or.inr hx
          · simp [hk] at hp; exact Or.inl (Or.inr ⟨k1, p, hp, hx⟩)
    · rw [(hoth c1 h1).1, I.buf]; simp [SX.vis, h1]
  · intro c1
    simp only [pushX, SX.cnv, up2_eq]
    by_cases h1 : c1 = c
    · subst h1; rw [hn, I.cnt]; simp only [SX.cnv]
      cases k <;> simp_all [pd] <;> split <;> omega
    · rw [(hoth c1 h1).2, I.cnt]; simp [SX.cnv, h1]
  · intro c1 k1 p hp
    simp only [pushX, up2_eq] at hp
    split at hp
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hp; simp [pushX]
    · exact I.rd c1 k1 p hp
  · intro c1 k1 p hp hw
    simp only [pushX, up2_eq] at hp
    split at hp
    · cases hp; cases hw
    · exact I.wr c1 k1 p hp hw
  · intro c1
    simp only [pushX]
    refine ⟨hr0 ▸ (I.r0 c1).1, ?_⟩
    rw [hr0]
    by_cases h1 : c1 = c
    · subst h1; rw [hn]; have := (I.r0 c1).2; omega
    · rw [(hoth c1 h1).2]; exact (I.r0 c1).2

theorem InvX.write {S : SX} (I : InvX C S) {c : Nat} {k : Bool} {p : PX} (hp : S.pf c k = some p) :
    InvX C (wrX true S c k p) := by
  have hk := (I.rd c k p hp).1
  have hvis : ∀ c1 x, (wrX true S c k p).vis c1 x ↔ S.vis c1 x := by
    intro c1 x
    simp only [wrX, SX.vis, up2_eq, ixd_true]
    constructor
    · rintro ⟨k1, i, hi, hx⟩
      refine ⟨k1, i, hi, ?_⟩
      split at hx
      · rename_i h; obtain ⟨rfl, rfl⟩ := h
        have : i ≠ p.k := by omega
        simpa [upd, this] using hx
      · exact hx
    · rintro ⟨k1, i, hi, hx⟩
      refine ⟨k1, i, hi, ?_⟩
      split
      · rename_i h; obtain ⟨rfl, rfl⟩ := h
        have : i ≠ p.k := by omega
        simpa [upd, this] using hx
      · exact hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 k1 p1 hp1
    simp only [wrX, up2_eq] at hp1
    split at hp1
    · rename_i h; rw [h.1]; exact I.pnc c k p hp
    · exact I.pnc c1 k1 p1 hp1
  · intro c1 x
    rw [hvis]; simp only [wrX]; rw [I.buf]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨k1, p1, hp1, hx⟩
      by_cases h : c1 = c ∧ k1 = k
      · obtain ⟨rfl, rfl⟩ := h
        exact ⟨k1, { p with w := true }, by simp [up2_eq], by rw [hp] at hp1; cases hp1; exact hx⟩
      · exact ⟨k1, p1, by simp only [up2_eq, h, ite_false]; exact hp1, hx⟩
    · rintro ⟨k1, p1, hp1, hx⟩
      simp only [up2_eq] at hp1
      split at hp1
      · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hp1; exact ⟨k1, p, hp, hx⟩
      · exact ⟨k1, p1, hp1, hx⟩
  · intro c1
    simp only [wrX, SX.cnv, up2_eq]; rw [I.cnt]; simp only [SX.cnv]
    by_cases h : c1 = c
    · subst h; cases k <;> simp [hp, pd]
    · simp [h]
  · intro c1 k1 p1 hp1
    simp only [wrX, up2_eq] at hp1 ⊢
    split at hp1
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hp1; exact I.rd c1 k1 p hp
    · exact I.rd c1 k1 p1 hp1
  · intro c1 k1 p1 hp1 _ x
    simp only [wrX, up2_eq, ixd_true] at hp1 ⊢
    split at hp1
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hp1; simp
    · rename_i h
      have hw1 : p1.w = true := by assumption
      simp only [h, ite_false]; exact I.wr c1 k1 p1 hp1 hw1 x
  · exact I.r0

theorem InvX.bump {S : SX} (I : InvX C S) {c : Nat} {k : Bool} {p : PX} (hp : S.pf c k = some p)
    (hw : p.w = true) : InvX C (bumpX true true S c k p) := by
  obtain ⟨hk, hn⟩ := I.rd c k p hp
  have hvis : ∀ x, (bumpX true true S c k p).vis c x ↔ S.vis c x ∨ p.E x := by
    intro x
    simp only [bumpX, SX.vis, up2_eq, ixd_true]
    constructor
    · rintro ⟨k1, i, hi, hx⟩
      split at hi
      · rename_i h; obtain ⟨-, rfl⟩ := h
        by_cases hi' : i = p.k
        · subst hi'; exact Or.inr ((I.wr c k1 p hp hw x).1 hx)
        · exact Or.inl ⟨k1, i, by omega, hx⟩
      · exact Or.inl ⟨k1, i, hi, hx⟩
    · rintro (⟨k1, i, hi, hx⟩ | hx)
      · refine ⟨k1, i, ?_, hx⟩
        split
        · rename_i h; obtain ⟨-, rfl⟩ := h; omega
        · exact hi
      · exact ⟨k, p.k, by simp, (I.wr c k p hp hw x).2 hx⟩
  have hvis' : ∀ c1 x, c1 ≠ c → ((bumpX true true S c k p).vis c1 x ↔ S.vis c1 x) := by
    intro c1 x h
    simp [bumpX, SX.vis, up2_eq, h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 k1 p1 hp1
    simp only [bumpX, up2_eq] at hp1
    split at hp1
    · cases hp1
    · exact I.pnc c1 k1 p1 hp1
  · intro c1 x
    show S.s.buf c1 x ↔ (bumpX true true S c k p).vis c1 x ∨
      ∃ k1 p1, up2 S.pf c k none c1 k1 = some p1 ∧ p1.E x
    rw [I.buf]
    by_cases h1 : c1 = c
    · subst h1; rw [hvis]
      constructor
      · rintro (hv | ⟨k1, p1, hp1, hx⟩)
        · exact Or.inl (Or.inl hv)
        · by_cases hk1 : k1 = k
          · subst hk1; rw [hp] at hp1; cases hp1; exact Or.inl (Or.inr hx)
          · exact Or.inr ⟨k1, p1, by simp [up2_eq, hk1, hp1], hx⟩
      · rintro ((hv | hx) | ⟨k1, p1, hp1, hx⟩)
        · exact Or.inl hv
        · exact Or.inr ⟨k, p, hp, hx⟩
        · simp only [up2_eq] at hp1
          split at hp1
          · cases hp1
          · exact Or.inr ⟨k1, p1, hp1, hx⟩
    · rw [hvis' c1 x h1]
      apply or_congr Iff.rfl
      simp [up2_eq, h1]
  · intro c1
    simp only [bumpX, SX.cnv, up2_eq, ixd_true]; rw [I.cnt]; simp only [SX.cnv]
    by_cases h : c1 = c
    · subst h; cases k <;> simp_all [pd] <;> first | omega | (split <;> omega)
    · simp [h]
  · intro c1 k1 p1 hp1
    simp only [bumpX, up2_eq, ixd_true] at hp1 ⊢
    split at hp1
    · cases hp1
    · rename_i h; simp only [h, ite_false]; exact I.rd c1 k1 p1 hp1
  · intro c1 k1 p1 hp1 hw1 x
    simp only [bumpX, up2_eq] at hp1 ⊢
    split at hp1
    · cases hp1
    · exact I.wr c1 k1 p1 hp1 hw1 x
  · exact I.r0

theorem InvX.quiet {S : SX} (I : InvX C S) {s' : St} (hb : s'.buf = S.s.buf)
    (hc : s'.cnt = S.s.cnt) (hob : obsFree S.s s') : InvX C { S with s := s' } := by
  obtain ⟨hr0, -⟩ := hob
  refine ⟨I.pnc, ?_, ?_, I.rd, I.wr, ?_⟩
  · intro c x; simp only [hb]; exact I.buf c x
  · intro c; simp only [hc]; exact I.cnt c
  · intro c; simp only [hr0, hc]; exact I.r0 c

theorem InvX.fl {S : SX} (I : InvX C S) {c : Nat} (hi : S.idle c) : InvX C (flX S c) := by
  refine ⟨I.pnc, ?_, I.cnt, ?_, I.wr, I.r0⟩
  · intro c1 x
    simp only [flX, SX.vis]
    by_cases h : c1 = c
    · subst h
      simp only [upd_same]
      constructor
      · intro h; exact h.elim
      · rintro (⟨k, i, hi', _⟩ | ⟨k, p, hp, _⟩)
        · omega
        · cases k
          · rw [hi.1] at hp; cases hp
          · rw [hi.2] at hp; cases hp
    · rw [upd_ne _ _ h, upd_ne _ _ h]; exact I.buf c1 x
  · intro c1 k p hp
    simp only [flX] at hp ⊢
    by_cases h : c1 = c
    · subst h; cases k
      · rw [hi.1] at hp; cases hp
      · rw [hi.2] at hp; cases hp
    · rw [upd_ne _ _ h]; exact I.rd c1 k p hp

theorem InvX.rS {S : SX} (I : InvX C S) : InvX C (rSX S) := by
  refine ⟨I.pnc, I.buf, I.cnt, I.rd, I.wr, ?_⟩
  intro c; simp only [rSX]; refine ⟨?_, Nat.le_refl _⟩
  rw [I.cnt]; omega

theorem InvX.h3 {S : SX} (I : InvX C S) (hi : ∀ c, c < C.nc → S.idle c) : InvX C (h3X S) := by
  have hn : ∀ c k, S.pf c k = none := by
    intro c k
    rcases h : S.pf c k with _ | p
    · rfl
    · have hc := I.pnc c k p h
      cases k
      · rw [(hi c hc).1] at h; cases h
      · rw [(hi c hc).2] at h; cases h
  refine ⟨I.pnc, ?_, I.cnt, fun c k p hp => ?_, fun c k p hp => ?_, I.r0⟩
  · intro c x; simp [h3X, SX.vis, hn]
  · simp [h3X, hn] at hp
  · simp [h3X, hn] at hp

/-- **Simulation.** Every reachable state of the design (separate buffers and counters) has a
reachable ghost base state, and the concrete buffers and counters agree with the ghost ones. -/
theorem ReachX.sim {S : SX} (h : ReachX C D true true S) : Reach C D S.s ∧ InvX C S := by
  induction h with
  | init => exact ⟨.init, InvX.init⟩
  | @step S0 S1 l _ hst ih =>
    obtain ⟨hR, I⟩ := ih
    cases hst with
    | quiet hs hb hc hob => exact ⟨.step hR hs, I.quiet hb hc hob⟩
    | push c k E d hs hob hc hoth hb hn hpf => exact ⟨.step hR hs, I.push hob hc hoth hb hn hpf⟩
    | wr c k p hp _ => exact ⟨hR, I.write hp⟩
    | bump c k p hp hw => exact ⟨hR, I.bump hp hw⟩
    | fl c hc hi =>
      refine ⟨?_, I.fl hi⟩
      have e : (flX S0 c).s =
          { S0.s with q := fun x => S0.s.q x ∨ S0.s.buf c x, buf := upd S0.s.buf c (fun _ => False) } := by
        simp only [flX]; congr; funext x; rw [I.idle_buf hi x]
      rw [e]; exact .step hR (Step.fl _ c hc)
    | rS h1 h2 => exact ⟨.step hR (Step.rS _ h1 h2), I.rS⟩
    | rB5 c hf h1 hc hi ht0 ht1 =>
      refine ⟨.step hR (Step.rB5 _ c hf h1 hc ?_), ⟨I.pnc, I.buf, I.cnt, I.rd, I.wr, I.r0⟩⟩
      intro x hx; exact vis_top0 ht0 ht1 x ((I.idle_buf hi x).1 hx)
    | rE5 hf h2 hra hcn hcc hsc =>
      refine ⟨.step hR (Step.rE5 _ hf h2 hra ?_ hcc hsc), ⟨I.pnc, I.buf, I.cnt, I.rd, I.wr, I.r0⟩⟩
      intro c hc
      obtain ⟨hi, he⟩ := hcn c hc
      have h1 := I.idle_cnt hi
      have h2 := I.r0 c
      omega
    | h3 h1 h2 hi => exact ⟨.step hR (Step.h3 _ h1 h2), I.h3 hi⟩

theorem ReachX.reach {S : SX} (h : ReachX C D true true S) : Reach C D S.s := h.sim.1

/-- The concrete buffers of a CPU with no push in flight are exactly the ghost buffer. -/
theorem ReachX.vis_idle {S : SX} (h : ReachX C D true true S) {c : Nat} (hi : S.idle c)
    (x : Nat) : S.vis c x ↔ S.s.buf c x := (h.sim.2.idle_buf hi x).symm

/-- The concrete counter of a CPU with no push in flight is the ghost counter. -/
theorem ReachX.cnv_idle {S : SX} (h : ReachX C D true true S) {c : Nat} (hi : S.idle c) :
    S.cnv c = S.s.cnt c := (h.sim.2.idle_cnt hi).symm

/-- The labels of the concrete steps: a step that accesses an object is a base step. -/
theorem StepX.base {S S' : SX} {l : Lbl} {sb sc : Bool} (h : StepX C D sb sc S l S')
    {a : Nat} (ha : l.mu a ∨ l.co a ∨ l.hd a) : ∃ s', Step C D S.s l s' ∧ S'.s = s' := by
  cases h with
  | quiet hs => exact ⟨_, hs, rfl⟩
  | push c k E d hs => exact ⟨_, hs, rfl⟩
  | _ => simp at ha

theorem T1x (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : SX} {l : Lbl}
    (hR : ReachX C D true true S) (hst : StepX C D true true S l S') {a : Nat} (ha : l.mu a) :
    S.s.live a ∧ ¬ S.s.moved a ∧
      ((S.s.cp = .copy ∨ S.s.cp = .done) → S.s.ev (C.reg a) → S.s.rs a = .pinned) := by
  obtain ⟨_, hs, -⟩ := hst.base (Or.inl ha)
  exact T1 hf4 hf5 hR.reach hs ha

theorem T2x (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SX} (hR : ReachX C D true true S) :
    (∀ x, Rch C S.s x → S.s.live x) ∧
    (postMark S.s → ∀ x, Rch C S.s x → S.s.mark x ∨ S.s.young (C.reg x)) ∧
    ((S.s.cp = .ended ∨ S.s.cp = .chosen) → ∀ x, Rch C S.s x → S.s.mark x) :=
  T2 hf4 hf5 hR.reach

theorem T3x (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SX} (hR : ReachX C D true true S)
    {t i j a1 e1 o1 a2 e2 o2 : Nat} (hr : S.s.runs C t) (hi : ¬ S.s.deep t i)
    (hj : ¬ S.s.deep t j) (h1 : S.s.slot t i = .ptr a1 e1 o1) (h2 : S.s.slot t j = .ptr a2 e2 o2) :
    S.s.oid a1 = o1 ∧ S.s.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) :=
  T3 hf4 hf5 hR.reach hr hi hj h1 h2

/-- T4 for the concrete end of the round: once the concrete counters, read with no push in
flight, equal the counters read at the round's start, every reachable object is marked. -/
theorem T4x (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SX} (hR : ReachX C D true true S)
    (h2 : S.s.rstage = 2) (hra : ∀ t, t < C.nt → S.s.rack t)
    (hc : ∀ c, c < C.nc → S.idle c ∧ S.cnv c = S.r0x c) (hcc : S.s.ccnt = S.s.rc0) :
    (∀ x, Rch C S.s x → S.s.mark x) ∧ noSlow S.s ∧ entMarked C S.s := by
  obtain ⟨hR', I⟩ := hR.sim
  refine T4 hf4 hf5 hR' h2 hra ?_ hcc
  intro c hc'
  obtain ⟨hi, he⟩ := hc c hc'
  have h1 := I.idle_cnt hi
  have h2 := I.r0 c
  omega

theorem T5x (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : SX} {l : Lbl}
    (hR : ReachX C D true true S) (hst : StepX C D true true S l S') {a : Nat}
    (ha : l.mu a ∨ l.co a ∨ l.hd a) : S.s.live a := by
  obtain ⟨_, hs, -⟩ := hst.base ha
  exact T5 hf4 hf5 hR.reach hs ha

end

end Binman
