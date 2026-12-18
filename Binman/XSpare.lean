import Binman.XCap

/-!
# Handler buffers swapped for spares (G5, handler side)

`Binman/XCap.lean` lets a context whose buffer is full drain its CPU (`ovf`), which needs G2: no
push in flight on the CPU. A handler that interrupts its thread inside a push cannot do that.
Here the handler instead **swaps** its full buffer for a spare from a per-CPU pool (`hand`),
without G2: only the handler writes its buffer (G1 and separation), so the swap touches nothing
the thread's push in flight uses. The full buffer goes to a per-CPU list of handed-off buffers
(`fb`), which belongs to the abstract buffer of the CPU; the collector's drain (G2) empties the
list and refills the pool to `Sp` spares.

The state `SH` is a state of `Binman/XBuf.lean` (`x`), the entries of the handed-off buffers
(`fb`), the spares left (`sp`) and a ghost count of handler pushes since the CPU's last drain
(`hp`). `x.s` is the base state without the handed-off entries; the ghost base state is
`SH.g` (`x.s` with `fb` added to the buffers).

* `ReachH.sim`: the ghost base state is reachable, `InvX` holds of `x` and the capacity
  invariant of `x` holds; `hand` is a stutter of the base model.
* `ReachH.cap`, `ReachH.noLoss`: no write past the end; the ghost buffer is the visible entries
  (all below `K`), the handed-off ones, and those of the pushes in flight.
* `ReachH.enabled`: if `K > 0` and the handler has pushed at most `(Sp - 1) * K` entries on its
  CPU since the CPU's last drain, a handler that finds its buffer full has a spare.
* `T1h` to `T5h`: T1 to T5 carry over.
* `dr = true` (drop when full and the pool is empty) is used by `Binman/CexSpare.lean`.
-/

namespace Binman

open Classical

noncomputable section

/-- A state: a state of the separate-buffer model, the entries of the handed-off buffers, the
spares left, and a ghost count of handler pushes since the last drain (per CPU). -/
structure SH where
  x : SX
  fb : Nat → Nat → Prop
  sp : Nat → Nat
  hp : Nat → Nat

/-- The ghost base state: the buffers include the handed-off entries. -/
def SH.g (S : SH) : St := { S.x.s with buf := fun c y => S.x.s.buf c y ∨ S.fb c y }

def SH.init (Sp : Nat) : SH := ⟨SX.init, fun _ _ => False, fun _ => Sp, fun _ => 0⟩

/-- The handler's buffer of CPU `c` goes to the handed-off list; a spare replaces it. -/
def handX (S : SH) (c : Nat) : SH :=
  { x := { S.x with
             top := up2 S.x.top c true 0
             s := { S.x.s with
                    buf := upd S.x.s.buf c (fun y =>
                      (∃ i, i < S.x.top c false ∧ S.x.arr c false i y) ∨
                      ∃ k p, S.x.pf c k = some p ∧ p.E y) } }
    fb := upd S.fb c (fun y => S.fb c y ∨ ∃ i, i < S.x.top c true ∧ S.x.arr c true i y)
    sp := upd S.sp c (S.sp c - 1)
    hp := S.hp }

/-- The drain of CPU `c` (G2): both buffers and the handed-off list into the queue; the pool is
refilled. -/
def flH (Sp : Nat) (S : SH) (c : Nat) : SH :=
  { x := { flX S.x c with
             s := { (flX S.x c).s with q := fun y => S.x.s.q y ∨ S.x.vis c y ∨ S.fb c y } }
    fb := upd S.fb c (fun _ => False)
    sp := upd S.sp c Sp
    hp := upd S.hp c 0 }

def h3H (Sp : Nat) (S : SH) : SH :=
  ⟨h3X S.x, fun _ _ => False, fun _ => Sp, fun _ => 0⟩

/-- The concrete base state after a pushing base step to `s'` (the entries `E` on CPU `c`). -/
def bufP (S : SH) (s' : St) (c : Nat) (E : Nat → Prop) : St :=
  { s' with buf := fun c1 y => S.x.s.buf c1 y ∨ (c1 = c ∧ E y) }

/-- The state after step 1 of a push by context `k` on CPU `c`. -/
def pushH (S : SH) (s' : St) (c : Nat) (k : Bool) (E : Nat → Prop) (d : Nat) : SH :=
  { S with x := pushX true true S.x (bufP S s' c E) c k E d,
           hp := if k then upd S.hp c (S.hp c + 1) else S.hp }

variable (C : Cfg) (D : Design)

/-- The steps, with capacity `K` and `Sp` spares per CPU. `dr = false`: the design. `dr = true`:
a handler whose buffer is full and whose pool is empty pushes anyway, and the entry is dropped. -/
inductive StepH (K Sp : Nat) (dr : Bool) : SH → Lbl → SH → Prop
  | quiet {S : SH} {l : Lbl} {s' : St} :
      Step C D S.g l s' → s'.buf = S.g.buf → s'.cnt = S.g.cnt → obsFree S.g s' →
      StepH K Sp dr S l { S with x := { S.x with s := { s' with buf := S.x.s.buf } } }
  | push {S : SH} {l : Lbl} {s' : St} (c : Nat) (k : Bool) (E : Nat → Prop) (d : Nat) :
      Step C D S.g l s' → obsFree S.g s' → c < C.nc →
      (∀ c', c' ≠ c → s'.buf c' = S.g.buf c' ∧ s'.cnt c' = S.g.cnt c') →
      (∀ y, s'.buf c y ↔ S.g.buf c y ∨ E y) → s'.cnt c = S.g.cnt c + d →
      S.x.pf c k = none →
      (S.x.top c k < K ∨ (dr = true ∧ k = true ∧ S.sp c = 0)) →
      StepH K Sp dr S l (pushH S s' c k E d)
  | wr (S : SH) (c : Nat) (k : Bool) (p : PX) :
      S.x.pf c k = some p → p.w = false → StepH K Sp dr S {} { S with x := wrK K S.x c k p }
  | bump (S : SH) (c : Nat) (k : Bool) (p : PX) :
      S.x.pf c k = some p → p.w = true → StepH K Sp dr S {} { S with x := bumpK K S.x c k p }
  /-- the handler swaps its full buffer for a spare (no G2) -/
  | hand (S : SH) (c : Nat) :
      c < C.nc → S.x.top c true = K → S.x.pf c true = none → 0 < S.sp c →
      StepH K Sp dr S {} (handX S c)
  | fl (S : SH) (c : Nat) : c < C.nc → S.x.idle c → StepH K Sp dr S {} (flH Sp S c)
  | ovf (S : SH) (c : Nat) (k : Bool) :
      c < C.nc → S.x.top c k = K → S.x.idle c → StepH K Sp dr S {} (flH Sp S c)
  | rS (S : SH) : S.x.s.cp = .trace → S.x.s.rstage = 0 → StepH K Sp dr S {} { S with x := rSX S.x }
  | rB5 (S : SH) (c : Nat) :
      D.f5 = true → S.x.s.rstage = 1 → c < C.nc → S.x.idle c → S.x.top c false = 0 →
      S.x.top c true = 0 → (∀ y, ¬ S.fb c y) → StepH K Sp dr S {} { S with x := rB5X S.x c }
  | rE5 (S : SH) :
      D.f5 = true → S.x.s.rstage = 2 → (∀ t, t < C.nt → S.x.s.rack t) →
      (∀ c, c < C.nc → S.x.idle c ∧ S.x.cnv c = S.x.r0x c) → S.x.s.ccnt = S.x.s.rc0 →
      S.x.s.sc = none → StepH K Sp dr S {} { S with x := rE5X S.x }
  | h3 (S : SH) :
      S.x.s.cp = .chosen → S.x.s.hsDone C → (∀ c, c < C.nc → S.x.idle c) →
      StepH K Sp dr S {} (h3H Sp S)

inductive ReachH (K Sp : Nat) (dr : Bool) : SH → Prop
  | init : ReachH K Sp dr (SH.init Sp)
  | step {S S' : SH} {l : Lbl} : ReachH K Sp dr S → StepH C D K Sp dr S l S' → ReachH K Sp dr S'

/-- Pushes in flight, as a number. -/
def pn : Option PX → Nat
  | none => 0
  | some _ => 1

/-- The pool invariant: the handler pushes since the last drain fill the handed-off buffers, the
current buffer up to its top, and the push in flight. -/
structure BudInv (K Sp : Nat) (S : SH) : Prop where
  sp : ∀ c, S.sp c ≤ Sp
  hp : ∀ c, S.hp c = (Sp - S.sp c) * K + S.x.top c true + pn (S.x.pf c true)

variable {C D}

theorem obsFree_g {S : SH} {s' : St} (h : obsFree S.g s') : obsFree S.x.s s' := h

theorem InvX.q {S : SX} (I : InvX C S) (Q : Nat → Prop) : InvX C { S with s := { S.s with q := Q } } :=
  ⟨I.pnc, I.buf, I.cnt, I.rd, I.wr, I.r0⟩

/-- The base state after the drain of CPU `c`. -/
def flG (s : St) (c : Nat) : St :=
  { s with q := fun y => s.q y ∨ s.buf c y, buf := upd s.buf c (fun _ => False) }

/-- The base state after H3. -/
def h3G (s : St) : St :=
  { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False, buf := fun _ _ => False }

theorem CapInv.re {K : Nat} {X Y : SX} (I : CapInv K X) (ht : Y.top = X.top) (hp : Y.pf = X.pf)
    (ha : Y.arr = X.arr) : CapInv K Y :=
  ⟨fun c k => ht ▸ I.top c k, fun c k p h => I.pf c k p (hp ▸ h), fun c k i y h => I.arr c k i y (ha ▸ h)⟩

theorem BudInv.re {K Sp : Nat} {X Y : SH} (I : BudInv K Sp X) (hs : Y.sp = X.sp) (hh : Y.hp = X.hp)
    (ht : Y.x.top = X.x.top) (hp : Y.x.pf = X.x.pf) : BudInv K Sp Y :=
  ⟨fun c => hs ▸ I.sp c, fun c => by rw [hs, hh, ht, hp]; exact I.hp c⟩

theorem flH_sim {K Sp : Nat} {S0 : SH} (hR : Reach C D S0.g) (I : InvX C S0.x) (Cp : CapInv K S0.x)
    (B : BudInv K Sp S0) {c : Nat} (hc : c < C.nc) (hi : S0.x.idle c) :
    Reach C D (flH Sp S0 c).g ∧ InvX C (flH Sp S0 c).x ∧ CapInv K (flH Sp S0 c).x ∧
      BudInv K Sp (flH Sp S0 c) := by
  refine ⟨?_, (I.fl hi).q _, ⟨?_, Cp.pf, Cp.arr⟩, ⟨?_, ?_⟩⟩
  · have e : (flH Sp S0 c).g = flG S0.g c := by
      simp only [SH.g, flH, flX, flG]; congr 1
      · funext y; apply propext; rw [I.idle_buf hi y]
      · funext c1 y; apply propext
        by_cases h1 : c1 = c
        · subst h1; simp
        · simp [upd_ne _ _ h1]
    rw [e]; exact .step hR (Step.fl S0.g c hc)
  · intro c1 k1
    simp only [flH, flX]
    by_cases h : c1 = c
    · subst h; simp
    · rw [upd_ne _ _ h]; exact Cp.top c1 k1
  · intro c1; simp only [flH]
    by_cases h : c1 = c
    · subst h; simp
    · rw [upd_ne _ _ h]; exact B.sp c1
  · intro c1
    simp only [flH, flX]
    by_cases h : c1 = c
    · subst h; simp [hi.2, pn]
    · rw [upd_ne _ _ h, upd_ne _ _ h, upd_ne _ _ h]; exact B.hp c1

theorem ReachH.sim {K Sp : Nat} {S : SH} (h : ReachH C D K Sp false S) :
    Reach C D S.g ∧ InvX C S.x ∧ CapInv K S.x ∧ BudInv K Sp S := by
  induction h with
  | init =>
    refine ⟨?_, InvX.init, CapInv.init K, ?_, ?_⟩
    · have e : (SH.init Sp).g = Binman.init := by
        simp only [SH.g, SH.init, SX.init, Binman.init]; congr; funext c y; simp
      rw [e]; exact .init
    · intro c; simp [SH.init]
    · intro c; simp [SH.init, SX.init, pn]
  | @step S0 S1 l _ hst ih =>
    obtain ⟨hR, I, Cp, B⟩ := ih
    cases hst with
    | @quiet _ s' hs hb hc hob =>
      refine ⟨?_, I.quiet (s' := { s' with buf := S0.x.s.buf }) rfl hc hob,
        Cp.re rfl rfl rfl, B.re rfl rfl rfl rfl⟩
      have e : SH.g { S0 with x := { S0.x with s := { s' with buf := S0.x.s.buf } } } = s' := by
        simp only [SH.g]
        rw [show (fun c y => S0.x.s.buf c y ∨ S0.fb c y) = s'.buf from hb.symm]
      rw [e]; exact .step hR hs
    | @push _ s' c k E d hs hob hc hoth hb hn hpf hcap =>
      have hcap' : S0.x.top c k < K := by
        rcases hcap with h | ⟨h, -⟩
        · exact h
        · cases h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have e : SH.g (pushH S0 s' c k E d) = s' := by
          have hbuf : (fun c1 y => (S0.x.s.buf c1 y ∨ (c1 = c ∧ E y)) ∨ S0.fb c1 y) = s'.buf := by
            funext c1 y
            apply propext
            by_cases h1 : c1 = c
            · subst h1; rw [hb]; simp only [SH.g]
              constructor
              · rintro ((h | ⟨-, h⟩) | h)
                · exact Or.inl (Or.inl h)
                · exact Or.inr h
                · exact Or.inl (Or.inr h)
              · rintro ((h | h) | h)
                · exact Or.inl (Or.inl h)
                · exact Or.inr h
                · exact Or.inl (Or.inr ⟨by simp, h⟩)
            · rw [(hoth c1 h1).1]; simp only [SH.g]
              constructor
              · rintro ((h | ⟨h, -⟩) | h)
                · exact Or.inl h
                · exact absurd h h1
                · exact Or.inr h
              · rintro (h | h)
                · exact Or.inl (Or.inl h)
                · exact Or.inr h
          simp only [SH.g, pushH, pushX, bufP]; rw [hbuf]
        rw [e]; exact .step hR hs
      · refine I.push (s' := bufP S0 s' c E) hob hc ?_ ?_ hn hpf
        · intro c' h'; refine ⟨?_, (hoth c' h').2⟩
          funext y; simp [bufP, h']
        · intro y; simp [bufP]
      · refine ⟨fun c1 k1 => Cp.top c1 k1, ?_, Cp.arr⟩
        intro c1 k1 p hp
        simp only [pushH, pushX, up2_eq] at hp
        split at hp
        · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hp; simpa using hcap'
        · exact Cp.pf c1 k1 p hp
      · refine ⟨B.sp, ?_⟩
        intro c1
        have h0 := B.hp c1
        by_cases h1 : c1 = c
        · subst h1
          cases k
          · simp [pushH, pushX, up2_eq, pn]; exact h0
          · rw [hpf] at h0; simp [pushH, pushX, up2_eq, upd, pn] at h0 ⊢; omega
        · cases k <;> simp [pushH, pushX, up2_eq, upd, pn, h1] at h0 ⊢ <;> omega
    | wr c k p hp hw =>
      have hk := Cp.pf c k p hp
      have e : wrK K S0.x c k p = wrX true S0.x c k p := by simp [wrK, hk]
      rw [e]
      refine ⟨hR, I.write hp, ⟨Cp.top, ?_, ?_⟩, ⟨B.sp, ?_⟩⟩
      · intro c1 k1 p1 hp1
        simp only [wrX, up2_eq] at hp1
        split at hp1
        · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hp1; exact hk
        · exact Cp.pf c1 k1 p1 hp1
      · intro c1 k1 i y hy
        simp only [wrX, up2_eq, ixd_true] at hy
        split at hy
        · rename_i h; obtain ⟨rfl, rfl⟩ := h
          by_cases hi : i = p.k
          · subst hi; exact hk
          · simp [upd, hi] at hy; exact Cp.arr c1 k1 i y hy
        · exact Cp.arr c1 k1 i y hy
      · intro c1
        have h0 := B.hp c1
        show S0.hp c1 = (Sp - S0.sp c1) * K + S0.x.top c1 true + pn ((wrX true S0.x c k p).pf c1 true)
        simp only [wrX, up2_eq]
        split
        · rename_i h; obtain ⟨rfl, rfl⟩ := h; rw [hp] at h0; simpa [pn] using h0
        · exact h0
    | bump c k p hp hw =>
      have hk := Cp.pf c k p hp
      have e : bumpK K S0.x c k p = bumpX true true S0.x c k p := by simp [bumpK, hk]
      rw [e]
      refine ⟨hR, I.bump hp hw, ⟨?_, ?_, Cp.arr⟩, ⟨B.sp, ?_⟩⟩
      · intro c1 k1
        simp only [bumpX, up2_eq, ixd_true]
        split
        · omega
        · exact Cp.top c1 k1
      · intro c1 k1 p1 hp1
        simp only [bumpX, up2_eq] at hp1
        split at hp1
        · cases hp1
        · exact Cp.pf c1 k1 p1 hp1
      · intro c1
        have h0 := B.hp c1
        have hrd := (I.rd c k p hp).1
        show S0.hp c1 = (Sp - S0.sp c1) * K + (bumpX true true S0.x c k p).top c1 true +
          pn ((bumpX true true S0.x c k p).pf c1 true)
        simp only [bumpX, up2_eq, ixd_true]
        by_cases h : c1 = c ∧ true = k
        · obtain ⟨rfl, rfl⟩ := h
          rw [hp] at h0; simp [pn] at h0 ⊢; omega
        · have h' : ¬ (c1 = c ∧ k = true) := fun ⟨a, b⟩ => h ⟨a, b.symm⟩
          simp only [h, ite_false]; exact h0
    | hand c hc htop hpf hsp =>
      refine ⟨?_, ?_, ⟨?_, Cp.pf, Cp.arr⟩, ⟨?_, ?_⟩⟩
      · have e : (handX S0 c).g = S0.g := by
          simp only [SH.g, handX]; congr 1; funext c1 y; apply propext
          by_cases h1 : c1 = c
          · subst h1; simp only [upd_same]; rw [I.buf]; simp only [SX.vis]
            constructor
            · rintro ((h | h) | (h | ⟨i, hi, hy⟩))
              · obtain ⟨i, hi, hy⟩ := h; exact Or.inl (Or.inl ⟨false, i, hi, hy⟩)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
              · exact Or.inl (Or.inl ⟨true, i, hi, hy⟩)
            · rintro ((⟨k, i, hi, hy⟩ | h) | h)
              · cases k
                · exact Or.inl (Or.inl ⟨i, hi, hy⟩)
                · exact Or.inr (Or.inr ⟨i, hi, hy⟩)
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inl h)
          · simp only [upd_ne _ _ h1]
        rw [e]; exact hR
      · refine ⟨I.pnc, ?_, I.cnt, ?_, I.wr, I.r0⟩
        · intro c1 y
          simp only [handX, SX.vis, up2_eq]
          by_cases h1 : c1 = c
          · subst h1; simp only [upd_same]
            constructor
            · rintro (⟨i, hi, hy⟩ | h)
              · exact Or.inl ⟨false, i, by simpa using hi, hy⟩
              · exact Or.inr h
            · rintro (⟨k, i, hi, hy⟩ | h)
              · cases k
                · exact Or.inl ⟨i, by simpa using hi, hy⟩
                · simp at hi
              · exact Or.inr h
          · rw [upd_ne _ _ h1, I.buf]; simp [SX.vis, h1]
        · intro c1 k1 p hp
          simp only [handX, up2_eq] at hp ⊢
          split
          · rename_i h; obtain ⟨rfl, rfl⟩ := h; rw [hpf] at hp; cases hp
          · exact I.rd c1 k1 p hp
      · intro c1 k1
        simp only [handX, up2_eq]
        split
        · omega
        · exact Cp.top c1 k1
      · intro c1; simp only [handX]
        by_cases h1 : c1 = c
        · subst h1; simp only [upd_same]; have := B.sp c1; omega
        · rw [upd_ne _ _ h1]; exact B.sp c1
      · intro c1
        have h0 := B.hp c1
        simp only [handX, up2_eq]
        by_cases h1 : c1 = c
        · subst h1
          simp only [and_self, ite_true, upd_same]
          rw [hpf, htop] at h0; rw [hpf]; simp only [pn] at h0 ⊢
          have hle := B.sp c1
          have e1 : Sp - (S0.sp c1 - 1) = (Sp - S0.sp c1) + 1 := by omega
          rw [e1, Nat.succ_mul]; omega
        · simp only [h1, false_and, ite_false]; rw [upd_ne _ _ h1]; exact h0
    | fl c hc hi => exact flH_sim hR I Cp B hc hi
    | ovf c k hc _ hi => exact flH_sim hR I Cp B hc hi
    | rS h1 h2 =>
      exact ⟨.step hR (Step.rS S0.g h1 h2), I.rS, Cp.re rfl rfl rfl, B.re rfl rfl rfl rfl⟩
    | rB5 c hf h1 hc hi ht0 ht1 hfb =>
      refine ⟨.step hR (Step.rB5 S0.g c hf h1 hc ?_), ⟨I.pnc, I.buf, I.cnt, I.rd, I.wr, I.r0⟩,
        Cp.re rfl rfl rfl, B.re rfl rfl rfl rfl⟩
      intro y hy
      rcases hy with hy | hy
      · exact vis_top0 ht0 ht1 y ((I.idle_buf hi y).1 hy)
      · exact hfb y hy
    | rE5 hf h2 hra hcn hcc hsc =>
      refine ⟨.step hR (Step.rE5 S0.g hf h2 hra ?_ hcc hsc),
        ⟨I.pnc, I.buf, I.cnt, I.rd, I.wr, I.r0⟩, Cp.re rfl rfl rfl, B.re rfl rfl rfl rfl⟩
      intro c hc
      obtain ⟨hi, he⟩ := hcn c hc
      have h1 := I.idle_cnt hi
      have h2 := I.r0 c
      show S0.x.s.cnt c = S0.x.s.r0 c
      omega
    | h3 h1 h2 hi =>
      refine ⟨?_, I.h3 hi, ⟨?_, Cp.pf, Cp.arr⟩, ⟨?_, ?_⟩⟩
      · have e : (h3H Sp S0).g = h3G S0.g := by
          simp only [SH.g, h3H, h3X, h3G]; congr 1; funext c y; simp
        rw [e]; exact .step hR (Step.h3 S0.g h1 h2)
      · intro c k; simp [h3H, h3X]
      · intro c; simp [h3H]
      · intro c
        have hn : S0.x.pf c true = none := by
          rcases h : S0.x.pf c true with _ | p
          · rfl
          · rw [(hi c (I.pnc c true p h)).2] at h; cases h
        simp [h3H, h3X, hn, pn]

theorem ReachH.reach {K Sp : Nat} {S : SH} (h : ReachH C D K Sp false S) : Reach C D S.g :=
  h.sim.1

/-- No write past the end. -/
theorem ReachH.cap {K Sp : Nat} {S : SH} (h : ReachH C D K Sp false S) : CapInv K S.x :=
  h.sim.2.2.1

/-- No lost entry: the ghost buffer of every CPU is its visible entries (all below `K`), the
entries of its handed-off buffers, and the entries of its pushes in flight. -/
theorem ReachH.noLoss {K Sp : Nat} {S : SH} (h : ReachH C D K Sp false S) (c y : Nat) :
    S.g.buf c y ↔ (∃ k i, i < S.x.top c k ∧ i < K ∧ S.x.arr c k i y) ∨ S.fb c y ∨
      ∃ k p, S.x.pf c k = some p ∧ p.E y := by
  obtain ⟨-, I, Cp, -⟩ := h.sim
  show S.x.s.buf c y ∨ S.fb c y ↔ _
  rw [I.buf]; simp only [SX.vis]
  constructor
  · rintro ((⟨k, i, hi, hy⟩ | h2) | h3)
    · exact Or.inl ⟨k, i, hi, Cp.arr c k i y hy, hy⟩
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)
  · rintro (⟨k, i, hi, -, hy⟩ | h3 | h2)
    · exact Or.inl (Or.inl ⟨k, i, hi, hy⟩)
    · exact Or.inr h3
    · exact Or.inl (Or.inr h2)

/-- **The pool suffices.** If the handler has pushed at most `(Sp - 1) * K` entries on CPU `c`
since its last drain, a handler that finds its buffer full (and has no push in flight) has a
spare. -/
theorem ReachH.enabled {K Sp : Nat} {S : SH} (h : ReachH C D K Sp false S) (hK : 0 < K) {c : Nat}
    (hb : S.hp c ≤ (Sp - 1) * K) (htop : S.x.top c true = K) (hpf : S.x.pf c true = none) :
    0 < S.sp c := by
  obtain ⟨-, -, -, B⟩ := h.sim
  have h0 := B.hp c
  rw [htop, hpf] at h0; simp only [pn] at h0
  apply Nat.pos_of_ne_zero; intro h1
  rw [h1, Nat.sub_zero] at h0
  have : (Sp - 1) * K ≤ Sp * K := Nat.mul_le_mul_right K (Nat.sub_le Sp 1)
  omega

theorem StepH.base {K Sp : Nat} {dr : Bool} {S S' : SH} {l : Lbl} (h : StepH C D K Sp dr S l S')
    {a : Nat} (ha : l.mu a ∨ l.co a ∨ l.hd a) : ∃ s', Step C D S.g l s' := by
  cases h with
  | quiet hs => exact ⟨_, hs⟩
  | push c k E d hs => exact ⟨_, hs⟩
  | _ => simp at ha

theorem T1h (hf4 : D.f4 = true) (hf5 : D.f5 = true) {K Sp : Nat} {S S' : SH} {l : Lbl}
    (hR : ReachH C D K Sp false S) (hst : StepH C D K Sp false S l S') {a : Nat} (ha : l.mu a) :
    S.g.live a ∧ ¬ S.g.moved a ∧
      ((S.g.cp = .copy ∨ S.g.cp = .done) → S.g.ev (C.reg a) → S.g.rs a = .pinned) := by
  obtain ⟨_, hs⟩ := hst.base (Or.inl ha)
  exact T1 hf4 hf5 hR.reach hs ha

theorem T2h (hf4 : D.f4 = true) (hf5 : D.f5 = true) {K Sp : Nat} {S : SH}
    (hR : ReachH C D K Sp false S) :
    (∀ x, Rch C S.g x → S.g.live x) ∧
    (postMark S.g → ∀ x, Rch C S.g x → S.g.mark x ∨ S.g.young (C.reg x)) ∧
    ((S.g.cp = .ended ∨ S.g.cp = .chosen) → ∀ x, Rch C S.g x → S.g.mark x) :=
  T2 hf4 hf5 hR.reach

theorem T3h (hf4 : D.f4 = true) (hf5 : D.f5 = true) {K Sp : Nat} {S : SH}
    (hR : ReachH C D K Sp false S) {t i j a1 e1 o1 a2 e2 o2 : Nat} (hr : S.g.runs C t)
    (hi : ¬ S.g.deep t i) (hj : ¬ S.g.deep t j) (h1 : S.g.slot t i = .ptr a1 e1 o1)
    (h2 : S.g.slot t j = .ptr a2 e2 o2) :
    S.g.oid a1 = o1 ∧ S.g.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) :=
  T3 hf4 hf5 hR.reach hr hi hj h1 h2

/-- T4 for the concrete end of the round. -/
theorem T4h (hf4 : D.f4 = true) (hf5 : D.f5 = true) {K Sp : Nat} {S : SH}
    (hR : ReachH C D K Sp false S) (h2 : S.g.rstage = 2) (hra : ∀ t, t < C.nt → S.g.rack t)
    (hc : ∀ c, c < C.nc → S.x.idle c ∧ S.x.cnv c = S.x.r0x c) (hcc : S.g.ccnt = S.g.rc0) :
    (∀ x, Rch C S.g x → S.g.mark x) ∧ noSlow S.g ∧ entMarked C S.g := by
  obtain ⟨hR', I, -, -⟩ := hR.sim
  refine T4 hf4 hf5 hR' h2 hra ?_ hcc
  intro c hc'
  obtain ⟨hi, he⟩ := hc c hc'
  have h1 := I.idle_cnt hi
  have h2 := I.r0 c
  show S.x.s.cnt c = S.x.s.r0 c
  omega

theorem T5h (hf4 : D.f4 = true) (hf5 : D.f5 = true) {K Sp : Nat} {S S' : SH} {l : Lbl}
    (hR : ReachH C D K Sp false S) (hst : StepH C D K Sp false S l S') {a : Nat}
    (ha : l.mu a ∨ l.co a ∨ l.hd a) : S.g.live a := by
  obtain ⟨_, hs⟩ := hst.base ha
  exact T5 hf4 hf5 hR.reach hs ha

end

end Binman
