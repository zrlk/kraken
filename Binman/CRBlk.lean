import Binman.ThmW

/-! # Per-CPU allocation blocks: close, reopen, refill (inline allocation)

Each CPU holds at most one block, a region it bumps into without the kernel. `BCfg` fixes the
addresses of a block (`adr r i`, the `i`-th bump slot of region `r`, `i < cap`). The block
state `BK` gives each CPU's region (`blk`), its cursor (`cur`, the next slot), and whether
inline allocation is open (`bo`).

* `inl`: the inline bump. It takes exactly `adr r (cur c)` and checks nothing about it: there is
  no liveness test. Its colour is the CPU's own. A CPU that has not acknowledged the current
  phase (`cseen c < ep`) allocates white (`alWSt`). An acknowledged CPU allocates black in a
  marking epoch and plain otherwise. Nothing is ever logged.
* `rf`: refill. It takes a region that no CPU holds, that has no live address, is outside `ev`
  and holds no thread object. The block opens only if that is allowed (`OpenOK`).
* `rt`: retire (the block is dropped; its region is freed by a later choose once nothing in it
  is marked). `cl`/`ro`: close and reopen.
* `base`: every step of the model, provided that (G8) it does not put a held region into `ev`,
  (G10) it does not make an address of a held region live (the collector's copy, spawn and the
  kernel's allocation never use a held block), and (G9) if it acknowledges a phase it closes the
  blocks that may no longer be open (`OpenOK` after the step).

`CRV` switches off one rule at a time, for the counterexamples (`CexCR.lean`):
`black` (inline allocation takes the global phase's colour), `share` (refill does not check that
no CPU holds the region), `tail` (no G10).

With every rule on, each step is a `StepW` step (`reachB_W`), so T1 to T6 hold (`ThmW.lean`), and
the inline bump never lands on a live object (`inl_avail`).
-/

namespace Binman

open Classical

noncomputable section

/-- The bump slots of a block: `adr r i` for `i < cap`, distinct and inside region `r`. -/
structure BCfg (C : Cfg) where
  adr : Nat → Nat → Nat
  cap : Nat
  reg_adr : ∀ r i, i < cap → C.reg (adr r i) = r
  adr_inj : ∀ r i j, i < cap → j < cap → adr r i = adr r j → i = j

/-- The per-CPU block state. -/
structure BK where
  blk : Nat → Option Nat
  cur : Nat → Nat
  bo : Nat → Bool

def BK.init : BK := { blk := fun _ => none, cur := fun _ => 0, bo := fun _ => false }

/-- The rule switches. All `false` is the design. -/
structure CRV where
  black : Bool := false
  share : Bool := false
  tail : Bool := false

/-- An open block in the window between H1 and its completion belongs to a CPU that has not
acknowledged H1. -/
def OpenOK (s : St) (bo : Nat → Bool) : Prop :=
  ∀ c, bo c = true → isMark s.ep → s.cp = .h1wait → s.cseen c < s.ep

/-- The inline bump into `b`: white, then marked if the CPU allocates black. -/
def inSt (C : Cfg) (V : CRV) (s : St) (t j b : Nat) : St :=
  if isMark s.ep ∧ (V.black = true ∨ ¬ s.cseen (s.cpu t) < s.ep) then
    { alWSt C s t j b with mark := upd s.mark b True }
  else alWSt C s t j b

variable (C : Cfg) (D : Design) (B : BCfg C) (V : CRV)

/-- The transition relation with blocks. -/
inductive StepB : St × BK → Lbl → St × BK → Prop
  | base {s s' : St} {l : Lbl} (k : BK) (bo' : Nat → Bool) :
      Step C D s l s' →
      (∀ c r, k.blk c = some r → ¬ s'.ev r) →
      (V.tail = false → ∀ c r b, k.blk c = some r → ¬ s.live b → s'.live b → C.reg b ≠ r) →
      (∀ c, bo' c = true → k.bo c = true) → OpenOK s' bo' →
      StepB (s, k) l (s', { k with bo := bo' })
  | inl (s : St) (k : BK) (t j r : Nat) :
      k.bo (s.cpu t) = true → k.blk (s.cpu t) = some r → k.cur (s.cpu t) < B.cap →
      s.ctxOK C t false → ¬ s.deep t j →
      StepB (s, k) {} (inSt C V s t j (B.adr r (k.cur (s.cpu t))),
        { k with cur := upd k.cur (s.cpu t) (k.cur (s.cpu t) + 1) })
  | rf (s : St) (k : BK) (c r : Nat) (o : Bool) :
      c < C.nc → (V.share = false → ∀ d, k.blk d ≠ some r) →
      (∀ a, C.reg a = r → ¬ s.live a) → ¬ s.ev r → (∀ u, C.reg (C.tid u) ≠ r) →
      (o = true → isMark s.ep → s.cp = .h1wait → s.cseen c < s.ep) →
      StepB (s, k) {} (s, { blk := upd k.blk c (some r), cur := upd k.cur c 0, bo := upd k.bo c o })
  | rt (s : St) (k : BK) (c : Nat) :
      StepB (s, k) {} (s, { k with blk := upd k.blk c none, bo := upd k.bo c false })
  | cl (s : St) (k : BK) (c : Nat) :
      StepB (s, k) {} (s, { k with bo := upd k.bo c false })
  | ro (s : St) (k : BK) (c : Nat) :
      k.blk c ≠ none → (isMark s.ep → s.cp = .h1wait → s.cseen c < s.ep) →
      StepB (s, k) {} (s, { k with bo := upd k.bo c true })

inductive ReachB : St × BK → Prop
  | init : ReachB (Binman.init, BK.init)
  | step {x y : St × BK} {l : Lbl} : ReachB x → StepB C D B V x l y → ReachB y

/-- The block invariant (a state invariant; G8 and G10 are the step preconditions that keep it). -/
structure HInv (s : St) (k : BK) : Prop where
  ev : ∀ c r, k.blk c = some r → ¬ s.ev r
  tid : ∀ c r, k.blk c = some r → ∀ u, C.reg (C.tid u) ≠ r
  tail : ∀ c r, k.blk c = some r → ∀ i, k.cur c ≤ i → i < B.cap → ¬ s.live (B.adr r i)
  uniq : ∀ c d r, k.blk c = some r → k.blk d = some r → c = d
  cpu : ∀ c r, k.blk c = some r → c < C.nc
  op : OpenOK s k.bo

variable {C D B V}

theorem inSt_eq (s : St) (t j b : Nat) :
    (inSt C V s t j b).live = upd s.live b True ∧ (inSt C V s t j b).ev = s.ev ∧
    (inSt C V s t j b).ep = s.ep ∧ (inSt C V s t j b).cp = s.cp ∧
    (inSt C V s t j b).cseen = s.cseen := by
  unfold inSt; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem HInv.init : HInv C B Binman.init BK.init := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [BK.init, OpenOK]

theorem HInv.step (hs : V.share = false) (ht : V.tail = false) {x y : St × BK} {l : Lbl}
    (I : HInv C B x.1 x.2) (hst : StepB C D B V x l y) : HInv C B y.1 y.2 := by
  cases hst with
  | @base s s' l k bo' _ hev h10 _ hop =>
    refine ⟨hev, I.tid, fun c r hb i hi hc hl => ?_, I.uniq, I.cpu, hop⟩
    by_cases h0 : s.live (B.adr r i)
    · exact I.tail c r hb i hi hc h0
    · exact h10 ht c r _ hb h0 hl (B.reg_adr r i hc)
  | inl s k t j r hbo hb hcap hc hd =>
    obtain ⟨hL, hE, hEp, hCp, hCs⟩ := inSt_eq (C := C) (V := V) s t j (B.adr r (k.cur (s.cpu t)))
    refine ⟨fun c r' h => by rw [hE]; exact I.ev c r' h, I.tid, fun c r' hb' i hi hci => ?_,
      I.uniq, I.cpu, fun c h => by rw [hEp, hCp, hCs]; exact I.op c h⟩
    show ¬ (inSt C V s t j _).live _
    rw [hL]
    by_cases hcc : c = s.cpu t
    · subst hcc
      rw [hb] at hb'; cases hb'
      have hi' : k.cur (s.cpu t) ≤ i := by simp [upd] at hi; omega
      have hne : B.adr r i ≠ B.adr r (k.cur (s.cpu t)) := fun h =>
        by have := B.adr_inj r i _ hci hcap h; simp [upd] at hi; omega
      rw [upd_ne _ _ hne]; exact I.tail _ r hb i hi' hci
    · have hi' : k.cur c ≤ i := by simpa [upd, hcc] using hi
      have hrr : r' ≠ r := fun h => hcc (I.uniq c _ r (h ▸ hb') hb)
      have hne : B.adr r' i ≠ B.adr r (k.cur (s.cpu t)) := fun h => by
        have h1 := B.reg_adr r' i hci; have h2 := B.reg_adr r _ hcap
        rw [h] at h1; exact hrr (h1.symm.trans h2)
      rw [upd_ne _ _ hne]; exact I.tail c r' hb' i hi' hci
  | rf s k c r o hc hsh hemp hev htid ho =>
    refine ⟨fun d r' h => ?_, fun d r' h => ?_, fun d r' h i hi hci => ?_, fun d e r' h1 h2 => ?_,
      fun d r' h => ?_, fun d h => ?_⟩
    · by_cases hd : d = c
      · subst hd; simp [upd] at h; subst h; exact hev
      · exact I.ev d r' (by simpa [upd, hd] using h)
    · by_cases hd : d = c
      · subst hd; simp [upd] at h; subst h; exact htid
      · exact I.tid d r' (by simpa [upd, hd] using h)
    · by_cases hd : d = c
      · subst hd; simp [upd] at h; subst h; exact hemp _ (B.reg_adr _ i hci)
      · exact I.tail d r' (by simpa [upd, hd] using h) i (by simpa [upd, hd] using hi) hci
    · by_cases hd : d = c <;> by_cases he : e = c
      · rw [hd, he]
      · subst hd; simp [upd] at h1; subst h1
        exact absurd (by simpa [upd, he] using h2) (hsh hs e)
      · subst he; simp [upd] at h2; subst h2
        exact absurd (by simpa [upd, hd] using h1) (hsh hs d)
      · exact I.uniq d e r' (by simpa [upd, hd] using h1) (by simpa [upd, he] using h2)
    · by_cases hd : d = c
      · subst hd; exact hc
      · exact I.cpu d r' (by simpa [upd, hd] using h)
    · by_cases hd : d = c
      · subst hd; simp [upd] at h; exact ho h
      · exact I.op d (by simpa [upd, hd] using h)
  | rt s k c =>
    refine ⟨fun d r h => ?_, fun d r h => ?_, fun d r h i hi hci => ?_, fun d e r h1 h2 => ?_,
      fun d r h => ?_, fun d h => ?_⟩
    all_goals first
      | (by_cases hd : d = c
         · subst hd; simp [upd] at h
         · first
           | exact I.ev d r (by simpa [upd, hd] using h)
           | exact I.tid d r (by simpa [upd, hd] using h)
           | exact I.tail d r (by simpa [upd, hd] using h) i hi hci
           | exact I.cpu d r (by simpa [upd, hd] using h)
           | exact I.op d (by simpa [upd, hd] using h))
      | skip
    by_cases hd : d = c
    · subst hd; simp [upd] at h1
    · by_cases he : e = c
      · subst he; simp [upd] at h2
      · exact I.uniq d e r (by simpa [upd, hd] using h1) (by simpa [upd, he] using h2)
  | cl s k c =>
    refine ⟨I.ev, I.tid, I.tail, I.uniq, I.cpu, fun d h => ?_⟩
    by_cases hd : d = c
    · subst hd; simp [upd] at h
    · exact I.op d (by simpa [upd, hd] using h)
  | ro s k c _ ho =>
    refine ⟨I.ev, I.tid, I.tail, I.uniq, I.cpu, fun d h => ?_⟩
    by_cases hd : d = c
    · subst hd; exact ho
    · exact I.op d (by simpa [upd, hd] using h)

/-- The inline bump of an acknowledged CPU with an open block is the model's allocation. -/
theorem inSt_al (hb : V.black = false) {s : St} {t j b : Nat} (hu : ¬ s.cseen (s.cpu t) < s.ep)
    (hg : ¬ (isMark s.ep ∧ s.cp = .h1wait)) : inSt C V s t j b = alSt C D s t j b := by
  by_cases hm : isMark s.ep
  · simp [inSt, alSt, alWSt, hm, hu, hb]
    exact ⟨fun _ h => absurd ⟨hm, h⟩ hg, fun _ h => absurd ⟨hm, h⟩ hg, fun _ h => absurd ⟨hm, h⟩ hg⟩
  · simp [inSt, alSt, alWSt, hm]

/-- The inline bump of a CPU that has not acknowledged the phase is white allocation. -/
theorem inSt_alW (hb : V.black = false) {s : St} {t j b : Nat} (hu : s.cseen (s.cpu t) < s.ep) :
    inSt C V s t j b = alWSt C s t j b := by
  simp [inSt, hb, hu]

/-- **Simulation.** With every rule on, each reachable state's heap is `StepW`-reachable, and the
block invariant holds. -/
theorem reachB_W (hb : V.black = false) (hs : V.share = false) (ht : V.tail = false)
    {x : St × BK} (h : ReachB C D B V x) : ReachW C D x.1 ∧ HInv C B x.1 x.2 := by
  induction h with
  | init => exact ⟨.init, HInv.init⟩
  | step _ hst ih =>
    have I' := HInv.step hs ht ih.2 hst
    refine ⟨?_, I'⟩
    have hW := ih.1
    have I := ih.2
    cases hst with
    | base k bo' h _ _ _ _ => exact .step hW (.base h)
    | inl s k t j r hbo hblk hcap hc hd =>
      have hav : s.avail C (B.adr r (k.cur (s.cpu t))) :=
        ⟨I.tail _ r hblk _ (Nat.le_refl _) hcap, by rw [B.reg_adr r _ hcap]; exact I.ev _ r hblk⟩
      have htid : ∀ u, C.tid u ≠ B.adr r (k.cur (s.cpu t)) := fun u h' =>
        I.tid _ r hblk u (by rw [h', B.reg_adr r _ hcap])
      by_cases hu : s.cseen (s.cpu t) < s.ep
      · rw [inSt_alW hb hu]; exact .step hW (.alW s t j _ hc hd hav htid hu)
      · have hg : ¬ (isMark s.ep ∧ s.cp = .h1wait) := fun h' => hu (I.op _ hbo h'.1 h'.2)
        rw [inSt_al (D := D) hb hu hg]; exact .step hW (.base (Step.al s t j _ hc hd hav htid))
    | rf => exact hW
    | rt => exact hW
    | cl => exact hW
    | ro => exact hW

/-- **The bump never lands on a live object**: in every reachable state of the design, the next
slot of an open block is free, outside the evacuation set, and no thread object. -/
theorem inl_avail (hb : V.black = false) (hs : V.share = false) (ht : V.tail = false)
    {s : St} {k : BK} (h : ReachB C D B V (s, k)) {c r : Nat} (hblk : k.blk c = some r)
    (hcap : k.cur c < B.cap) : s.avail C (B.adr r (k.cur c)) ∧ ∀ u, C.tid u ≠ B.adr r (k.cur c) :=
  have I := (reachB_W hb hs ht h).2
  ⟨⟨I.tail c r hblk _ (Nat.le_refl _) hcap, by rw [B.reg_adr r _ hcap]; exact I.ev c r hblk⟩,
    fun u h' => I.tid c r hblk u (by rw [h', B.reg_adr r _ hcap])⟩

/-- **The float is bounded by one region per CPU**: the held regions belong to distinct CPUs
below `nc`. (Without a forced retire this bound is standing: see GUARDS.md, G12.) -/
theorem held_le (hb : V.black = false) (hs : V.share = false) (ht : V.tail = false)
    {s : St} {k : BK} (h : ReachB C D B V (s, k)) :
    (∀ c r, k.blk c = some r → c < C.nc) ∧ (∀ c d r, k.blk c = some r → k.blk d = some r → c = d) :=
  have I := (reachB_W hb hs ht h).2
  ⟨I.cpu, I.uniq⟩

/-- A base step with no block held lifts unchanged. -/
theorem StepB.lift {s s' : St} {l : Lbl} {k : BK} (hk : ∀ c, k.blk c = none)
    (hb : ∀ c, k.bo c = false) (h : Step C D s l s') : StepB C D B V (s, k) l (s', k) :=
  StepB.base k k.bo h (fun c r h' => by rw [hk c] at h'; cases h')
    (fun _ c r _ h' => by rw [hk c] at h'; cases h') (fun _ h => h)
    (fun c h' => by rw [hb c] at h'; cases h')

/-- Every reachable state of the model is reachable with no block held. -/
theorem ReachB.ofReach {s : St} (h : Reach C D s) : ReachB C D B V (s, BK.init) := by
  induction h with
  | init => exact .init
  | step _ hst ih => exact .step ih (StepB.lift (fun _ => rfl) (fun _ => rfl) hst)

end

end Binman
