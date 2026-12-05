module

public import KrakenSDM.Proofs.DecodeRun

/-!
# Form glue (layer L3)

Soundness and completeness of one instruction follow the same way for every form: the spec's step
is a single outcome per choice of an undefined bit (or a memory read followed by one), and Kraken's
run proves `post` exactly of one related state per choice (or, after a load, per loaded value and
choice). `matches_of_step` and
`matches_of_mem` derive `MatchesSDM` from those facts, so each form's proof is its step lemma and
its relation lemma.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## Undefined flags

Some operations leave a flag undefined in both models (AF after a logical operation): the spec
chooses it with `UNSPECIFIED`, Kraken with `undefined`. `pick u f` and `kpick u f` are the two sides:
with `u`, any bit; without, `false` (an operation that defines every flag). `Pick.all u P` is `P`
of every bit that may be chosen. -/

/-- The spec's choice of a bit when `u` (`UNSPECIFIED : Bits(1)`), else `false`. -/
def pick {α} (u : Bool) (f : Bool → Outcome α) : Outcome α :=
  if u then .choose 1 (fun b => f (b.getLsbD 0)) else f false

/-- Kraken's choice of a bit when `u` (`undefined`), else `false`. -/
def kpick (u : Bool) (f : Bool → Effects) : Effects :=
  if u then Effects.undefined f else f false

/-- `P` holds of every bit `pick u` or `kpick u` may choose. -/
def Pick.all (u : Bool) (P : Bool → Prop) : Prop := if u then ∀ a, P a else P false

theorem Pick.all.imp {u : Bool} {P Q : Bool → Prop} (h : Pick.all u P) (hpq : ∀ a, P a → Q a) : Pick.all u Q := by
  cases u
  · exact hpq _ h
  · exact fun a => hpq a (h a)

theorem Pick.all_congr {u : Bool} {P Q : Bool → Prop} (h : ∀ a, P a ↔ Q a) : Pick.all u P ↔ Pick.all u Q := by
  cases u
  · exact h false
  · exact forall_congr' h

theorem pick_all {α} (u : Bool) (f : Bool → Outcome α) (P : α → Prop) :
    (pick u f).All P ↔ Pick.all u (fun a => (f a).All P) := by
  cases u
  · rfl
  · refine ⟨fun h a => by simpa using h (BitVec.ofBool a), fun h b => h _⟩

theorem pick_bind {α β} (u : Bool) (f : Bool → Outcome α) (g : α → Outcome β) :
    (pick u f).bind g = pick u (fun a => (f a).bind g) := by
  cases u <;> rfl

theorem pick_congr {α} (u : Bool) {f g : Bool → Outcome α} (h : ∀ a, f a = g a) : pick u f = pick u g := by
  rw [funext h]

theorem kpick_all [Labels] (u : Bool) (f : Bool → Effects) (post : MachineState → Prop) :
    (kpick u f).All post ↔ Pick.all u (fun a => (f a).All post) := by
  cases u <;> rfl

/-- Every behaviour of `x` is `r a` for a bit `a` that `pick u` may choose, and each such `r a` is a
behaviour. -/
def _root_.KrakenSDM.Outcome.Picks {α} (u : Bool) (x : Outcome α) (r : Bool → α) : Prop :=
  ∀ P, x.All P ↔ Pick.all u (fun a => P (r a))

theorem _root_.KrakenSDM.Outcome.picks_pick {α} (u : Bool) {f : Bool → Outcome α} {r : Bool → α} (h : ∀ a, (f a).Det (r a)) :
    (pick u f).Picks u r := fun P => by
  rw [pick_all]; cases u
  · exact (h false).all P
  · exact forall_congr' fun a => (h a).all P

theorem _root_.KrakenSDM.Outcome.picks_ok {α} (u : Bool) (r : Bool → α) : (pick u fun a => .ok (r a)).Picks u r :=
  Outcome.picks_pick u fun _ => rfl

/-- One step of the spec and of Kraken from related states, with one outcome for each choice of
the undefined bit: the spec ends in `σ' a`, Kraken proves exactly the properties of every `k a`, and
the two are related. -/
structure DetStep [Labels] (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (u : Bool) (σ' : Bool → St) (k : Bool → MachineState),
    (Sdm.runAt e p.lower.toBitVec σ).Picks u (fun a => ((), σ' a)) ∧
    (∀ a, Inv (σ' a) ∧ (σ' a).code = σ.code ∧ Rel (k a) (σ' a)) ∧
    ∀ post, (Kraken.run i s p).All post ↔ Pick.all u (fun a => post (k a))

/-- `MatchesSDM` from a single-outcome step at every setting. -/
theorem matches_of_step (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.value p) = some e →
      ∀ s σ, Setting e s p σ → DetStep i e s p σ) : MatchesSDM i := by
  refine ⟨fun _ p choice e he s σ post hs _ hk => ?_, fun _ _ p choice e he s σ post hs hspec => ?_⟩
  · obtain ⟨u, σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs).run
    rw [Sdm.run_eq _ _ _ e he p σ hs.inv hs.placed hs.rel.pc, hrun]
    exact ((hK post).mp hk).imp fun a hk => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, hk⟩
  · obtain ⟨u, σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs).run
    rw [Sdm.run_eq _ _ _ e he p σ hs.inv hs.placed hs.rel.pc, hrun] at hspec
    exact (hK post).mpr (hspec.imp fun a h => h (k a) (hr a).2.2)

/-- One step of the spec and of Kraken from related states that reads memory at `A` first, at
width `w`: the spec's read is in a null `DS` or `SS` (`NullData`), from a state `τ` still in the
environment and related to Kraken's (the start of the step, or with `Next_IP` already written),
then continues with `tail`;
Kraken proves `post` exactly when its load succeeds with some `v`, `Q` holds (a later access is
mapped, or `True`), and `post` holds of every `k v a`;
and for each such `v` the spec's continuation faults without `Q`, and with `Q` picks among the
`σ' v a`, related to `k v a`. -/
structure MemStep [Labels] (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (τ : St) (w : Width) (seg : Segment) (A : BitVec 64) (acc : Memory_Access_Type) (tail : Bits → M Unit)
      (Q : Prop) (u : Bool) (σ' : Int → Bool → St) (k : Int → Bool → MachineState),
    Inv τ ∧ Rel ⟨s, p.lower⟩ τ ∧ NullData seg ∧
    (acc == .Memory_Read || acc == .Memory_Read_Modify_Write) = true ∧
    Sdm.runAt e p.lower.toBitVec σ = ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int) acc).run τ).bind
      (fun r => (tail r.1).run r.2) ∧
    (∀ post, (Kraken.run i s p).All post ↔
      ∃ v, Mem.loadInt s.dmem A w.bytes = some v ∧ Q ∧ Pick.all u (fun a => post (k v a))) ∧
    ∀ v, Mem.loadInt s.dmem A w.bytes = some v →
      (¬ Q → ∀ P, ¬ ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).All P) ∧
      (Q → ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).Picks u (fun a => ((), σ' v a)) ∧
        ∀ a, Inv (σ' v a) ∧ (σ' v a).code = σ.code ∧ Rel (k v a) (σ' v a))

/-- `MemStep` where nothing after the read can fault (`Q` is `True`). -/
theorem MemStep.ofPicks [Labels] {i : Instr} {e : Enc} {s : MachineData} {p : Std.Rco Int64} {σ : St}
    (h : ∃ (τ : St) (w : Width) (seg : Segment) (A : BitVec 64) (acc : Memory_Access_Type) (tail : Bits → M Unit)
      (u : Bool) (σ' : Int → Bool → St) (k : Int → Bool → MachineState),
    Inv τ ∧ Rel ⟨s, p.lower⟩ τ ∧ NullData seg ∧
    (acc == .Memory_Read || acc == .Memory_Read_Modify_Write) = true ∧
    Sdm.runAt e p.lower.toBitVec σ = ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int) acc).run τ).bind
      (fun r => (tail r.1).run r.2) ∧
    (∀ post, (Kraken.run i s p).All post ↔
      ∃ v, Mem.loadInt s.dmem A w.bytes = some v ∧ Pick.all u (fun a => post (k v a))) ∧
    ∀ v, Mem.loadInt s.dmem A w.bytes = some v →
      ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).Picks u (fun a => ((), σ' v a)) ∧
      ∀ a, Inv (σ' v a) ∧ (σ' v a).code = σ.code ∧ Rel (k v a) (σ' v a)) : MemStep i e s p σ := by
  obtain ⟨τ, w, seg, A, acc, tail, u, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := h
  exact ⟨τ, w, seg, A, acc, tail, True, u, σ', k, hτ, hτr, hseg, hacc, hrun,
    fun post => (hK post).trans (exists_congr fun _ => and_congr_right fun _ => (true_and _).symm.to_iff),
    fun v hv => ⟨fun hQ => absurd trivial hQ, fun _ => ht v hv⟩⟩

/-- `MatchesSDM` from a step that reads memory first, at every setting. -/
theorem matches_of_mem (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.value p) = some e →
      ∀ s σ, Setting e s p σ → MemStep i e s p σ) : MatchesSDM i := by
  refine ⟨fun _ p choice e he s σ post hs _ hk => ?_, fun _ _ p choice e he s σ post hs hspec => ?_⟩
  · obtain ⟨τ, w, seg, A, acc, tail, Q, u, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs).run
    rw [Sdm.run_eq _ _ _ e he p σ hs.inv hs.placed hs.rel.pc] at ⊢
    obtain ⟨hinv, hrel, _⟩ := hs
    obtain ⟨v, hload, hQ, hk⟩ := (hK post).mp hk
    have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
    obtain ⟨htail, hr⟩ := (ht v hload).2 hQ
    rw [hrun, hread.bind, htail]
    exact hk.imp fun a hk => ⟨(hr a).1, (hr a).2.1, k v a, (hr a).2.2, hk⟩
  · obtain ⟨τ, w, seg, A, acc, tail, Q, u, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs).run
    rw [Sdm.run_eq _ _ _ e he p σ hs.inv hs.placed hs.rel.pc] at hspec
    obtain ⟨hinv, hrel, _⟩ := hs
    rw [hK]
    rw [hrun, Outcome.All_bind] at hspec
    cases hload : Mem.loadInt s.dmem A w.bytes with
    | none =>
      exact absurd hspec (Logical_Mem_Read_fault_w w _ τ hτ hτr seg hseg A acc hload _)
    | some v =>
      have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
      rw [hread.all] at hspec
      by_cases hQ : Q
      · obtain ⟨htail, hr⟩ := (ht v hload).2 hQ
        rw [htail] at hspec
        exact ⟨v, rfl, hQ, hspec.imp fun a h => h (k v a) (hr a).2.2⟩
      · exact absurd hspec ((ht v hload).1 hQ _)

end KrakenSDM.Spec
