import Binman.DPStep
import Binman.DevStep
import Binman.Progress

/-!
# The copy phase ends (`copy_ends`)

In the copy phase the objects still to copy (`ToCopy`: marked, untouched, in the evacuation
set) only become fewer: the evacuation set and the untouched headers do not change outside
choose, and a new mark bit in this phase lies in a young region (an allocation) or outside the
evacuation set (a collector copy, placed in an available address). A collector copy in flight
(`cop`) is made only for an object still to copy, and is removed only by its install (`ins`),
which leaves the header touched.

**Theorem (`copy_ends`).** In an infinite run that is weakly fair, on effects, to the copy of each
object (`cpy`), to the install of each copy in flight (`ins`) and to the end of the phase
(`rd`), in which the copy phase always has room for a copy (`Room`, the copy-reserve
obligation of R2), and which enters the copy phase with finitely many objects to copy and
copies in flight, the copy phase reaches `done`.

`Room` and the finiteness at the start are hypotheses, not derived: the model's heap is not
finite (no bound on addresses), and the reserve is a sizing obligation.
-/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-- The objects still to copy: marked, untouched, in a region of the evacuation set. -/
def ToCopy (C : Cfg) (s : St) (x : Nat) : Prop :=
  s.ev (C.reg x) ∧ s.mark x ∧ s.rs x = .untouched

/-- Forward induction from a point. -/
theorem fwd_ind {P : Nat → Prop} {m : Nat} (h : P m) (hs : ∀ k, m ≤ k → P k → P (k + 1)) :
    ∀ k, m ≤ k → P k := by
  intro k hk
  induction k with
  | zero => have : m = 0 := by omega
            subst this; exact h
  | succ k ih =>
    by_cases hk' : m = k + 1
    · subst hk'; exact h
    · exact hs k (by omega) (ih (by omega))

/-- The copy phase is left only for `done`. -/
theorem copy_cp {s s' : St} {l : Lbl} (E : EpInv C s) (hst : Step C D s l s')
    (h : s.cp = .copy) : s'.cp = .copy ∨ s'.cp = .done := by
  rcases step_cp hst with h' | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h2, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
      ⟨h', _⟩
  · exact .inl (h'.trans h)
  · rw [h] at h'; cases h'
  · rw [h] at h'; cases h'
  · have := E.stage (by omega); rw [h] at this; cases this
  · rw [h] at h'; cases h'
  · rw [h] at h'; cases h'
  · rw [h] at h'; cases h'
  · exact .inr h'

/-- In the copy phase (no scan open), a new mark bit lies in a young region (an allocation) or
outside the evacuation set (a collector copy). -/
theorem copy_mark_new {s s' : St} {l : Lbl} (hst : Step C D s l s') (hcp : s.cp = .copy)
    (hsc : s.sc = none) {a : Nat} (hm : s'.mark a) (hn : ¬ s.mark a) :
    s'.young (C.reg a) ∨ ¬ s.ev (C.reg a) := by
  cases hst with
  | al t j b =>
    simp only [alSt] at hm ⊢
    split at hm
    · by_cases hab : a = b
      · subst hab; exact .inl (by simp [upd])
      · rw [upd_ne _ _ hab] at hm; exact absurd hm hn
    · exact absurd hm hn
  | sp t u c j A arg =>
    simp only [spSt, alSt] at hm ⊢
    split at hm
    · by_cases hab : a = C.tid u
      · subst hab; exact .inl (by simp [upd])
      · rw [upd_ne _ _ hab] at hm; exact absurd hm hn
    · exact absurd hm hn
  | tr x htr => rw [hcp] at htr; cases htr
  | trE x _ hsc' => rw [hsc] at hsc'; cases hsc'
  | cpy x b _ _ _ _ _ hav _ =>
    by_cases hab : a = b
    · subst hab; exact .inr hav.2
    · have : upd s.mark b True a := hm
      rw [upd_ne _ _ hab] at this; exact absurd this hn
  | h1 => exact absurd hm id
  | trC x f v => rw [scC_mark] at hm; exact absurd hm hn
  | ld t h i f j a' e o => rw [ldSt_mark] at hm; exact absurd hm hn
  | ck t Dp => simp only [ckSt_mark] at hm; exact absurd hm hn
  | cAck c => simp only [ackSt_mark] at hm; exact absurd hm hn
  | res t c Dp =>
    split at hm
    · simp only [ckSt_mark] at hm; exact absurd hm hn
    · simp only [ackSt_mark] at hm; exact absurd hm hn
  | trM x => split at hm <;> exact absurd hm hn
  | ins x b => split at hm <;> exact absurd hm hn
  | _ => exact absurd hm hn

/-- The state facts the copy-phase argument uses: stated over a run on which
they hold, not over `Reach`; `JC.ofReach` gives them on base runs. -/
structure JC (C : Cfg) (s : St) : Prop where
  inv : Inv C s
  scan : ScanInv C s
  yev : ∀ r, s.ev r → ¬ s.young r

theorem JC.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : Reach C D s) : JC C s :=
  ⟨Inv.ofReach hf4 hf5 h, ScanInv.ofReach hf4 hf5 h, young_ev h⟩

/-- `tocopy_shrink` from the facts of `JC` at both states. -/
theorem tocopy_shrinkJ {s s' : St} {l : Lbl} (J : JC C s) (J' : JC C s')
    (hst : Step C D s l s') (hcp : s.cp = .copy) {x : Nat}
    (h : ToCopy C s' x) : ToCopy C s x := by
  have hne : s.cp ≠ .ended := by rw [hcp]; decide
  have hev : s'.ev = s.ev := (step_ev hst).resolve_right hne
  obtain ⟨he, hm, hu⟩ := h
  have he' : s.ev (C.reg x) := by rw [← hev]; exact he
  refine ⟨he', ?_, (step_rs_untouched hst hu).resolve_right hne⟩
  refine Classical.byContradiction fun hn => ?_
  have hsc : s.sc = none := J.scan.none_of (by rw [hcp]; decide)
  rcases copy_mark_new hst hcp hsc hm hn with hy | hy
  · exact J'.yev _ he hy
  · exact hy he'

/-- In the copy phase the objects still to copy only become fewer. -/
theorem tocopy_shrink (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hR : Reach C D s) (hst : Step C D s l s') (hcp : s.cp = .copy) {x : Nat}
    (h : ToCopy C s' x) : ToCopy C s x :=
  tocopy_shrinkJ (JC.ofReach hf4 hf5 hR) (JC.ofReach hf4 hf5 (Reach.step hR hst)) hst hcp h

/-- A copy in flight is made only for an object still to copy (in the copy phase), and is
removed only by its install, which leaves the header touched. -/
theorem step_cop {s s' : St} {l : Lbl} (hst : Step C D s l s') {y : Nat}
    (h : s'.cop y ≠ s.cop y) :
    (s.cop y = none ∧ s.cp = .copy ∧ ToCopy C s y) ∨ (s'.cop y = none ∧ s'.rs y ≠ .untouched) := by
  cases hst
  case cpy x b hcp hev hm hu hco _ _ =>
    by_cases hyx : y = x
    · subst hyx; exact .inl ⟨hco, hcp, hev, hm, hu⟩
    · exact absurd (upd_ne _ _ hyx) h
  case ins x b hx =>
    by_cases hyx : y = x
    · subst hyx; right; split
      · simp [upd]
      · rename_i hu; exact ⟨by simp [upd], hu⟩
    · exfalso; apply h; split <;> exact upd_ne _ _ hyx
  case ld => exfalso; apply h; dsimp only [ldSt]; split <;> rfl
  case trM => exfalso; apply h; split <;> rfl
  case tr => exfalso; apply h; dsimp only [trSt]; split <;> rfl
  case trC => exfalso; apply h; dsimp only [scC]; split <;> rfl
  case ck => exfalso; apply h; simp
  case cAck => exfalso; apply h; simp
  case res => exfalso; apply h; dsimp only; split <;> simp
  all_goals exact absurd rfl h

/-- Weak fairness, on effects, of the copy phase's steps: the copy of each object still to copy
(enabled when there is room), the install of each copy in flight, and the end of the phase. -/
structure CFair (C : Cfg) (D : Design) (ρ : Nat → St) : Prop where
  cpy : ∀ x, WFair (fun n => (ρ n).cp = .copy ∧ ToCopy C (ρ n) x ∧ (ρ n).cop x = none ∧
      ∃ b, (ρ n).avail C b ∧ ∀ u, C.tid u ≠ b)
    (fun n => (ρ (n + 1)).cop x ≠ none ∨ ¬ ToCopy C (ρ (n + 1)) x)
  ins : ∀ x b, WFair (fun n => (ρ n).cop x = some b) (fun n => (ρ (n + 1)).cop x ≠ some b)
  rd : WFair (fun n => (ρ n).cp = .copy ∧ (∀ x, ¬ ToCopy C (ρ n) x) ∧ ∀ x, (ρ n).cop x = none)
    (fun n => (ρ (n + 1)).cp = .done)

/-- Room for copies (the copy reserve, R2's obligation): in the copy phase some address outside
the evacuation set is free and is no thread's descriptor. -/
def Room (C : Cfg) (ρ : Nat → St) : Prop :=
  ∀ m, (ρ m).cp = .copy → ∃ b, (ρ m).avail C b ∧ ∀ u, C.tid u ≠ b

/-- A copy in flight that is not installed stays (over base steps from `m` on). -/
theorem cop_staysS {ρ : Nat → St} {y b m : Nat}
    (hS : ∀ k, m ≤ k → ∃ l, Step C D (ρ k) l (ρ (k + 1))) (h : (ρ m).cop y = some b)
    (hu : ∀ k, m ≤ k → (ρ (k + 1)).cop y = none → (ρ (k + 1)).rs y = .untouched) :
    ∀ k, m ≤ k → (ρ k).cop y = some b := by
  refine fwd_ind h fun k hk h0 => Classical.byContradiction fun hne => ?_
  obtain ⟨_, hs⟩ := hS k hk
  rcases step_cop hs (y := y) (by rw [h0]; exact hne) with ⟨h1, _⟩ | ⟨h1, h2⟩
  · rw [h0] at h1; cases h1
  · exact h2 (hu k hk h1)

/-- A copy in flight that is not installed stays. -/
theorem cop_stays {ρ : Nat → St} (hr : Run C D ρ) {y b m : Nat} (h : (ρ m).cop y = some b)
    (hu : ∀ k, m ≤ k → (ρ (k + 1)).cop y = none → (ρ (k + 1)).rs y = .untouched) :
    ∀ k, m ≤ k → (ρ k).cop y = some b :=
  cop_staysS (fun k _ => hr.2 k) h hu

/-- `copy_ends` over a run on which `JC` holds and whose steps from `n` on are base steps outside
tracing. -/
theorem copy_endsJ {ρ : Nat → St} {n K : Nat} (hJ : ∀ m, JC C (ρ m))
    (hS : ∀ m, n ≤ m → (ρ m).cp ≠ .trace → ∃ l, Step C D (ρ m) l (ρ (m + 1)))
    (F : CFair C D ρ) (hR : Room C ρ) (h : (ρ n).cp = .copy)
    (hK : ∀ x, K ≤ x → ¬ ToCopy C (ρ n) x ∧ (ρ n).cop x = none) :
    ∃ m, n ≤ m ∧ (ρ m).cp = .done := by
  refine Classical.byContradiction fun hn => ?_
  have hc : ∀ m, n ≤ m → (ρ m).cp = .copy := by
    refine fwd_ind h fun k hk h0 => ?_
    obtain ⟨_, hs⟩ := hS k hk (by rw [h0]; decide)
    rcases copy_cp (hJ k).inv.ep hs h0 with h' | h'
    · exact h'
    · exact absurd ⟨k + 1, by omega, h'⟩ hn
  have hS' : ∀ m, n ≤ m → ∃ l, Step C D (ρ m) l (ρ (m + 1)) := fun m hm =>
    hS m hm (by rw [hc m hm]; decide)
  have shrink : ∀ m, n ≤ m → ∀ x, ToCopy C (ρ (m + 1)) x → ToCopy C (ρ m) x := by
    intro m hm x hx
    obtain ⟨_, hs⟩ := hS' m hm
    exact tocopy_shrinkJ (hJ m) (hJ (m + 1)) hs (hc m hm) hx
  have shrinkN : ∀ m, n ≤ m → ∀ x, ToCopy C (ρ m) x → ToCopy C (ρ n) x := by
    intro m hm x
    refine fwd_ind (P := fun m => ToCopy C (ρ m) x → ToCopy C (ρ n) x) id
      (fun k hk ih hx => ih (shrink k hk x hx)) m hm
  have out : ∀ x m, n ≤ m → ¬ ToCopy C (ρ m) x → ∀ k, m ≤ k → ¬ ToCopy C (ρ k) x :=
    fun x m hm h0 => fwd_ind h0 fun k hk ih hx => ih (shrink k (by omega) x hx)
  -- every object leaves the set of objects to copy
  have leave : ∀ x, ∃ m, n ≤ m ∧ ¬ ToCopy C (ρ m) x := by
    intro x
    refine Classical.byContradiction fun hx => ?_
    have hin : ∀ m, n ≤ m → ToCopy C (ρ m) x := fun m hm =>
      Classical.byContradiction fun h' => hx ⟨m, hm, h'⟩
    have hnone : ∀ m, n ≤ m → (ρ m).cop x = none := by
      intro m hm
      cases hcx : (ρ m).cop x with
      | none => rfl
      | some b =>
        exfalso
        have hk := cop_staysS (fun k hk => hS' k (by omega)) hcx
          (fun k hk _ => (hin (k + 1) (by omega)).2.2)
        obtain ⟨k, hk1, hk2⟩ := wf_ev (F.ins x b) (T := m) hk
        exact hk2 (hk (k + 1) (by omega))
    obtain ⟨k, hk1, hk2⟩ := wf_ev (F.cpy x) (T := n) (fun m hm =>
      ⟨hc m hm, hin m hm, hnone m hm, hR m (hc m hm)⟩)
    rcases hk2 with h' | h'
    · exact h' (hnone (k + 1) (by omega))
    · exact h' (hin (k + 1) (by omega))
  obtain ⟨T1, hT1⟩ := ev_all (P := fun x m => ¬ ToCopy C (ρ m) x) K (fun x _ => by
    obtain ⟨m, hm, h'⟩ := leave x
    exact ⟨m, fun k hk => out x m hm h' k hk⟩)
  have hall : ∀ m, max n T1 ≤ m → ∀ x, ¬ ToCopy C (ρ m) x := by
    intro m hm x
    by_cases hx : x < K
    · exact hT1 m (by omega) x hx
    · exact fun h' => (hK x (by omega)).1 (shrinkN m (by omega) x h')
  -- a copy in flight was in flight at the start, or made for an object to copy at the start
  have copN : ∀ m, n ≤ m → ∀ y, (ρ m).cop y ≠ none → (ρ n).cop y ≠ none ∨ ToCopy C (ρ n) y := by
    intro m hm y
    refine fwd_ind (P := fun m => (ρ m).cop y ≠ none → (ρ n).cop y ≠ none ∨ ToCopy C (ρ n) y)
      .inl (fun k hk ih hy => ?_) m hm
    by_cases he : (ρ (k + 1)).cop y = (ρ k).cop y
    · exact ih (by rw [← he]; exact hy)
    · obtain ⟨_, hs⟩ := hS' k hk
      rcases step_cop hs he with ⟨_, _, ht⟩ | ⟨h0, _⟩
      · exact .inr (shrinkN k hk y ht)
      · exact absurd h0 hy
  -- after every object has left, every copy in flight is installed and none is made
  have copOut : ∀ y, ∃ T, ∀ m, T ≤ m → (ρ m).cop y = none := by
    intro y
    have stay : ∀ m, max n T1 ≤ m → (ρ m).cop y = none → (ρ (m + 1)).cop y = none := by
      intro m hm h0
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨_, hs⟩ := hS' m (by omega)
      rcases step_cop hs (y := y) (by rw [h0]; exact hne) with ⟨_, _, ht⟩ | ⟨h1, _⟩
      · exact hall m hm y ht
      · exact hne h1
    have ev0 : ∃ m, max n T1 ≤ m ∧ (ρ m).cop y = none := by
      cases hcy : (ρ (max n T1)).cop y with
      | none => exact ⟨_, Nat.le_refl _, hcy⟩
      | some b =>
        refine Classical.byContradiction fun hx => ?_
        have hk := cop_staysS (fun k hk => hS' k (by omega)) hcy
          (fun k hk h1 => absurd ⟨k + 1, by omega, h1⟩ hx)
        obtain ⟨k, hk1, hk2⟩ := wf_ev (F.ins y b) (T := max n T1) hk
        exact hk2 (hk (k + 1) (by omega))
    obtain ⟨m, hm, h0⟩ := ev0
    exact ⟨m, fwd_ind h0 fun k hk ih => stay k (by omega) ih⟩
  obtain ⟨T3, hT3⟩ := ev_all (P := fun y m => (ρ m).cop y = none) K (fun y _ => copOut y)
  have hcopall : ∀ m, max (max n T1) T3 ≤ m → ∀ y, (ρ m).cop y = none := by
    intro m hm y
    by_cases hy : y < K
    · exact hT3 m (by omega) y hy
    · refine Classical.byContradiction fun h' => ?_
      rcases copN m (by omega) y h' with h'' | h''
      · exact h'' (hK y (by omega)).2
      · exact (hK y (by omega)).1 h''
  obtain ⟨k, hk1, hk2⟩ := wf_ev F.rd (T := max (max n T1) T3) (fun m hm =>
    ⟨hc m (by omega), hall m (by omega), hcopall m hm⟩)
  rw [hc (k + 1) (by omega)] at hk2; cases hk2

/-- **The copy phase ends.** -/
theorem copy_ends (hf4 : D.f4 = true) (hf5 : D.f5 = true) {ρ : Nat → St} (hr : Run C D ρ)
    (F : CFair C D ρ) (hR : Room C ρ) {n K : Nat} (h : (ρ n).cp = .copy)
    (hK : ∀ x, K ≤ x → ¬ ToCopy C (ρ n) x ∧ (ρ n).cop x = none) :
    ∃ m, n ≤ m ∧ (ρ m).cp = .done :=
  copy_endsJ (fun m => JC.ofReach hf4 hf5 (Run.reach hr m)) (fun m _ _ => hr.2 m) F hR h hK

end Binman
