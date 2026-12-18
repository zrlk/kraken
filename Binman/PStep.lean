import Binman.Live
import Binman.Ragged

/-!
# Progress, single steps: what one step during tracing does to the termination measures

The measures of the marking argument (`Binman/Progress.lean`): threads not yet flipped (`UF`),
slots beyond the frontier (`DS`), live unmarked objects (`UM`), saved stacks holding a
reference that is not good (`SV`), and fields of live objects that are not good (`BF`). During
tracing every one of them only shrinks, every field write stores a good reference, and every
push comes with a loss in one of them or with a context leaving a slow path (`tr_push`). The
last needs the root-treatment rule P20: a rebind of good references neither pushes nor counts.
-/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-! ## Antitone families over a finite list stabilise -/

theorem anti_le {α : Type} {S : Nat → α → Prop} (hS : ∀ n x, S (n + 1) x → S n x)
    {k m : Nat} (hkm : k ≤ m) {x : α} (h : S m x) : S k x := by
  induction m with
  | zero => have : k = 0 := by omega
            subst this; exact h
  | succ m ih =>
    by_cases hk : k = m + 1
    · subst hk; exact h
    · exact ih (by omega) (hS m x h)

/-- A family of sets that only shrinks is eventually constant on any finite list. -/
theorem stab {α : Type} {S : Nat → α → Prop} (hS : ∀ n x, S (n + 1) x → S n x) :
    ∀ (L : List α) (n : Nat), ∃ n0, n ≤ n0 ∧ ∀ m, n0 ≤ m → ∀ x, x ∈ L → (S m x ↔ S n0 x)
  | [], n => ⟨n, Nat.le_refl _, fun _ _ x hx => absurd hx (List.not_mem_nil)⟩
  | y :: L, n => by
    obtain ⟨n1, hn1, h1⟩ := stab hS L n
    by_cases hy : ∃ k, n1 ≤ k ∧ ¬ S k y
    · obtain ⟨k, hk, hny⟩ := hy
      refine ⟨k, by omega, fun m hm x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨fun h => absurd (anti_le hS hm h) hny, fun h => absurd h hny⟩
      · rw [h1 m (by omega) x hx, h1 k hk x hx]
    · refine ⟨n1, hn1, fun m hm x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · have h2 : ∀ k, n1 ≤ k → S k x := fun k hk => Classical.byContradiction fun h => hy ⟨k, hk, h⟩
        exact ⟨fun _ => h2 n1 (Nat.le_refl _), fun _ => h2 m hm⟩
      · exact h1 m hm x hx

/-- The same, for a family that shrinks from step `b` on. -/
theorem stab_from {α : Type} {S : Nat → α → Prop} {b : Nat}
    (hS : ∀ n, b ≤ n → ∀ x, S (n + 1) x → S n x) (L : List α) (n : Nat) :
    ∃ n0, n ≤ n0 ∧ b ≤ n0 ∧ ∀ m, n0 ≤ m → ∀ x, x ∈ L → (S m x ↔ S n0 x) := by
  obtain ⟨k, hk, h⟩ := stab (S := fun m x => S (m + b) x)
    (fun m x hx => hS (m + b) (by omega) x (by rw [Nat.add_right_comm]; exact hx)) L n
  refine ⟨k + b, by omega, by omega, fun m hm x hx => ?_⟩
  have := h (m - b) (by omega) x hx
  rwa [Nat.sub_add_cancel (by omega)] at this


theorem anti_from {α : Type} {S : Nat → α → Prop} {b : Nat}
    (hS : ∀ m, b ≤ m → ∀ x, S (m + 1) x → S m x) {k m : Nat} (hbk : b ≤ k) (hkm : k ≤ m)
    {x : α} (h : S m x) : S k x := by
  induction m with
  | zero => have : k = 0 := by omega
            subst this; exact h
  | succ m ih =>
    by_cases hk : k = m + 1
    · subst hk; exact h
    · exact ih (by omega) (hS m (by omega) x h)

/-- A family that shrinks from `b` on and starts inside a finite list becomes constant. -/
theorem settle {α : Type} {S : Nat → α → Prop} {b : Nat}
    (hS : ∀ m, b ≤ m → ∀ x, S (m + 1) x → S m x) (L : List α) (hL : ∀ x, S b x → x ∈ L)
    (n : Nat) : ∃ n0, n ≤ n0 ∧ b ≤ n0 ∧ ∀ m, n0 ≤ m → ∀ x, S m x → S (m + 1) x := by
  obtain ⟨n0, hn, hb, h⟩ := stab_from hS L n
  refine ⟨n0, hn, hb, fun m hm x hx => ?_⟩
  have hxL : x ∈ L := hL x (anti_from hS (Nat.le_refl _) (by omega) hx)
  exact (h (m + 1) (by omega) x hxL).2 ((h m hm x hxL).1 hx)

/-- No loss from `n0` on: the family is constant from `n0` on. -/
theorem keep_all {α : Type} {S : Nat → α → Prop} {n0 : Nat}
    (h : ∀ m, n0 ≤ m → ∀ x, S m x → S (m + 1) x) {m : Nat} (hm : n0 ≤ m) {x : α}
    (hx : S n0 x) : S m x := by
  induction m with
  | zero => have : n0 = 0 := by omega
            subst this; exact hx
  | succ m ih =>
    by_cases hk : n0 = m + 1
    · subst hk; exact hx
    · exact h m (by omega) x (ih (by omega))

/-- Finitely many eventual properties hold together eventually. -/
theorem ev_all {P : Nat → Nat → Prop} (k : Nat)
    (h : ∀ i, i < k → ∃ T, ∀ m, T ≤ m → P i m) : ∃ T, ∀ m, T ≤ m → ∀ i, i < k → P i m := by
  induction k with
  | zero => exact ⟨0, fun _ _ _ hi => absurd hi (by omega)⟩
  | succ k ih =>
    obtain ⟨T1, h1⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨T2, h2⟩ := h k (by omega)
    refine ⟨max T1 T2, fun m hm i hi => ?_⟩
    by_cases hik : i = k
    · subst hik; exact h2 m (by omega)
    · exact h1 m (by omega) i (by omega)

/-- A common bound for finitely many finite sets. -/
theorem fin_bound (P : Nat → Nat → Prop) (h : ∀ t, ∃ K, ∀ i, K ≤ i → ¬ P t i) :
    ∀ k, ∃ K, ∀ t, t < k → ∀ i, K ≤ i → ¬ P t i
  | 0 => ⟨0, fun _ ht => absurd ht (by omega)⟩
  | k + 1 => by
    obtain ⟨K1, h1⟩ := fin_bound P h k
    obtain ⟨K2, h2⟩ := h k
    refine ⟨max K1 K2, fun t ht i hi => ?_⟩
    by_cases htk : t = k
    · subst htk; exact h2 i (by omega)
    · exact h1 t (by omega) i (by omega)

/-- The pairs `(a, b)` with `a < A` and `b < B`. -/
def pairs (A B : Nat) : List (Nat × Nat) :=
  (List.range A).flatMap (fun a => (List.range B).map (fun b => (a, b)))

theorem mem_pairs {A B : Nat} {p : Nat × Nat} (h1 : p.1 < A) (h2 : p.2 < B) : p ∈ pairs A B := by
  unfold pairs
  rw [List.mem_flatMap]
  exact ⟨p.1, List.mem_range.2 h1, List.mem_map.2 ⟨p.2, List.mem_range.2 h2, rfl⟩⟩

/-- The list `0, …, n - 1`. -/
theorem mem_range' {n x : Nat} : x ∈ List.range n ↔ x < n := List.mem_range

/-! ## Single steps during tracing -/

/-- Tracing ends only by the end of the final round, and the epoch does not change. -/
theorem tr_cp {s s' : St} {l : Lbl} (hst : Step C D s l s') (htr : s.cp = .trace) :
    (s'.cp = .trace ∨ s'.cp = .ended) ∧ s'.ep = s.ep := by
  cases hst <;> simp_all [ldSt, slSt, hlSt, alSt, trSt, pkPSt, wkSt, spSt, exSt, scC, healToBuf,
    healToQ] <;> (try split) <;> simp_all

/-- Without the field-by-field scan, no object is ever under scan. -/
theorem sc_none (hfs : D.fs = false) {s : St} (h : Reach C D s) : s.sc = none := by
  induction h with
  | init => rfl
  | step _ hst ih =>
    cases hst <;> simp_all [ldSt, slSt, hlSt, alSt, trSt, pkPSt, wkSt, spSt, exSt, healToBuf,
      healToQ, chSt] <;> (try split) <;> simp_all

/-- A step makes at most one address live. -/
theorem step_live {s s' : St} {l : Lbl} (hst : Step C D s l s') :
    ∃ b, ∀ a, s'.live a → s.live a ∨ a = b := by
  cases hst with
  | al t j b => exact ⟨b, fun a h => by
      simp only [alSt, upd] at h; split at h
      · exact .inr (by assumption)
      · exact .inl h⟩
  | sp t u c j A arg => exact ⟨C.tid u, fun a h => by
      simp only [spSt, alSt, upd] at h; split at h
      · exact .inr (by assumption)
      · exact .inl h⟩
  | cpy x b => exact ⟨b, fun a h => by
      simp only [upd] at h; split at h
      · exact .inr (by assumption)
      · exact .inl h⟩
  | ins x b => exact ⟨b, fun a h => by
      split at h
      · exact .inl h
      · simp only [upd] at h; split at h
        · exact absurd h (by simp)
        · exact .inl h⟩
  | ch E => exact ⟨0, fun a h => .inl h.1⟩
  | ld t h' i f j a e o =>
    exact ⟨0, fun x hx => by simp only [ldSt] at hx; split at hx <;> exact .inl hx⟩
  | trM x =>
    exact ⟨0, fun y hy => by split at hy <;> exact .inl hy⟩
  | trC x f v =>
    exact ⟨0, fun y hy => by simp only [scC] at hy; split at hy <;> exact .inl hy⟩
  | tr x =>
    exact ⟨0, fun y hy => by simp only [trSt] at hy; split at hy <;> exact .inl hy⟩
  | cAck c => exact ⟨0, fun y hy => by simp only [ackSt_live] at hy; exact .inl hy⟩
  | ck t Dp => exact ⟨0, fun y hy => by simp only [ckSt_live] at hy; exact .inl hy⟩
  | res t c Dp =>
    exact ⟨0, fun y hy => by
      split at hy
      · simp only [ckSt_live] at hy; exact .inl hy
      · simp only [ackSt_live] at hy; exact .inl hy⟩
  | _ => exact ⟨0, fun a h => .inl h⟩

/-- Finitely many addresses are live. -/
theorem live_bnd {s : St} (h : Reach C D s) : ∃ N, ∀ a, N ≤ a → ¬ s.live a := by
  induction h with
  | init => exact ⟨0, fun _ _ h => h⟩
  | step _ hst ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨b, hb⟩ := step_live hst
    refine ⟨max N (b + 1), fun a ha hl => ?_⟩
    rcases hb a hl with h | h
    · exact hN a (by omega) h
    · omega

/-! ## The measures -/

/-- Threads not yet flipped in the epoch. -/
def UF (C : Cfg) (s : St) (t : Nat) : Prop := t < C.nt ∧ s.seen t < s.ep
/-- Slots beyond the frontier. -/
def DS (C : Cfg) (s : St) (p : Nat × Nat) : Prop := p.1 < C.nt ∧ s.deep p.1 p.2
/-- Live objects not yet marked. -/
def UM (s : St) (x : Nat) : Prop := s.live x ∧ ¬ s.mark x
/-- Fields of live objects that are not good. -/
def BF (s : St) (p : Nat × Nat) : Prop := s.live p.1 ∧ (s.fld p.1 p.2).good s.ep = false
/-- Threads parked in `park` whose saved stack holds a reference that is not good. -/
def SV (C : Cfg) (s : St) (t : Nat) : Prop :=
  t < C.nt ∧ s.sv t ∧ ∃ i, (s.fld (C.tid t) i).good s.ep = false

theorem tr_live_inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace)
    (I0 : Inv C s) {a : Nat} (h : s.live a) : s'.live a := by
  have I := (I0).r
  cases hst with
  | ins x b hc =>
    split
    · exact h
    · have := (I.cop x b hc).1; rw [htr] at this; exact absurd this (by simp)
  | ch E hcp => rw [htr] at hcp; exact absurd hcp (by simp)
  | ld t h' i f j a e o => simp only [ldSt]; split <;> exact h
  | trM x => split <;> exact h
  | trC x f v => simp only [scC]; split <;> exact h
  | tr x => simp only [trSt]; split <;> exact h
  | cAck c => simp only [ackSt_live]; exact h
  | ck t Dp => simp only [ckSt_live]; exact h
  | res t c Dp =>
    split
    · simp only [ckSt_live]; exact h
    · simp only [ackSt_live]; exact h
  | al t j b => simp only [alSt, upd]; split <;> trivial
  | sp t u c j A arg => simp only [spSt, alSt, upd]; split <;> trivial
  | cpy x b => simp only [upd]; split <;> trivial
  | _ => exact h

theorem tr_live (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace)
    (hR : Reach C D s) {a : Nat} (h : s.live a) : s'.live a :=
  tr_live_inv hf4 hf5 hst htr (Inv.ofReach hf4 hf5 hR) h

theorem tr_UF_inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace)
    (I0 : Inv C s) {t : Nat} (h : UF C s' t) : UF C s t := by
  have E := (I0).ep
  have hcs : ∀ c, c < C.nc → s.cseen c = s.ep := (E.hs (.inl htr)).2
  have hep := (tr_cp hst htr).2
  refine ⟨h.1, ?_⟩
  have h2 := h.2; rw [hep] at h2
  clear h
  cases hst <;> simp_all [ldSt, slSt, hlSt, alSt, trSt, pkPSt, wkSt, spSt, exSt, scC, healToBuf,
    healToQ] <;> (try split at h2) <;> (try simp_all) <;> (try (unfold upd at h2; split at h2 <;> simp_all))

theorem tr_UF (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace)
    (hR : Reach C D s) {t : Nat} (h : UF C s' t) : UF C s t :=
  tr_UF_inv hf4 hf5 hst htr (Inv.ofReach hf4 hf5 hR) h

theorem good_healR (s : St) (r : Ref) : (s.healR r).good s.ep = true :=
  good_of (EpLe_healR r) (EpGe_healR (Nat.le_refl _) r)

/-- A running thread's mask is current during tracing. -/
theorem runs_cur (E : EpInv C s) (htr : s.cp = .trace) {t : Nat} (h : s.runs C t) :
    s.seen t = s.ep := by
  rw [h.2.2.2]; exact (E.hs (.inl htr)).2 _ h.2.2.1

/-- A slot a running thread may use holds a good reference during tracing. -/
theorem slot_good (E : EpInv C s) (I : RInv C s) (htr : s.cp = .trace) {t i : Nat}
    (h : s.runs C t) (hd : ¬ s.deep t i) : (s.slot t i).good s.ep = true := by
  have := I.fslot t i hd; rw [runs_cur E htr h] at this
  exact good_of (I.le.2.1 t i) this

theorem fw_upd2 {g : Nat → Nat → Ref} {a' f' a f : Nat} {r : Ref}
    (h : upd g a' (upd (g a') f' r) a f ≠ g a f) : upd g a' (upd (g a') f' r) a f = r := by
  unfold upd at *; by_cases h1 : a = a' <;> by_cases h2 : f = f' <;> simp_all

theorem fw_upd1 {g : Nat → Nat → Ref} {x a f : Nat} {F : Nat → Ref}
    (h : upd g x F a f ≠ g a f) : a = x ∧ upd g x F a f = F f := by
  unfold upd at *; by_cases h1 : a = x <;> simp_all

/-- During tracing every field write stores a good reference. -/
theorem tr_fw_inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (I0 : Inv C s) {a f : Nat}
    (hne : s'.fld a f ≠ s.fld a f) : (s'.fld a f).good s.ep = true := by
  obtain ⟨E, I⟩ := I0
  cases hst with
  | st t h i f' j a' e o hc hi hj hs hf =>
    have hne' : upd s.fld a' (upd (s.fld a') f' (s.slot t j)) a f ≠ s.fld a f := hne
    show (upd s.fld a' (upd (s.fld a') f' (s.slot t j)) a f).good s.ep = true
    rw [fw_upd2 hne']; exact slot_good E I htr hc.1 hj
  | hl t h a' f' j sr v w hp =>
    simp only [hlSt] at hne ⊢
    by_cases hv : s.fld a' f' = v
    · rw [if_pos hv] at hne ⊢
      rw [fw_upd2 hne]
      have hw := (I.fheal t h a' f' j sr v w hp).2
      rw [runs_cur E htr (E.pend t h (by rw [hp]; simp))] at hw
      exact good_of (I.le.2.2.2.2 t h a' f' j sr v w hp).2 hw
    · rw [if_neg hv] at hne; exact absurd rfl hne
  | tr x =>
    simp only [trSt] at hne ⊢
    by_cases hm : s.mark x
    · rw [if_pos hm] at hne; exact absurd rfl hne
    · rw [if_neg hm] at hne ⊢
      dsimp only at hne ⊢
      obtain ⟨rfl, he⟩ := fw_upd1 hne
      rw [he] at hne ⊢; split
      · exact good_healR s _
      · rename_i h2; simp [h2] at hne
  | trC x f' v =>
    simp only [scC] at hne ⊢
    by_cases h1 : v.good s.ep = false ∧ s.fld x f' = v
    · rw [if_pos h1] at hne ⊢; dsimp only at hne ⊢; rw [fw_upd2 hne]; exact good_healR s _
    · rw [if_neg h1] at hne; exact absurd rfl hne
  | al t j b =>
    simp only [alSt] at hne ⊢
    obtain ⟨rfl, he⟩ := fw_upd1 hne; rw [he]; rfl
  | sp t u c j A arg =>
    simp only [spSt, alSt] at hne ⊢
    obtain ⟨rfl, he⟩ := fw_upd1 hne; rw [he]; rfl
  | pkP t k e o hc hd hn hs =>
    simp only [pkPSt] at hne ⊢
    obtain ⟨rfl, he⟩ := fw_upd1 hne; rw [he]
    exact slot_good E I htr hc.1 (hd f)
  | cpy x b hcp => rw [htr] at hcp; exact absurd hcp (by simp)
  | ld t h i f' j a' e o =>
    simp only [ldSt] at hne; split at hne <;> exact absurd rfl hne
  | trM x => split at hne <;> exact absurd rfl hne
  | ins x b => split at hne <;> exact absurd rfl hne
  | cAck c => simp only [ackSt_fld] at hne; exact absurd rfl hne
  | ck t Dp => simp only [ckSt_fld] at hne; exact absurd rfl hne
  | res t c Dp =>
    split at hne
    · simp only [ckSt_fld] at hne; exact absurd rfl hne
    · simp only [ackSt_fld] at hne; exact absurd rfl hne
  | _ => exact absurd rfl hne

theorem tr_fw (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (hR : Reach C D s) {a f : Nat}
    (hne : s'.fld a f ≠ s.fld a f) : (s'.fld a f).good s.ep = true :=
  tr_fw_inv hf4 hf5 hst htr (Inv.ofReach hf4 hf5 hR) hne

/-- During tracing an address made live holds a fresh, marked object with null fields. -/
theorem tr_newlive_inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (I0 : Inv C s)
    {a : Nat} (hn : ¬ s.live a) (h : s'.live a) : s'.mark a ∧ ∀ f, s'.fld a f = .null := by
  have hmk : isMark s.ep := (I0).ep.parity.1 (.inr (.inl htr))
  cases hst with
  | al t j b' =>
    simp only [alSt, upd] at h ⊢
    by_cases hab : a = b'
    · subst hab; simp [hmk, htr]
    · simp [hab] at h; exact absurd h hn
  | sp t u c j A arg =>
    simp only [spSt, alSt, upd] at h ⊢
    by_cases hab : a = C.tid u
    · subst hab; simp [hmk, htr]
    · simp [hab] at h; exact absurd h hn
  | cpy x b' hcp => rw [htr] at hcp; exact absurd hcp (by simp)
  | ins x b' => split at h
                · exact absurd h hn
                · simp only [upd] at h; split at h
                  · exact absurd h (by simp)
                  · exact absurd h hn
  | ch E => exact absurd h.1 hn
  | ld t h' i f j a' e o => simp only [ldSt] at h; split at h <;> exact absurd h hn
  | trM x => split at h <;> exact absurd h hn
  | trC x f v => simp only [scC] at h; split at h <;> exact absurd h hn
  | tr x => simp only [trSt] at h; split at h <;> exact absurd h hn
  | cAck c => simp only [ackSt_live] at h; exact absurd h hn
  | ck t Dp => simp only [ckSt_live] at h; exact absurd h hn
  | res t c Dp =>
    split at h
    · simp only [ckSt_live] at h; exact absurd h hn
    · simp only [ackSt_live] at h; exact absurd h hn
  | _ => exact absurd h hn

theorem tr_newlive (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (hR : Reach C D s)
    {a : Nat} (hn : ¬ s.live a) (h : s'.live a) : s'.mark a ∧ ∀ f, s'.fld a f = .null :=
  tr_newlive_inv hf4 hf5 hst htr (Inv.ofReach hf4 hf5 hR) hn h

/-- During tracing marks are only added. -/
theorem tr_mark {s s' : St} {l : Lbl} (hst : Step C D s l s') (htr : s.cp = .trace)
    {a : Nat} (h : s.mark a) : s'.mark a := by
  cases hst <;> simp_all [ldSt, slSt, hlSt, alSt, trSt, pkPSt, wkSt, spSt, exSt, scC, healToBuf,
    healToQ, upd] <;> (try split) <;> (try simp_all) <;> (try split) <;> (try simp_all) <;>
    (try (unfold upd; split <;> simp_all))

theorem ackSt_sv' (s : St) (c : Nat) : (ackSt C s c).sv = s.sv := by unfold ackSt; split <;> rfl
theorem ckSt_sv' (s : St) (t : Nat) (Dp : Nat → Prop) : (ckSt C s t Dp).sv = s.sv := by
  simp only [ckSt, healToBuf, ackSt_sv']

/-- During tracing a thread starts to save its stack only with good references. -/
theorem tr_sv_inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (I0 : Inv C s) {t : Nat}
    (h : s'.sv t) (hn : ¬ s.sv t) : ∀ i, (s'.fld (C.tid t) i).good s.ep = true := by
  obtain ⟨E, I⟩ := I0
  cases hst with
  | pkP t' k e o hc hd hn' hs =>
    simp only [pkPSt, upd] at h ⊢
    by_cases ht : t = t'
    · subst ht; intro i; simp only [ite_true]; exact slot_good E I htr hc.1 (hd i)
    · simp [ht] at h; exact absurd h hn
  | wk t' w k e o => simp only [wkSt, upd] at h; split at h
                     · simp at h
                     · exact absurd h hn
  | sp t' u c j A arg => simp only [spSt, alSt, upd] at h; split at h
                         · simp at h
                         · exact absurd h hn
  | ex t' => simp only [exSt, upd] at h; split at h
             · simp at h
             · exact absurd h hn
  | ld t h' i f j a' e o => simp only [ldSt] at h; split at h <;> exact absurd h hn
  | trM x => split at h <;> exact absurd h hn
  | trC x f v => simp only [scC] at h; split at h <;> exact absurd h hn
  | tr x => simp only [trSt] at h; split at h <;> exact absurd h hn
  | ins x b' => split at h <;> exact absurd h hn
  | cAck c => rw [ackSt_sv'] at h; exact absurd h hn
  | ck t' Dp => rw [ckSt_sv'] at h; exact absurd h hn
  | res t' c Dp =>
    split at h
    · rw [ckSt_sv'] at h; exact absurd h hn
    · rw [ackSt_sv'] at h; exact absurd h hn
  | _ => exact absurd h hn

theorem tr_sv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (hR : Reach C D s) {t : Nat}
    (h : s'.sv t) (hn : ¬ s.sv t) : ∀ i, (s'.fld (C.tid t) i).good s.ep = true :=
  tr_sv_inv hf4 hf5 hst htr (Inv.ofReach hf4 hf5 hR) h hn

/-- During tracing a slot goes beyond the frontier only when its thread is flipped. -/
theorem tr_deep_inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (I0 : Inv C s) {t i : Nat}
    (h : s'.deep t i) (hn : ¬ s.deep t i) : s.seen t < s.ep ∧ s'.seen t = s.ep := by
  obtain ⟨E, I⟩ := I0
  cases hst with
  | ck t' Dp _ _ _ _ _ hlt =>
    simp only [ckSt_deep, ckSt_seen, upd] at h ⊢
    by_cases ht : t = t'
    · subst ht; simp [hlt]
    · simp [ht] at h; exact absurd h hn
  | res t' c Dp =>
    split at h
    · rename_i hlt
      simp only [ckSt_deep, upd] at h
      by_cases ht : t = t'
      · subst ht; refine ⟨hlt, ?_⟩; simp only [*, ite_true]; simp [ckSt_seen, upd]
      · simp [ht] at h; exact absurd h hn
    · simp only [ackSt_deep] at h; exact absurd h hn
  | sp t' u c j A arg hc =>
    simp only [spSt, alSt, upd] at h
    by_cases ht : t = u
    · subst ht; simp only [ite_true] at h
      exact absurd (runs_cur E htr hc.1) h.2
    · simp [ht] at h; exact absurd h hn
  | wk t' w k e o => simp only [wkSt, upd] at h; split at h
                     · simp at h
                     · exact absurd h hn
  | frT t' i' =>
    have h' : upd s.deep t' (upd (s.deep t') i' False) t i := h
    exfalso; unfold upd at h'; by_cases ht : t = t' <;> by_cases hi : i = i' <;> simp_all
  | frC t' i' =>
    have h' : upd s.deep t' (upd (s.deep t') i' False) t i := h
    exfalso; unfold upd at h'; by_cases ht : t = t' <;> by_cases hi : i = i' <;> simp_all
  | ld t h' i f j a' e o => simp only [ldSt] at h; split at h <;> exact absurd h hn
  | trM x => split at h <;> exact absurd h hn
  | trC x f v => simp only [scC] at h; split at h <;> exact absurd h hn
  | tr x => simp only [trSt] at h; split at h <;> exact absurd h hn
  | ins x b' => split at h <;> exact absurd h hn
  | cAck c => simp only [ackSt_deep] at h; exact absurd h hn
  | _ => exact absurd h hn

theorem tr_deep (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (hR : Reach C D s) {t i : Nat}
    (h : s'.deep t i) (hn : ¬ s.deep t i) : s.seen t < s.ep ∧ s'.seen t = s.ep :=
  tr_deep_inv hf4 hf5 hst htr (Inv.ofReach hf4 hf5 hR) h hn

/-- Some measure loses an element, or a context leaves a slow path. -/
def Loss (C : Cfg) (s s' : St) : Prop :=
  (∃ t, UF C s t ∧ ¬ UF C s' t) ∨ (∃ p, DS C s p ∧ ¬ DS C s' p) ∨ (∃ x, UM s x ∧ ¬ UM s' x) ∨
    (∃ t, SV C s t ∧ ¬ SV C s' t) ∨
    (∃ t h a f j sr v, s.pc t h = .slow a f j sr v ∧ s'.pc t h ≠ s.pc t h)

/-- A closure is good during tracing. -/
theorem cl_good (E : EpInv C s) (I : RInv C s) (htr : s.cp = .trace) {c k : Nat} (hc : c < C.nc) :
    (s.cl c k).good s.ep = true := by
  have := I.fcl c k; rw [(E.hs (.inl htr)).2 c hc] at this
  exact good_of (I.le.2.2.1 c k) this

/-- During tracing every push (a counter moves) comes with a loss. -/
theorem tr_push_inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St}
    {l : Lbl} (hst : Step C D s l s') (htr : s.cp = .trace) (I0 : Inv C s) (hsc : s.sc = none)
    (hcnt : (∃ c, s'.cnt c ≠ s.cnt c) ∨ s'.ccnt ≠ s.ccnt) : Loss C s s' := by
  obtain ⟨E, I⟩ := I0
  have hcs : ∀ c, c < C.nc → s.cseen c = s.ep := (E.hs (.inl htr)).2
  have nog : ¬ (isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait) := by rw [htr]; simp
  cases hst with
  | sl t h a f j sr x e o hp =>
    refine .inr (.inr (.inr (.inr ⟨t, h, a, f, j, sr, _, hp, ?_⟩)))
    simp [slSt, hp]
  | rb t k i j hc hi hj =>
    exfalso
    have hB : ¬ (isMark s.ep ∧ ∃ a e o, (Ref.ptr a e o = s.slot t i ∨ Ref.ptr a e o = s.cl (s.cpu t) k) ∧
        (Ref.ptr a e o).good s.ep = false) := by
      rintro ⟨_, a, e, o, h | h, hb⟩
      · rw [h, slot_good E I htr hc.1 hi] at hb; exact absurd hb (by simp)
      · rw [h, cl_good E I htr hc.1.2.2.1] at hb; exact absurd hb (by simp)
    rcases hcnt with ⟨c, hc'⟩ | hc'
    · apply hc'; dsimp only; rw [htb_cnt_n (C := C) _ _ hB]
    · exact hc' rfl
  | frT t i hc hd => exact .inr (.inl ⟨(t, i), ⟨hc.1.1, hd⟩, fun h => by
      have h' : upd s.deep t (upd (s.deep t) i False) t i := h.2
      simp [upd] at h'⟩)
  | frC t i ht hd => exact .inr (.inl ⟨(t, i), ⟨ht, hd⟩, fun h => by
      have h' : upd s.deep t (upd (s.deep t) i False) t i := h.2
      simp [upd] at h'⟩)
  | ck t Dp ht _ _ _ _ hlt => exact .inl ⟨t, ⟨ht, hlt⟩, fun h => by
      have h2 := h.2; simp [upd] at h2⟩
  | cAck c hc =>
    exfalso; rw [ack_id (hcs c hc)] at hcnt
    rcases hcnt with ⟨c, h⟩ | h <;> exact h rfl
  | res t c Dp ht _ _ _ hc =>
    split
    · rename_i hlt; exact .inl ⟨t, ⟨ht, hlt⟩, fun h => by
        have h2 := h.2; simp [upd] at h2⟩
    · exfalso; split at hcnt
      · contradiction
      · rw [ack_id (by exact hcs c hc)] at hcnt
        rcases hcnt with ⟨c, h⟩ | h <;> exact h rfl
  | wk t w k e o ht _ hsv =>
    refine .inr (.inr (.inr (.inl ⟨t, ⟨ht, hsv, ?_⟩, fun h => by
      have h2 := h.2.1; simp [wkSt, upd] at h2⟩)))
    rcases hcnt with ⟨c, h⟩ | h
    · exact absurd rfl h
    · refine Classical.byContradiction fun hng => h ?_
      simp only [wkSt]
      refine htq_ccnt_n (C := C) _ ?_
      rintro ⟨_, a, e, o, ⟨i, hi⟩, hb⟩
      exact hng ⟨i, by rw [hi]; exact hb⟩
  | scP t ht hp hlt => exact .inl ⟨t, ⟨ht, hlt⟩, fun h => by
      have h2 := h.2; simp [healToQ, upd] at h2⟩
  | al t j b =>
    exfalso; rcases hcnt with ⟨c, h⟩ | h
    · apply h; simp only [alSt]; rw [if_neg nog]
    · exact h rfl
  | sp t u c j A arg =>
    exfalso; rcases hcnt with ⟨c, h⟩ | h
    · apply h; simp only [spSt, alSt]; rw [if_neg nog]
    · exact h rfl
  | tr x _ hq =>
    simp only [trSt] at hcnt ⊢
    by_cases hm : s.mark x
    · exfalso; rw [if_pos hm] at hcnt; rcases hcnt with ⟨c, h⟩ | h <;> exact h rfl
    · refine .inr (.inr (.inl ⟨x, ⟨I.live x (Rch.ofEntry (.inl hq)), hm⟩, fun h => ?_⟩))
      rw [if_neg hm] at h; exact h.2 (by simp)
  | trC x f v _ hs => rw [hsc] at hs; cases hs
  | ld t h i f j a e o =>
    exfalso; simp only [ldSt] at hcnt; split at hcnt <;> rcases hcnt with ⟨c, h⟩ | h <;> exact h rfl
  | trM x =>
    exfalso; split at hcnt <;> rcases hcnt with ⟨c, h⟩ | h <;> exact h rfl
  | ins x b =>
    exfalso; split at hcnt <;> rcases hcnt with ⟨c, h⟩ | h <;> exact h rfl
  | _ => exfalso; rcases hcnt with ⟨c, h⟩ | h <;> exact h rfl

theorem tr_push (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = false) {s s' : St}
    {l : Lbl} (hst : Step C D s l s') (htr : s.cp = .trace) (hR : Reach C D s)
    (hcnt : (∃ c, s'.cnt c ≠ s.cnt c) ∨ s'.ccnt ≠ s.ccnt) : Loss C s s' :=
  tr_push_inv hf4 hf5 hst htr (Inv.ofReach hf4 hf5 hR) (sc_none hfs hR) hcnt

/-- How a context's program counter moves during tracing. -/
theorem tr_pc_inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (I0 : Inv C s) {t : Nat} {h : Bool}
    (hne : s'.pc t h ≠ s.pc t h) :
    (s.pc t h = .idle ∧ ∃ a f j sr v, s'.pc t h = .slow a f j sr v ∧ s.fld a f = v ∧
        s'.fld a f = v ∧ v.good s.ep = false ∧ s.live a) ∨
    (∃ a f j sr v, s.pc t h = .slow a f j sr v ∧ ∃ w, s'.pc t h = .heal a f j sr v w) ∨
    (∃ a f j sr v w, s.pc t h = .heal a f j sr v w ∧ s'.pc t h = .idle ∧
        (s.fld a f ≠ v ∨ (s'.fld a f).good s.ep = true)) := by
  obtain ⟨E, I⟩ := I0
  cases hst with
  | ld t' h' i f j a e o hc hi hj hs =>
    simp only [ldSt] at hne ⊢
    split at hne
    · exact absurd rfl hne
    · rename_i hng
      rw [if_neg hng]
      have hse := runs_cur E htr hc.1
      by_cases htt : t = t' ∧ h = h'
      · obtain ⟨rfl, rfl⟩ := htt
        refine .inl ⟨?_, a, f, j, s.slot t i, s.fld a f, by simp [upd], rfl, rfl, ?_, ?_⟩
        · exact hc.2.1
        · rw [← hse]; simpa using hng
        · have h1 := I.le.2.1 t i; have h3 := I.fslot t i hi
          rw [hs] at h1 h3; rw [hse] at h3
          have he : e = s.ep := by simp only [EpLe, EpGe] at h1 h3; omega
          exact (tgt_cur (I.ok.2.1 t i) hs he).1
      · exfalso; apply hne; simp only [upd]
        by_cases ht : t = t'
        · subst ht; have : h ≠ h' := fun e => htt ⟨rfl, e⟩
          simp [upd, this]
        · simp [ht]
  | sl t' h' a f j sr x e o hp =>
    simp only [slSt, upd] at hne ⊢
    by_cases htt : t = t' ∧ h = h'
    · obtain ⟨rfl, rfl⟩ := htt
      exact .inr (.inl ⟨a, f, j, sr, _, hp, Ref.ptr (s.fwdA x) s.ep o, by simp [upd]⟩)
    · exfalso; apply hne
      by_cases ht : t = t'
      · subst ht; have : h ≠ h' := fun e => htt ⟨rfl, e⟩
        simp [upd, this]
      · simp [ht]
  | hl t' h' a f j sr v w hp =>
    simp only [hlSt] at hne ⊢
    by_cases htt : t = t' ∧ h = h'
    · obtain ⟨rfl, rfl⟩ := htt
      refine .inr (.inr ⟨a, f, j, sr, v, w, hp, by simp [upd], ?_⟩)
      by_cases hv : s.fld a f = v
      · refine .inr ?_
        rw [if_pos hv]; simp only [upd_same]
        have hw := (I.fheal t h a f j sr v w hp).2
        rw [runs_cur E htr (E.pend t h (by rw [hp]; simp))] at hw
        exact good_of (I.le.2.2.2.2 t h a f j sr v w hp).2 hw
      · exact .inl hv
    · exfalso; apply hne; simp only [upd]
      by_cases ht : t = t'
      · subst ht; have : h ≠ h' := fun e => htt ⟨rfl, e⟩
        simp [upd, this]
      · simp [ht]
  | trM x => exfalso; split at hne <;> exact hne rfl
  | trC x f v => exfalso; simp only [scC] at hne; split at hne <;> exact hne rfl
  | tr x => exfalso; simp only [trSt] at hne; split at hne <;> exact hne rfl
  | ins x b => exfalso; split at hne <;> exact hne rfl
  | cAck c => exfalso; simp only [ackSt_pc] at hne; exact hne rfl
  | ck t' Dp => exfalso; simp only [ckSt_pc] at hne; exact hne rfl
  | res t' c Dp =>
    exfalso; split at hne
    · simp only [ckSt_pc] at hne; exact hne rfl
    · simp only [ackSt_pc] at hne; exact hne rfl
  | _ => exact absurd rfl hne

theorem tr_pc (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hst : Step C D s l s') (htr : s.cp = .trace) (hR : Reach C D s) {t : Nat} {h : Bool}
    (hne : s'.pc t h ≠ s.pc t h) :
    (s.pc t h = .idle ∧ ∃ a f j sr v, s'.pc t h = .slow a f j sr v ∧ s.fld a f = v ∧
        s'.fld a f = v ∧ v.good s.ep = false ∧ s.live a) ∨
    (∃ a f j sr v, s.pc t h = .slow a f j sr v ∧ ∃ w, s'.pc t h = .heal a f j sr v w) ∨
    (∃ a f j sr v w, s.pc t h = .heal a f j sr v w ∧ s'.pc t h = .idle ∧
        (s.fld a f ≠ v ∨ (s'.fld a f).good s.ep = true)) :=
  tr_pc_inv hf4 hf5 hst htr (Inv.ofReach hf4 hf5 hR) hne

/-! ## Grey entries appear only with a push -/

theorem hb_new (s : St) (R : Ref → Prop) (c c' x : Nat) (h : (healToBuf C s R c).buf c' x)
    (hn : ¬ s.buf c' x) : (healToBuf C s R c).cnt c' ≠ s.cnt c' := by
  by_cases hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false
  · rw [htb_cnt_y (C := C) _ _ hB]; rw [htb_buf_y (C := C) _ _ hB] at h
    unfold upd at h ⊢; split at h
    · rename_i hc; subst hc; simp
    · exact absurd h hn
  · rw [htb_buf_n (C := C) _ _ hB] at h; exact absurd h hn

theorem ack_new (s : St) (c c' x : Nat) (h : (ackSt C s c).buf c' x) (hn : ¬ s.buf c' x) :
    (ackSt C s c).cnt c' ≠ s.cnt c' := by
  unfold ackSt at h ⊢; split at h
  · rename_i hlt; rw [if_pos hlt]; exact hb_new (C := C) s _ c c' x h hn
  · exact absurd h hn

theorem ack_cnt_le (s : St) (c d : Nat) : s.cnt d ≤ (ackSt C s c).cnt d := ack_cnt (C := C) s c d

theorem ck_new (s : St) (t : Nat) (Dp : Nat → Prop) (c' x : Nat) (h : (ckSt C s t Dp).buf c' x)
    (hn : ¬ s.buf c' x) : (ckSt C s t Dp).cnt c' ≠ s.cnt c' := by
  simp only [ckSt] at h ⊢
  have h1 := ack_cnt_le (C := C) s (s.cpu t) c'
  have h2 := hb_cnt (C := C) (ackSt C s (s.cpu t))
    (R := fun r => ∃ i, ¬ Dp i ∧ s.slot t i = r) (s.cpu t) c'
  by_cases ha : (ackSt C s (s.cpu t)).buf c' x
  · have := ack_new (C := C) s (s.cpu t) c' x ha hn; omega
  · have := hb_new (C := C) _ _ _ c' x h ha; omega

theorem hq_new (s : St) (R : Ref → Prop) (x : Nat) (h : (healToQ C s R).q x) (hn : ¬ s.q x) :
    (healToQ C s R).ccnt ≠ s.ccnt := by
  by_cases hB : isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false
  · rw [htq_ccnt_y (C := C) _ hB]; omega
  · exfalso
    rcases h with h | ⟨hm, a, e, o, ⟨hR, hb⟩, _⟩
    · exact hn h
    · exact hB ⟨hm, a, e, o, hR, hb⟩

/-- During tracing an object enters a mark buffer only with a push. -/
theorem tr_buf (hf5 : D.f5 = true) {s s' : St} {l : Lbl} (hst : Step C D s l s')
    (htr : s.cp = .trace) {c x : Nat} (h : s'.buf c x) (hn : ¬ s.buf c x) :
    s'.cnt c ≠ s.cnt c := by
  have nog : ¬ (isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait) := by rw [htr]; simp
  cases hst with
  | sl t h' a f j sr x' e o =>
    simp only [slSt] at h ⊢
    split at h
    · rename_i hm; rw [if_pos hm]; unfold upd at h ⊢; split at h
      · rename_i hc; subst hc; simp
      · exact absurd h hn
    · exact absurd h hn
  | rb t k i j => exact hb_new (C := C) s _ _ c x h hn
  | frT t i => exact hb_new (C := C) s _ _ c x h hn
  | ck t Dp => exact ck_new (C := C) s t Dp c x h hn
  | cAck c' => exact ack_new (C := C) s c' c x h hn
  | res t c' Dp =>
    split at h
    · rename_i hlt; rw [if_pos hlt]; exact ck_new (C := C) _ t Dp c x h hn
    · rename_i hlt; rw [if_neg hlt]; exact ack_new (C := C) _ c' c x h hn
  | al t j b => simp only [alSt, if_neg nog] at h; exact absurd h hn
  | sp t u c' j A arg => simp only [spSt, alSt, if_neg nog] at h; exact absurd h hn
  | fl c' => simp only [upd] at h; split at h
             · exact absurd h id
             · exact absurd h hn
  | rB0 c' hf => rw [hf5] at hf; exact absurd hf (by simp)
  | h3 hcp => rw [htr] at hcp; exact absurd hcp (by simp)
  | ld t h' i f j a e o => simp only [ldSt] at h; split at h <;> exact absurd h hn
  | trM x' => split at h <;> exact absurd h hn
  | trC x' f v => simp only [scC] at h; split at h <;> exact absurd h hn
  | tr x' => simp only [trSt] at h; split at h <;> exact absurd h hn
  | ins x' b => split at h <;> exact absurd h hn
  | _ => exact absurd h hn

/-- During tracing an object is queued only from a buffer or with a push of the collector. -/
theorem tr_q (hf5 : D.f5 = true) {s s' : St} {l : Lbl} (hst : Step C D s l s')
    (htr : s.cp = .trace) {x : Nat} (h : s'.q x) (hn : ¬ s.q x) :
    (∃ c, c < C.nc ∧ s.buf c x) ∨ s'.ccnt ≠ s.ccnt := by
  cases hst with
  | frC t i => exact .inr (hq_new (C := C) s _ x h hn)
  | wk t w k e o => exact .inr (hq_new (C := C) s _ x h hn)
  | scP t => exact .inr (hq_new (C := C) s _ x h hn)
  | fl c hc => rcases h with h | h
               · exact absurd h hn
               · exact .inl ⟨c, hc, h⟩
  | tr x' =>
    simp only [trSt] at h ⊢
    split at h
    · simp only [upd] at h; split at h
      · simp at h
      · exact absurd h hn
    · rename_i hm; rw [if_neg hm]
      rcases h with ⟨_, h⟩ | ⟨_, a, e, o, ⟨f, hb, _⟩, _⟩
      · exact absurd h hn
      · refine .inr ?_; dsimp only; rw [if_pos ⟨f, hb⟩]; omega
  | trC x' f v =>
    simp only [scC] at h ⊢
    split at h
    · rename_i hc; rw [if_pos hc]; exact .inr (by dsimp only; omega)
    · exact absurd h hn
  | rB0 c' hf => rw [hf5] at hf; exact absurd hf (by simp)
  | h3 hcp => rw [htr] at hcp; exact absurd hcp (by simp)
  | ld t h' i f j a e o => simp only [ldSt] at h; split at h <;> exact absurd h hn
  | trM x' => split at h
              · simp only [upd] at h; split at h
                · simp at h
                · exact absurd h hn
              · exact absurd h hn
  | ins x' b => split at h <;> exact absurd h hn
  | trE x' => exfalso; simp only [upd] at h; split at h
              · simp at h
              · exact hn h
  | cAck c => simp only [ackSt_q] at h; exact absurd h hn
  | ck t Dp => simp only [ckSt_q] at h; exact absurd h hn
  | res t c Dp =>
    split at h
    · simp only [ckSt_q] at h; exact absurd h hn
    · simp only [ackSt_q] at h; exact absurd h hn
  | _ => exact absurd h hn

/-- The final round's bookkeeping during tracing. -/
theorem tr_round (hf5 : D.f5 = true) {s s' : St} {l : Lbl} (hst : Step C D s l s')
    (htr : s.cp = .trace) :
    (s'.rstage ≠ s.rstage → (s.rstage = 0 ∧ s'.rstage = 1 ∧ s'.r0 = s.cnt ∧ s'.rc0 = s.ccnt) ∨
      (s.rstage = 1 ∧ s'.rstage = 2) ∨ s'.rstage = 0) ∧
    (s.rstage ≠ 0 → s'.r0 = s.r0 ∧ s'.rc0 = s.rc0 ∧ (∀ c, s.rbuf c → s'.rbuf c) ∧
      (∀ t, s.rack t → s'.rack t)) := by
  cases hst <;> simp_all [ldSt, slSt, hlSt, alSt, trSt, pkPSt, wkSt, spSt, exSt, scC, healToBuf,
    healToQ] <;> (try split) <;> (try simp_all) <;> (try (unfold upd; split <;> simp_all)) <;>
    (try (intro c; unfold upd; split <;> simp_all)) <;> (try (intro t; unfold upd; split <;> simp_all))

end Binman
