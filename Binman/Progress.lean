import Binman.PStep

/-!
# Progress: marking ends under fairness

Termination of the marking part of a cycle: from the start of tracing, marking ends
(`mark_ends`), in every infinite run that is fair to the collector and to the steps that finish
an operation in flight, under the scheduling rule `Abandon` (P22) and the finiteness of the
frontier `DFin` (A14).

Fairness is stated on effects: an action "occurs" at step `n` when the state at `n + 1` shows
its effect. Each assumption is implied by weak fairness of the action itself. The handshakes
are in `Binman/Handshake.lean`.

The argument, by contradiction from a run that traces for ever: the measures of
`Binman/PStep.lean` only shrink and settle (`MCtx.settled`); then every thread is flipped and
no slot is beyond a frontier (`uf_empty`, `ds_empty`); no context enters a slow path, since its
heal would make a field good (`no_enter_slow`); the counters stop (`cnt_fixed`); every context
goes idle, the buffers and the queue drain (`idle_ev`, `buf_ev`, `q_ev`); and the next round
ends (`rounds_false`).
-/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-! ## Fair runs -/

/-- P22: the collector abandons a round only when its end has failed: at stage 2, after the
wave, with a push seen since the round's start or a scan open. -/
def RFail (C : Cfg) (s : St) : Prop :=
  s.rstage = 2 ∧ (∀ t, t < C.nt → s.rack t) ∧
    ¬ ((∀ c, c < C.nc → s.cnt c = s.r0 c) ∧ s.ccnt = s.rc0 ∧ s.sc = none)

/-- P22 on a run: a round is left only by its end or after it has failed. -/
def Abandon (C : Cfg) (ρ : Nat → St) : Prop :=
  ∀ n, (ρ n).rstage ≠ 0 → (ρ (n + 1)).rstage = 0 → (ρ (n + 1)).cp = .ended ∨ RFail C (ρ n)

/-- A14 on a run: every thread has finitely many slots beyond its frontier. -/
def DFin (ρ : Nat → St) : Prop := ∀ n t, ∃ K, ∀ i, K ≤ i → ¬ (ρ n).deep t i

/-- Weak fairness, on effects, of the steps marking needs: the collector's steps, and the steps
that finish an operation in flight (the slow path, the heal) or a frontier. -/
structure MFair (C : Cfg) (D : Design) (ρ : Nat → St) : Prop where
  sl : ∀ t h a f j sr x e o, WFair (fun n => (ρ n).pc t h = .slow a f j sr (.ptr x e o))
    (fun n => (ρ (n + 1)).pc t h ≠ .slow a f j sr (.ptr x e o))
  hl : ∀ t h a f j sr v w, WFair (fun n => (ρ n).pc t h = .heal a f j sr v w)
    (fun n => (ρ (n + 1)).pc t h ≠ .heal a f j sr v w)
  frC : ∀ t i, t < C.nt → WFair (fun n => (ρ n).deep t i) (fun n => ¬ (ρ (n + 1)).deep t i)
  scP : ∀ t, t < C.nt → WFair
    (fun n => (ρ n).parked t ∧ (ρ n).seen t < (ρ n).ep ∧ ∀ i, ¬ (ρ n).deep t i)
    (fun n => (ρ (n + 1)).seen t = (ρ (n + 1)).ep)
  fl : ∀ c, c < C.nc → WFair (fun _ => True) (fun n => ∀ x, ¬ (ρ (n + 1)).buf c x)
  tr : ∀ x, WFair (fun n => (ρ n).cp = .trace ∧ (ρ n).q x ∧ (ρ n).sc = none)
    (fun n => ρ (n + 1) = trSt (ρ n) x)
  rS : WFair (fun n => (ρ n).cp = .trace ∧ (ρ n).rstage = 0) (fun n => (ρ (n + 1)).rstage = 1)
  rB5 : ∀ c, c < C.nc → WFair (fun n => (ρ n).rstage = 1 ∧ ∀ x, ¬ (ρ n).buf c x)
    (fun n => (ρ (n + 1)).rbuf c)
  rQ5 : WFair (fun n => (ρ n).rstage = 1 ∧ (∀ c, c < C.nc → (ρ n).rbuf c) ∧ (∀ x, ¬ (ρ n).q x) ∧
      ∀ t, t < C.nt → (ρ n).seen t = (ρ n).ep ∧ ∀ i, ¬ (ρ n).deep t i)
    (fun n => (ρ (n + 1)).rstage = 2)
  rA5 : ∀ t, t < C.nt → WFair (fun n => (ρ n).rstage = 2 ∧
      ((ρ n).parked t ∨ ((ρ n).pc t false = .idle ∧ (ρ n).pc t true = .idle)))
    (fun n => (ρ (n + 1)).rack t)
  rE5 : WFair (fun n => rE5En C D (ρ n)) (fun n => (ρ (n + 1)).cp = .ended)
  rX : WFair (fun n => RFail C (ρ n)) (fun n => (ρ (n + 1)).rstage = 0)

theorem Run.reach {ρ : Nat → St} (hr : Run C D ρ) : ∀ m, Reach C D (ρ m)
  | 0 => hr.1
  | m + 1 => let ⟨_, h⟩ := hr.2 m; .step (Run.reach hr m) h

/-- The hypotheses of the marking argument, along a run that stays in tracing from `n`. -/
structure MCtx (C : Cfg) (D : Design) (ρ : Nat → St) (n : Nat) : Prop where
  f4 : D.f4 = true
  f5 : D.f5 = true
  fs : D.fs = false
  run : Run C D ρ
  fair : MFair C D ρ
  ab : Abandon C ρ
  dfin : DFin ρ
  tr : ∀ m, n ≤ m → (ρ m).cp = .trace

namespace MCtx

variable {ρ : Nat → St} {n : Nat} (K : MCtx C D ρ n)
include K

theorem reach (m : Nat) : Reach C D (ρ m) := Run.reach K.run m

theorem inv (m : Nat) : Inv C (ρ m) := Inv.ofReach K.f4 K.f5 (K.reach m)

theorem scan (m : Nat) : ScanInv C (ρ m) := ScanInv.ofReach K.f4 K.f5 (K.reach m)

theorem stp (m : Nat) : ∃ l, Step C D (ρ m) l (ρ (m + 1)) := K.run.2 m

theorem ep_succ {m : Nat} (hm : n ≤ m) : (ρ (m + 1)).ep = (ρ m).ep :=
  let ⟨_, h⟩ := K.stp m; (tr_cp h (K.tr m hm)).2

theorem ep_eq {m : Nat} (hm : n ≤ m) : (ρ m).ep = (ρ n).ep := by
  induction m with
  | zero => have : n = 0 := by omega
            subst this; rfl
  | succ m ih =>
    by_cases h : n = m + 1
    · subst h; rfl
    · rw [K.ep_succ (by omega), ih (by omega)]

theorem ufA {m : Nat} (hm : n ≤ m) {t : Nat} (h : UF C (ρ (m + 1)) t) : UF C (ρ m) t :=
  let ⟨_, hs⟩ := K.stp m; tr_UF K.f4 K.f5 hs (K.tr m hm) (K.reach m) h

theorem umA {m : Nat} (hm : n ≤ m) {x : Nat} (h : UM (ρ (m + 1)) x) : UM (ρ m) x := by
  obtain ⟨_, hs⟩ := K.stp m
  have htr := K.tr m hm
  refine ⟨Classical.byContradiction fun hn => h.2 (tr_newlive K.f4 K.f5 hs htr (K.reach m) hn h.1).1,
    fun hm' => h.2 (tr_mark hs htr hm')⟩

theorem bfA {m : Nat} (hm : n ≤ m) {p : Nat × Nat} (h : BF (ρ (m + 1)) p) : BF (ρ m) p := by
  obtain ⟨_, hs⟩ := K.stp m
  have htr := K.tr m hm
  have hep := K.ep_succ hm
  obtain ⟨hl, hb⟩ := h
  rw [hep] at hb
  have hlm : (ρ m).live p.1 := Classical.byContradiction fun hn => by
    have := (tr_newlive K.f4 K.f5 hs htr (K.reach m) hn hl).2 p.2
    rw [this] at hb; exact absurd hb (by simp [Ref.good])
  have heq : (ρ (m + 1)).fld p.1 p.2 = (ρ m).fld p.1 p.2 := Classical.byContradiction fun hne => by
    have := tr_fw K.f4 K.f5 hs htr (K.reach m) hne; rw [this] at hb; exact absurd hb (by simp)
  exact ⟨hlm, by rw [← heq]; exact hb⟩

theorem svA {m : Nat} (hm : n ≤ m) {t : Nat} (h : SV C (ρ (m + 1)) t) : SV C (ρ m) t := by
  obtain ⟨_, hs⟩ := K.stp m
  have htr := K.tr m hm
  have hep := K.ep_succ hm
  obtain ⟨ht, hsv, i, hb⟩ := h
  rw [hep] at hb
  have hsvm : (ρ m).sv t := Classical.byContradiction fun hn => by
    have := tr_sv K.f4 K.f5 hs htr (K.reach m) hsv hn i; rw [this] at hb; exact absurd hb (by simp)
  have heq : (ρ (m + 1)).fld (C.tid t) i = (ρ m).fld (C.tid t) i := Classical.byContradiction fun hne => by
    have := tr_fw K.f4 K.f5 hs htr (K.reach m) hne; rw [this] at hb; exact absurd hb (by simp)
  exact ⟨ht, hsvm, i, by rw [← heq]; exact hb⟩

end MCtx

namespace MCtx

variable {ρ : Nat → St} {n : Nat} (K : MCtx C D ρ n)
include K

/-- From some point on no measure loses an element. -/
theorem settled : ∃ T, n ≤ T ∧ ∀ m, T ≤ m →
    (∀ t, UF C (ρ m) t → UF C (ρ (m + 1)) t) ∧ (∀ p, DS C (ρ m) p → DS C (ρ (m + 1)) p) ∧
    (∀ x, UM (ρ m) x → UM (ρ (m + 1)) x) ∧ (∀ t, SV C (ρ m) t → SV C (ρ (m + 1)) t) ∧
    (∀ p, BF (ρ m) p → BF (ρ (m + 1)) p) ∧ (∀ p, DS C (ρ (m + 1)) p → DS C (ρ m) p) := by
  obtain ⟨n1, hn1, -, h1⟩ := settle (S := fun m t => UF C (ρ m) t) (b := n)
    (fun m hm t h => K.ufA hm h) (List.range C.nt) (fun t h => List.mem_range.2 h.1) n
  have dsA : ∀ m, n1 ≤ m → ∀ p, DS C (ρ (m + 1)) p → DS C (ρ m) p := by
    intro m hm p h
    refine ⟨h.1, Classical.byContradiction fun hn => ?_⟩
    obtain ⟨_, hs⟩ := K.stp m
    obtain ⟨hlt, heq⟩ := tr_deep K.f4 K.f5 hs (K.tr m (by omega)) (K.reach m) h.2 hn
    have h2 := (h1 m hm p.1 ⟨h.1, hlt⟩).2
    rw [K.ep_succ (by omega), heq] at h2; omega
  obtain ⟨Kd, hKd⟩ := fin_bound (fun t i => (ρ n1).deep t i) (K.dfin n1) C.nt
  obtain ⟨n2, hn2, hb2, h2⟩ := settle (S := fun m p => DS C (ρ m) p) (b := n1) dsA (pairs C.nt Kd)
    (fun p h => mem_pairs h.1 (Classical.byContradiction fun hk => hKd p.1 h.1 p.2 (by omega) h.2))
    n1
  obtain ⟨N, hN⟩ := live_bnd (K.reach n2)
  obtain ⟨n3, hn3, hb3, h3⟩ := settle (S := fun m x => UM (ρ m) x) (b := n2)
    (fun m hm x h => K.umA (by omega) h) (List.range N)
    (fun x h => List.mem_range.2 (Classical.byContradiction fun hx => hN x (by omega) h.1)) n2
  obtain ⟨n4, hn4, hb4, h4⟩ := settle (S := fun m t => SV C (ρ m) t) (b := n3)
    (fun m hm t h => K.svA (by omega) h) (List.range C.nt) (fun t h => List.mem_range.2 h.1) n3
  obtain ⟨N5, hN5⟩ := live_bnd (K.reach n4)
  obtain ⟨n5, hn5, hb5, h5⟩ := settle (S := fun m p => BF (ρ m) p) (b := n4)
    (fun m hm p h => K.bfA (by omega) h) (pairs N5 C.nf)
    (fun p h => mem_pairs (Classical.byContradiction fun hx => hN5 p.1 (by omega) h.1)
      (Classical.byContradiction fun hf => by
        have h0 := (K.scan n4).fnull p.1 p.2 (by omega)
        have hb := h.2; rw [h0] at hb; exact absurd hb (by simp [Ref.good]))) n4
  exact ⟨n5, by omega, fun m hm => ⟨h1 m (by omega), h2 m (by omega), h3 m (by omega),
    h4 m (by omega), h5 m (by omega), dsA m (by omega)⟩⟩

end MCtx

/-! ## After the measures settle -/

theorem first_change {P : Nat → Prop} {m k : Nat} (hm : P m) (hk : ¬ P k) (hmk : m ≤ k) :
    ∃ j, m ≤ j ∧ j < k ∧ P j ∧ ¬ P (j + 1) := by
  induction k with
  | zero => have : m = 0 := by omega
            subst this; exact absurd hm hk
  | succ k ih =>
    by_cases hP : P k
    · exact ⟨k, by
        by_cases h : m = k + 1
        · subst h; exact absurd hm hk
        · omega, by omega, hP, hk⟩
    · by_cases h : m = k + 1
      · subst h; exact absurd hm hk
      · obtain ⟨j, h1, h2, h3, h4⟩ := ih hP (by omega)
        exact ⟨j, h1, by omega, h3, h4⟩

/-- A state property whose loss is weakly fair is lost at some step. -/
theorem wf_leave {P : Nat → Prop} (hw : WFair P (fun k => ¬ P (k + 1))) {m : Nat} (h : P m) :
    ∃ j, m ≤ j ∧ P j ∧ ¬ P (j + 1) := by
  refine Classical.byContradiction fun hn => ?_
  have hall : ∀ k, m ≤ k → P k := by
    intro k hk
    induction k with
    | zero => have : m = 0 := by omega
              subst this; exact h
    | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; exact h
      · have hk' := ih (by omega)
        exact Classical.byContradiction fun hp => hn ⟨k, by omega, hk', hp⟩
  obtain ⟨k, hk, hp⟩ := hw ⟨m, hall⟩ m
  exact hp (hall (k + 1) (by omega))

/-- An enabling condition that holds from `T` on yields the effect after `T`. -/
theorem wf_ev {en tk : Nat → Prop} (hw : WFair en tk) {T : Nat} (h : ∀ m, T ≤ m → en m) :
    ∃ k, T ≤ k ∧ tk k := hw ⟨T, h⟩ T

/-- The conclusion of `MCtx.settled`. -/
def SetP (C : Cfg) (ρ : Nat → St) (T : Nat) : Prop := ∀ m, T ≤ m →
    (∀ t, UF C (ρ m) t → UF C (ρ (m + 1)) t) ∧ (∀ p, DS C (ρ m) p → DS C (ρ (m + 1)) p) ∧
    (∀ x, UM (ρ m) x → UM (ρ (m + 1)) x) ∧ (∀ t, SV C (ρ m) t → SV C (ρ (m + 1)) t) ∧
    (∀ p, BF (ρ m) p → BF (ρ (m + 1)) p) ∧ (∀ p, DS C (ρ (m + 1)) p → DS C (ρ m) p)

namespace MCtx

variable {ρ : Nat → St} {n : Nat} (K : MCtx C D ρ n)
include K

theorem live_keep {m : Nat} (hm : n ≤ m) {a : Nat} (h : (ρ m).live a) :
    ∀ k, m ≤ k → (ρ k).live a := by
  intro k hk
  induction k with
  | zero => have : m = 0 := by omega
            subst this; exact h
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact h
    · obtain ⟨_, hs⟩ := K.stp k
      exact tr_live K.f4 K.f5 hs (K.tr k (by omega)) (K.reach k) (ih (by omega))

theorem ep_le {m k : Nat} (hm : n ≤ m) (hk : m ≤ k) : (ρ k).ep = (ρ m).ep := by
  rw [K.ep_eq (by omega), K.ep_eq hm]

/-- Once the measures settle, a field of a live object that is not good never changes. -/
theorem bf_fixed {T : Nat} (_hT : n ≤ T) (hS : SetP C ρ T) {m : Nat} (hm : T ≤ m) {a f : Nat}
    {v : Ref} (hl : (ρ m).live a) (hv : (ρ m).fld a f = v) (hb : v.good (ρ m).ep = false)
    {k : Nat} (hk : m ≤ k) : (ρ k).fld a f = v := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := first_change (P := fun k => (ρ k).fld a f = v) hv hne hk
  obtain ⟨_, hs⟩ := K.stp j
  have hj4' : (ρ (j + 1)).fld a f ≠ (ρ j).fld a f := by rw [hj3]; exact hj4
  have hg := tr_fw K.f4 K.f5 hs (K.tr j (by omega)) (K.reach j) hj4'
  have hBF : BF (ρ j) (a, f) :=
    ⟨K.live_keep (by omega) hl j hj1, by rw [hj3, K.ep_le (by omega) hj1]; exact hb⟩
  have h2 := ((hS j (by omega)).2.2.2.2.1 _ hBF).2
  rw [K.ep_succ (by omega)] at h2
  rw [hg] at h2; exact absurd h2 (by simp)

end MCtx

namespace MCtx

variable {ρ : Nat → St} {n : Nat} (K : MCtx C D ρ n)
include K

/-- After the measures settle, no slot is beyond a frontier. -/
theorem ds_empty {T : Nat} (_hT : n ≤ T) (hS : SetP C ρ T) {m : Nat} (hm : T ≤ m) (p : Nat × Nat) :
    ¬ DS C (ρ m) p := by
  intro hp
  have hpT : DS C (ρ T) p := anti_from (S := fun k p => DS C (ρ k) p) (b := T)
    (fun k hk p h => (hS k hk).2.2.2.2.2 p h) (Nat.le_refl _) hm hp
  have hall : ∀ k, T ≤ k → DS C (ρ k) p := fun k hk =>
    keep_all (S := fun k p => DS C (ρ k) p) (fun k hk p h => (hS k hk).2.1 p h) hk hpT
  obtain ⟨k, hk, hnd⟩ := wf_ev (K.fair.frC p.1 p.2 hpT.1) (fun k hk => (hall k hk).2)
  exact hnd (hall (k + 1) (by omega)).2

/-- After the measures settle, every thread is flipped. -/
theorem uf_empty {T : Nat} (hT : n ≤ T) (hS : SetP C ρ T) {m : Nat} (hm : T ≤ m) (t : Nat) :
    ¬ UF C (ρ m) t := by
  intro ht
  have htT : UF C (ρ T) t := anti_from (S := fun k t => UF C (ρ k) t) (b := n)
    (fun k hk t h => K.ufA hk h) hT hm ht
  have hall : ∀ k, T ≤ k → UF C (ρ k) t := fun k hk =>
    keep_all (S := fun k t => UF C (ρ k) t) (fun k hk t h => (hS k hk).1 t h) hk htT
  have hen : ∀ k, T ≤ k → (ρ k).parked t ∧ (ρ k).seen t < (ρ k).ep ∧ ∀ i, ¬ (ρ k).deep t i := by
    intro k hk
    have hu := hall k hk
    refine ⟨Classical.byContradiction fun hp => ?_, hu.2, fun i hd => K.ds_empty hT hS hk (t, i) ⟨hu.1, hd⟩⟩
    have := ((K.inv k).ep.hs (.inl (K.tr k (by omega)))).1 t hu.1 hp
    have := hu.2; omega
  obtain ⟨k, hk, hse⟩ := wf_ev (K.fair.scP t htT.1) hen
  have := (hall (k + 1) (by omega)).2; omega

/-- After the measures settle, no context enters a slow path. -/
theorem no_enter_slow {T : Nat} (hT : n ≤ T) (hS : SetP C ρ T) {m : Nat} (hm : T ≤ m)
    {t : Nat} {h : Bool} (hns : ∀ a f j sr v, (ρ m).pc t h ≠ .slow a f j sr v)
    (a f j : Nat) (sr v : Ref) : (ρ (m + 1)).pc t h ≠ .slow a f j sr v := by
  intro hs
  obtain ⟨_, hst⟩ := K.stp m
  have hne : (ρ (m + 1)).pc t h ≠ (ρ m).pc t h := by
    rw [hs]; exact fun e => hns _ _ _ _ _ e.symm
  rcases tr_pc K.f4 K.f5 hst (K.tr m (by omega)) (K.reach m) hne with
    ⟨_, a', f', j', sr', v', hs', hfv, hfv', hbad, hlive⟩ | ⟨a', f', j', sr', v', hsl, _⟩ |
    ⟨a', f', j', sr', v', w', _, hidle, _⟩
  · rw [hs] at hs'
    injection hs' with e1 e2 e3 e4 e5
    subst e1 e2 e3 e4 e5
    -- the field keeps the value read, which is not good
    have hep := K.ep_succ (show n ≤ m by omega)
    have hl1 : (ρ (m + 1)).live a := K.live_keep (by omega) hlive (m + 1) (by omega)
    have hb1 : v.good (ρ (m + 1)).ep = false := by rw [hep]; exact hbad
    have hfix : ∀ k, m + 1 ≤ k → (ρ k).fld a f = v := fun k hk =>
      K.bf_fixed hT hS (m := m + 1) (by omega) hl1 hfv' hb1 hk
    -- the slow path is left, into the heal
    obtain ⟨x, e, o, rfl⟩ : ∃ x e o, v = .ptr x e o := by
      cases v with
      | null => exact absurd hbad (by simp [Ref.good])
      | ptr x e o => exact ⟨x, e, o, rfl⟩
    obtain ⟨j1, hj1, hp1, hq1⟩ := wf_leave (P := fun k => (ρ k).pc t h = .slow a f j sr (.ptr x e o))
      (K.fair.sl t h a f j sr x e o) hs
    obtain ⟨_, hst1⟩ := K.stp j1
    have hne1 : (ρ (j1 + 1)).pc t h ≠ (ρ j1).pc t h := by rw [hp1]; exact hq1
    rcases tr_pc K.f4 K.f5 hst1 (K.tr j1 (by omega)) (K.reach j1) hne1 with
      ⟨hi, _⟩ | ⟨a2, f2, j2, sr2, v2, hsl2, w, hh⟩ | ⟨_, _, _, _, _, _, hh, _⟩
    · rw [hp1] at hi; exact absurd hi (by simp)
    · rw [hp1] at hsl2
      injection hsl2 with e1 e2 e3 e4 e5
      subst e1 e2 e3 e4 e5
      -- the heal is left, and the field changes or was changed
      obtain ⟨j3, hj3, hp3, hq3⟩ :=
        wf_leave (P := fun k => (ρ k).pc t h = .heal a f j sr (.ptr x e o) w)
        (K.fair.hl t h a f j sr _ w) hh
      obtain ⟨_, hst3⟩ := K.stp j3
      have hne3 : (ρ (j3 + 1)).pc t h ≠ (ρ j3).pc t h := by rw [hp3]; exact hq3
      rcases tr_pc K.f4 K.f5 hst3 (K.tr j3 (by omega)) (K.reach j3) hne3 with
        ⟨hi, _⟩ | ⟨_, _, _, _, _, hsl3, _⟩ | ⟨a4, f4, j4, sr4, v4, w4, hh4, _, hcas⟩
      · rw [hp3] at hi; exact absurd hi (by simp)
      · rw [hp3] at hsl3; exact absurd hsl3 (by simp)
      · rw [hp3] at hh4
        injection hh4 with e1 e2 e3 e4 e5 e6
        subst e1 e2 e3 e4 e5 e6
        rcases hcas with hc | hc
        · exact hc (hfix j3 (by omega))
        · have h1 := hfix (j3 + 1) (by omega)
          rw [h1, K.ep_le (show n ≤ m + 1 by omega) (show m + 1 ≤ j3 by omega)] at hc
          rw [hb1] at hc; exact absurd hc (by simp)
    · rw [hp1] at hh; exact absurd hh (by simp)
  · exact hns _ _ _ _ _ hsl
  · rw [hs] at hidle; exact absurd hidle (by simp)

end MCtx

namespace MCtx

variable {ρ : Nat → St} {n : Nat} (K : MCtx C D ρ n)
include K

theorem ns_from {T : Nat} (hT : n ≤ T) (hS : SetP C ρ T) {t : Nat} {h : Bool} {m0 : Nat}
    (hm0 : T ≤ m0) (h0 : ∀ a f j sr v, (ρ m0).pc t h ≠ .slow a f j sr v) :
    ∀ m, m0 ≤ m → ∀ a f j sr v, (ρ m).pc t h ≠ .slow a f j sr v := by
  intro m hm
  induction m with
  | zero => have : m0 = 0 := by omega
            subst this; exact h0
  | succ m ih =>
    by_cases hmk : m0 = m + 1
    · subst hmk; exact h0
    · exact K.no_enter_slow hT hS (by omega) (ih (by omega))

/-- After the measures settle, each context eventually leaves the slow path for good. -/
theorem slow_end {T : Nat} (hT : n ≤ T) (hS : SetP C ρ T) (t : Nat) (h : Bool) :
    ∃ T', T ≤ T' ∧ ∀ m, T' ≤ m → ∀ a f j sr v, (ρ m).pc t h ≠ .slow a f j sr v := by
  by_cases h0 : ∃ a f j sr v, (ρ T).pc t h = .slow a f j sr v
  · obtain ⟨a, f, j, sr, v, hv⟩ := h0
    obtain ⟨x, e, o, rfl⟩ : ∃ x e o, v = .ptr x e o := by
      cases v with
      | null => exact absurd rfl ((K.scan T).vslow t h a f j sr _ hv)
      | ptr x e o => exact ⟨x, e, o, rfl⟩
    obtain ⟨j1, hj1, hp1, hq1⟩ := wf_leave (P := fun k => (ρ k).pc t h = .slow a f j sr (.ptr x e o))
      (K.fair.sl t h a f j sr x e o) hv
    obtain ⟨_, hst1⟩ := K.stp j1
    have hne1 : (ρ (j1 + 1)).pc t h ≠ (ρ j1).pc t h := by rw [hp1]; exact hq1
    refine ⟨j1 + 1, by omega, K.ns_from hT hS (by omega) ?_⟩
    rcases tr_pc K.f4 K.f5 hst1 (K.tr j1 (by omega)) (K.reach j1) hne1 with
      ⟨hi, _⟩ | ⟨_, _, _, _, _, _, w, hh⟩ | ⟨_, _, _, _, _, _, hh, _⟩
    · rw [hp1] at hi; exact absurd hi (by simp)
    · intro a f j sr v; rw [hh]; simp
    · rw [hp1] at hh; exact absurd hh (by simp)
  · exact ⟨T, Nat.le_refl _, K.ns_from hT hS (Nat.le_refl _)
      (fun a f j sr v hv => h0 ⟨a, f, j, sr, v, hv⟩)⟩

/-- After the measures settle, eventually no context is in a slow path. -/
theorem noslow_ev {T : Nat} (hT : n ≤ T) (hS : SetP C ρ T) :
    ∃ T6, T ≤ T6 ∧ ∀ m, T6 ≤ m → noSlow (ρ m) := by
  obtain ⟨T1, h1⟩ := ev_all (P := fun t m => ∀ h a f j sr v, (ρ m).pc t h ≠ .slow a f j sr v)
    C.nt (fun t _ => by
      obtain ⟨A, hA1, hA⟩ := K.slow_end hT hS t false
      obtain ⟨B, hB1, hB⟩ := K.slow_end hT hS t true
      refine ⟨max A B, fun m hm h => ?_⟩
      cases h
      · exact hA m (by omega)
      · exact hB m (by omega))
  refine ⟨max T T1, by omega, fun m hm t h a f j sr v hs => ?_⟩
  by_cases ht : t < C.nt
  · exact h1 m (by omega) t ht h a f j sr v hs
  · exact ht ((K.inv m).ep.pend t h (by rw [hs]; simp)).1

/-- After that, the push counters stay fixed. -/
theorem cnt_fixed {T : Nat} (hT : n ≤ T) (hS : SetP C ρ T) {T6 : Nat} (h6 : T ≤ T6)
    (hns : ∀ m, T6 ≤ m → noSlow (ρ m)) {m : Nat} (hm : T6 ≤ m) :
    (ρ (m + 1)).cnt = (ρ m).cnt ∧ (ρ (m + 1)).ccnt = (ρ m).ccnt := by
  refine Classical.byContradiction fun hn => ?_
  have hc : (∃ c, (ρ (m + 1)).cnt c ≠ (ρ m).cnt c) ∨ (ρ (m + 1)).ccnt ≠ (ρ m).ccnt := by
    refine Classical.byContradiction fun hc => hn ⟨funext fun c => ?_, ?_⟩
    · exact Classical.byContradiction fun h => hc (.inl ⟨c, h⟩)
    · exact Classical.byContradiction fun h => hc (.inr h)
  obtain ⟨_, hst⟩ := K.stp m
  have hSm := hS m (by omega)
  rcases tr_push K.f4 K.f5 K.fs hst (K.tr m (by omega)) (K.reach m) hc with
    ⟨t, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨x, h1, h2⟩ | ⟨t, h1, h2⟩ | ⟨t, h, a, f, j, sr, v, h1, _⟩
  · exact h2 (hSm.1 t h1)
  · exact h2 (hSm.2.1 p h1)
  · exact h2 (hSm.2.2.1 x h1)
  · exact h2 (hSm.2.2.2.1 t h1)
  · exact hns m hm t h a f j sr v h1

theorem cnt_keep {T : Nat} (hT : n ≤ T) (hS : SetP C ρ T) {T6 : Nat} (h6 : T ≤ T6)
    (hns : ∀ m, T6 ≤ m → noSlow (ρ m)) {m : Nat} (hm : T6 ≤ m) :
    (ρ m).cnt = (ρ T6).cnt ∧ (ρ m).ccnt = (ρ T6).ccnt := by
  induction m with
  | zero => have : T6 = 0 := by omega
            subst this; exact ⟨rfl, rfl⟩
  | succ m ih =>
    by_cases hk : T6 = m + 1
    · subst hk; exact ⟨rfl, rfl⟩
    · obtain ⟨a, b⟩ := K.cnt_fixed hT hS h6 hns (m := m) (by omega)
      obtain ⟨c, d⟩ := ih (by omega)
      exact ⟨a.trans c, b.trans d⟩

end MCtx

theorem trSt_q_off {s : St} {x : Nat} (h : (trSt s x).ccnt = s.ccnt) : ¬ (trSt s x).q x := by
  simp only [trSt] at h ⊢
  by_cases hm : s.mark x
  · rw [if_pos hm]; simp [upd]
  · rw [if_neg hm] at h ⊢
    rintro (⟨hx, _⟩ | ⟨_, a, e, o, ⟨f, hb, _⟩, _⟩)
    · exact hx rfl
    · dsimp only at h; rw [if_pos ⟨f, hb⟩] at h; omega

theorem rstage_le {s : St} (h : Reach C D s) : s.rstage ≤ 2 := by
  induction h with
  | init => simp [Binman.init]
  | step _ hst ih =>
    cases hst <;> (try simp_all [ldSt, slSt, hlSt, alSt, trSt, pkPSt, wkSt, spSt, exSt, scC,
      healToBuf, healToQ, chSt]) <;> (try split) <;> (try simp_all) <;> (try exact ih)

namespace MCtx

variable {ρ : Nat → St} {n : Nat} (K : MCtx C D ρ n)
include K

/-- After the counters stop, every context eventually stays idle. -/
theorem idle_ev {T6 : Nat} (h6 : n ≤ T6) (hns : ∀ m, T6 ≤ m → noSlow (ρ m)) (t : Nat) (h : Bool) :
    ∃ T', T6 ≤ T' ∧ ∀ m, T' ≤ m → (ρ m).pc t h = .idle := by
  have keep : ∀ m0, T6 ≤ m0 → (ρ m0).pc t h = .idle → ∀ m, m0 ≤ m → (ρ m).pc t h = .idle := by
    intro m0 hm0 h0 m hm
    induction m with
    | zero => have : m0 = 0 := by omega
              subst this; exact h0
    | succ m ih =>
      by_cases hk : m0 = m + 1
      · subst hk; exact h0
      · have hi := ih (by omega)
        refine Classical.byContradiction fun hne => ?_
        obtain ⟨_, hst⟩ := K.stp m
        have hne' : (ρ (m + 1)).pc t h ≠ (ρ m).pc t h := by rw [hi]; exact hne
        rcases tr_pc K.f4 K.f5 hst (K.tr m (by omega)) (K.reach m) hne' with
          ⟨_, a, f, j, sr, v, hs, _⟩ | ⟨_, _, _, _, _, hsl, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩
        · exact hns (m + 1) (by omega) t h a f j sr v hs
        · rw [hi] at hsl; exact absurd hsl (by simp)
        · rw [hi] at hh; exact absurd hh (by simp)
  cases hp : (ρ T6).pc t h with
  | idle => exact ⟨T6, Nat.le_refl _, keep T6 (Nat.le_refl _) hp⟩
  | slow a f j sr v => exact absurd hp (hns T6 (Nat.le_refl _) t h a f j sr v)
  | heal a f j sr v w =>
    obtain ⟨j1, hj1, hp1, hq1⟩ := wf_leave (P := fun k => (ρ k).pc t h = .heal a f j sr v w)
      (K.fair.hl t h a f j sr v w) hp
    obtain ⟨_, hst⟩ := K.stp j1
    have hne : (ρ (j1 + 1)).pc t h ≠ (ρ j1).pc t h := by rw [hp1]; exact hq1
    rcases tr_pc K.f4 K.f5 hst (K.tr j1 (by omega)) (K.reach j1) hne with
      ⟨hi, _⟩ | ⟨_, _, _, _, _, hsl, _⟩ | ⟨_, _, _, _, _, _, _, hid, _⟩
    · rw [hp1] at hi; exact absurd hi (by simp)
    · rw [hp1] at hsl; exact absurd hsl (by simp)
    · exact ⟨j1 + 1, by omega, keep (j1 + 1) (by omega) hid⟩

/-- After the counters stop, every mark buffer is eventually empty for good. -/
theorem buf_ev {T6 : Nat} (h6 : n ≤ T6)
    (hc : ∀ m, T6 ≤ m → (ρ (m + 1)).cnt = (ρ m).cnt ∧ (ρ (m + 1)).ccnt = (ρ m).ccnt) :
    ∃ T8, T6 ≤ T8 ∧ ∀ m, T8 ≤ m → ∀ c x, c < C.nc → ¬ (ρ m).buf c x := by
  have keep : ∀ m, T6 ≤ m → ∀ c x, ¬ (ρ m).buf c x → ¬ (ρ (m + 1)).buf c x := by
    intro m hm c x hn hb
    obtain ⟨_, hst⟩ := K.stp m
    exact tr_buf K.f5 hst (K.tr m (by omega)) hb hn (by rw [(hc m hm).1])
  obtain ⟨T1, h1⟩ := ev_all (P := fun c m => ∀ x, ¬ (ρ m).buf c x) C.nc (fun c hcn => by
    obtain ⟨k, hk, he⟩ := wf_ev (K.fair.fl c hcn) (T := T6) (fun _ _ => trivial)
    exact ⟨k + 1, fun m hm x => keep_all (S := fun m x => ¬ (ρ m).buf c x)
      (fun m hm' x h => keep m (by omega) c x h) hm (he x)⟩)
  exact ⟨max T6 T1, by omega, fun m hm c x hcn => h1 m (by omega) c hcn x⟩

/-- After that, the queue is eventually empty for good. -/
theorem q_ev {T8 : Nat} (h8 : n ≤ T8)
    (hc : ∀ m, T8 ≤ m → (ρ (m + 1)).cnt = (ρ m).cnt ∧ (ρ (m + 1)).ccnt = (ρ m).ccnt)
    (hb : ∀ m, T8 ≤ m → ∀ c x, c < C.nc → ¬ (ρ m).buf c x) :
    ∃ T9, T8 ≤ T9 ∧ ∀ m, T9 ≤ m → ∀ x, ¬ (ρ m).q x := by
  have keep : ∀ m, T8 ≤ m → ∀ x, ¬ (ρ m).q x → ¬ (ρ (m + 1)).q x := by
    intro m hm x hn hq
    obtain ⟨_, hst⟩ := K.stp m
    rcases tr_q K.f5 hst (K.tr m (by omega)) hq hn with ⟨c, hcn, hbc⟩ | hcc
    · exact hb m hm c x hcn hbc
    · exact hcc (hc m hm).2
  have anti : ∀ m, T8 ≤ m → ∀ x, (ρ (m + 1)).q x → (ρ m).q x := fun m hm x h =>
    Classical.byContradiction fun hn => keep m hm x hn h
  obtain ⟨N, hN⟩ := live_bnd (K.reach T8)
  obtain ⟨T1, h1⟩ := ev_all (P := fun x m => ¬ (ρ m).q x) N (fun x _ => by
    by_cases hx : ∃ k, T8 ≤ k ∧ ¬ (ρ k).q x
    · obtain ⟨k, hk, hq⟩ := hx
      exact ⟨k, fun m hm => keep_all (S := fun m x => ¬ (ρ m).q x)
        (fun m hm' x h => keep m (by omega) x h) hm hq⟩
    · have hall : ∀ k, T8 ≤ k → (ρ k).q x := fun k hk =>
        Classical.byContradiction fun h => hx ⟨k, hk, h⟩
      obtain ⟨k, hk, he⟩ := wf_ev (K.fair.tr x) (T := T8) (fun k hk =>
        ⟨K.tr k (by omega), hall k hk, sc_none K.fs (K.reach k)⟩)
      have hq := hall (k + 1) (by omega)
      rw [he] at hq
      have hcc := (hc k hk).2; rw [he] at hcc
      exact absurd hq (trSt_q_off hcc))
  refine ⟨max T8 T1, by omega, fun m hm x hq => ?_⟩
  by_cases hx : x < N
  · exact h1 m (by omega) x hx hq
  · have hqT := anti_from (S := fun m x => (ρ m).q x) (b := T8) anti (Nat.le_refl _) (by omega) hq
    exact hN x (by omega) ((K.inv T8).r.live x (Rch.ofEntry (.inl hqT)))

end MCtx

/-! ## The final round ends once nothing is pushed -/

namespace MCtx

variable {ρ : Nat → St} {n : Nat} (K : MCtx C D ρ n)
include K

/-- Once nothing is pushed, no context is busy, and nothing is grey, flipped or beyond a
frontier, the final round ends: a contradiction with tracing forever. -/
theorem rounds_false {T : Nat} (hT : n ≤ T)
    (Hc : ∀ m, T ≤ m → (ρ (m + 1)).cnt = (ρ m).cnt ∧ (ρ (m + 1)).ccnt = (ρ m).ccnt)
    (Hi : ∀ m, T ≤ m → ∀ t h, t < C.nt → (ρ m).pc t h = .idle)
    (Hb : ∀ m, T ≤ m → ∀ c x, c < C.nc → ¬ (ρ m).buf c x)
    (Hq : ∀ m, T ≤ m → ∀ x, ¬ (ρ m).q x)
    (Hu : ∀ m, T ≤ m → ∀ t, ¬ UF C (ρ m) t)
    (Hd : ∀ m, T ≤ m → ∀ p, ¬ DS C (ρ m) p) : False := by
  have rd : ∀ m, T ≤ m → ∀ t, t < C.nt → (ρ m).seen t = (ρ m).ep ∧ ∀ i, ¬ (ρ m).deep t i :=
    fun m hm t ht => ⟨by
      have h1 := (K.inv m).ep.seen_le t
      have h2 := Hu m hm t
      exact Classical.byContradiction fun h => h2 ⟨ht, by omega⟩,
      fun i hd => Hd m hm (t, i) ⟨ht, hd⟩⟩
  have scn : ∀ m, (ρ m).sc = none := fun m => sc_none K.fs (K.reach m)
  have rnd := fun m (hm : T ≤ m) => let ⟨_, hs⟩ := K.stp m; tr_round K.f5 hs (K.tr m (by omega))
  have ab : ∀ m, T ≤ m → (ρ m).rstage ≠ 0 → (ρ (m + 1)).rstage = 0 → RFail C (ρ m) := by
    intro m hm h0 h1
    rcases K.ab m h0 h1 with h | h
    · rw [K.tr (m + 1) (by omega)] at h; exact absurd h (by simp)
    · exact h
  -- the round's start values equal the counters, once a round has started after `T`
  let G := fun m => (ρ m).rstage ≠ 0 → (ρ m).r0 = (ρ m).cnt ∧ (ρ m).rc0 = (ρ m).ccnt
  have gstep : ∀ m, T ≤ m → G m → G (m + 1) := by
    intro m hm hg h1
    rw [(Hc m hm).1, (Hc m hm).2]
    by_cases h0 : (ρ m).rstage = 0
    · rcases (rnd m hm).1 (by rw [h0]; exact h1) with ⟨_, _, hr, hc⟩ | ⟨h, _⟩ | h
      · exact ⟨hr, hc⟩
      · rw [h0] at h; exact absurd h (by simp)
      · exact absurd h h1
    · obtain ⟨a, b, _, _⟩ := (rnd m hm).2 h0
      rw [a, b]; exact hg h0
  have gall : ∀ m0, T ≤ m0 → G m0 → ∀ m, m0 ≤ m → G m := fun m0 hm0 hg m hm =>
    keep_all (S := fun m (_ : Unit) => G m) (fun m hm' _ h => gstep m (by omega) h) hm (x := ()) hg
  -- the wave completes at stage 2
  have racks : ∀ m, T ≤ m → (∀ k, m ≤ k → (ρ k).rstage = 2) →
      ∃ m', m ≤ m' ∧ ∀ k, m' ≤ k → ∀ t, t < C.nt → (ρ k).rack t := by
    intro m hm h2
    obtain ⟨T1, h1⟩ := ev_all (P := fun t k => (ρ k).rack t) C.nt (fun t ht => by
      obtain ⟨k, hk, hr⟩ := wf_ev (K.fair.rA5 t ht) (T := m)
        (fun k hk => ⟨h2 k hk, .inr ⟨Hi k (by omega) t false ht, Hi k (by omega) t true ht⟩⟩)
      exact ⟨k + 1, fun k' hk' => keep_all (S := fun k (_ : Unit) => (ρ k).rack t)
        (fun j hj _ h => ((rnd j (by omega)).2 (by rw [h2 j (by omega)]; simp)).2.2.2 t h) hk'
        (x := ()) hr⟩)
    exact ⟨max m T1, by omega, fun k hk t ht => h1 k (by omega) t ht⟩
  -- stage 2 with the start values equal to the counters: the round ends
  have st2 : ∀ m, T ≤ m → (ρ m).rstage = 2 → G m → False := by
    intro m hm h2 hg
    have stay : ∀ k, m ≤ k → (ρ k).rstage = 2 := by
      intro k hk
      induction k with
      | zero => have : m = 0 := by omega
                subst this; exact h2
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact h2
        · have h2k := ih (by omega)
          refine Classical.byContradiction fun hne => ?_
          rcases (rnd k (by omega)).1 (by rw [h2k]; exact hne) with
            ⟨h, _⟩ | ⟨h, _⟩ | h
          · rw [h2k] at h; exact absurd h (by simp)
          · rw [h2k] at h; exact absurd h (by simp)
          · have hf := ab k (by omega) (by rw [h2k]; simp) h
            obtain ⟨a, b⟩ := gall m hm hg k (by omega) (by rw [h2k]; simp)
            exact hf.2.2 ⟨fun c _ => by rw [a], b.symm, scn k⟩
    obtain ⟨m', hm', hr⟩ := racks m hm stay
    obtain ⟨k, hk, he⟩ := wf_ev K.fair.rE5 (T := m') (fun k hk => by
      obtain ⟨a, b⟩ := gall m hm hg k (by omega) (by rw [stay k (by omega)]; simp)
      exact ⟨K.f5, stay k (by omega), hr k hk, fun c _ => by rw [a], b.symm, scn k⟩)
    rw [K.tr (k + 1) (by omega)] at he; exact absurd he (by simp)
  -- stage 2 in general: the round is left
  have st2' : ∀ m, T ≤ m → (ρ m).rstage = 2 → ∃ k, m ≤ k ∧ (ρ k).rstage = 0 := by
    intro m hm h2
    refine Classical.byContradiction fun hn => ?_
    have stay : ∀ k, m ≤ k → (ρ k).rstage = 2 := by
      intro k hk
      induction k with
      | zero => have : m = 0 := by omega
                subst this; exact h2
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact h2
        · have h2k := ih (by omega)
          refine Classical.byContradiction fun hne => ?_
          rcases (rnd k (by omega)).1 (by rw [h2k]; exact hne) with
            ⟨h, _⟩ | ⟨h, _⟩ | h
          · rw [h2k] at h; exact absurd h (by simp)
          · rw [h2k] at h; exact absurd h (by simp)
          · exact hn ⟨k + 1, by omega, h⟩
    obtain ⟨m', hm', hr⟩ := racks m hm stay
    have fix : ∀ k, m' ≤ k → (ρ k).r0 = (ρ m').r0 ∧ (ρ k).rc0 = (ρ m').rc0 ∧
        (ρ k).cnt = (ρ m').cnt ∧ (ρ k).ccnt = (ρ m').ccnt := by
      intro k hk
      induction k with
      | zero => have : m' = 0 := by omega
                subst this; exact ⟨rfl, rfl, rfl, rfl⟩
      | succ k ih =>
        by_cases hmk : m' = k + 1
        · subst hmk; exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨a, b, c, d⟩ := ih (by omega)
          obtain ⟨a', b', _, _⟩ := (rnd k (by omega)).2 (by rw [stay k (by omega)]; simp)
          exact ⟨a'.trans a, b'.trans b, ((Hc k (by omega)).1).trans c, ((Hc k (by omega)).2).trans d⟩
    by_cases he : (∀ c, c < C.nc → (ρ m').cnt c = (ρ m').r0 c) ∧ (ρ m').ccnt = (ρ m').rc0
    · obtain ⟨k, hk, hend⟩ := wf_ev K.fair.rE5 (T := m') (fun k hk => by
        obtain ⟨a, b, c, d⟩ := fix k hk
        exact ⟨K.f5, stay k (by omega), hr k hk, fun c' hc' => by rw [a, c]; exact he.1 c' hc',
          by rw [b, d]; exact he.2, scn k⟩)
      rw [K.tr (k + 1) (by omega)] at hend; exact absurd hend (by simp)
    · obtain ⟨k, hk, h0⟩ := wf_ev K.fair.rX (T := m') (fun k hk => by
        obtain ⟨a, b, c, d⟩ := fix k hk
        refine ⟨stay k (by omega), hr k hk, fun ⟨h1, h2, _⟩ => he ⟨fun c' hc' => ?_, ?_⟩⟩
        · have := h1 c' hc'; rw [a, c] at this; exact this
        · rw [b, d] at h2; exact h2)
      rw [stay (k + 1) (by omega)] at h0; exact absurd h0 (by simp)
  -- stage 1: the round moves on
  have st1 : ∀ m, T ≤ m → (ρ m).rstage = 1 → ∃ k, m ≤ k ∧ (ρ k).rstage = 1 ∧ (ρ (k + 1)).rstage ≠ 1 := by
    intro m hm h1
    refine Classical.byContradiction fun hn => ?_
    have stay : ∀ k, m ≤ k → (ρ k).rstage = 1 := by
      intro k hk
      induction k with
      | zero => have : m = 0 := by omega
                subst this; exact h1
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact h1
        · have h1k := ih (by omega)
          exact Classical.byContradiction fun hne => hn ⟨k, by omega, h1k, hne⟩
    obtain ⟨T1, hb1⟩ := ev_all (P := fun c k => (ρ k).rbuf c) C.nc (fun c hc => by
      obtain ⟨k, hk, hr⟩ := wf_ev (K.fair.rB5 c hc) (T := m)
        (fun k hk => ⟨stay k hk, fun x => Hb k (by omega) c x hc⟩)
      exact ⟨k + 1, fun k' hk' => keep_all (S := fun k (_ : Unit) => (ρ k).rbuf c)
        (fun j hj _ h => ((rnd j (by omega)).2 (by rw [stay j (by omega)]; simp)).2.2.1 c h) hk'
        (x := ()) hr⟩)
    obtain ⟨k, hk, h2⟩ := wf_ev K.fair.rQ5 (T := max m T1) (fun k hk =>
      ⟨stay k (by omega), fun c hc => hb1 k (by omega) c hc, Hq k (by omega),
        fun t ht => rd k (by omega) t ht⟩)
    rw [stay (k + 1) (by omega)] at h2; exact absurd h2 (by simp)
  -- stage 0: a round starts
  have st0 : ∀ m, T ≤ m → (ρ m).rstage = 0 → ∃ k, m ≤ k ∧ (ρ k).rstage = 0 ∧ (ρ (k + 1)).rstage ≠ 0 := by
    intro m hm h0
    refine Classical.byContradiction fun hn => ?_
    have stay : ∀ k, m ≤ k → (ρ k).rstage = 0 := by
      intro k hk
      induction k with
      | zero => have : m = 0 := by omega
                subst this; exact h0
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact h0
        · have h0k := ih (by omega)
          exact Classical.byContradiction fun hne => hn ⟨k, by omega, h0k, hne⟩
    obtain ⟨k, hk, h1⟩ := wf_ev K.fair.rS (T := m) (fun k hk => ⟨K.tr k (by omega), stay k hk⟩)
    rw [stay (k + 1) (by omega)] at h1; exact absurd h1 (by simp)
  -- from stage 1 after a fresh start: stage 2 with matching start values
  have from1 : ∀ m, T ≤ m → (ρ m).rstage = 1 → G m → False := by
    intro m hm h1 hg
    obtain ⟨j, hj, hj1, hj2⟩ := st1 m hm h1
    rcases (rnd j (by omega)).1 (by rw [hj1]; exact hj2) with ⟨h, _⟩ | ⟨_, h⟩ | h
    · rw [hj1] at h; exact absurd h (by simp)
    · exact st2 (j + 1) (by omega) h (gall m hm hg (j + 1) (by omega))
    · have hf := ab j (by omega) (by rw [hj1]; simp) h
      have := hf.1; rw [hj1] at this; exact absurd this (by simp)
  -- a fresh round from stage 0
  have from0 : ∀ m, T ≤ m → (ρ m).rstage = 0 → False := by
    intro m hm h0
    obtain ⟨k, hk, hk0, hk1⟩ := st0 m hm h0
    rcases (rnd k (by omega)).1 (by rw [hk0]; exact hk1) with ⟨_, h1, hr, hc⟩ | ⟨h, _⟩ | h
    · refine from1 (k + 1) (by omega) h1 (fun _ => ?_)
      rw [hr, hc, (Hc k (by omega)).1, (Hc k (by omega)).2]; exact ⟨rfl, rfl⟩
    · rw [hk0] at h; exact absurd h (by simp)
    · exact hk1 h
  have hle := rstage_le (K.reach T)
  by_cases h0 : (ρ T).rstage = 0
  · exact from0 T (Nat.le_refl _) h0
  by_cases h2 : (ρ T).rstage = 2
  · obtain ⟨k, hk, hk0⟩ := st2' T (Nat.le_refl _) h2
    exact from0 k hk hk0
  have h1 : (ρ T).rstage = 1 := by omega
  obtain ⟨j, hj, hj1, hj2⟩ := st1 T (Nat.le_refl _) h1
  rcases (rnd j (by omega)).1 (by rw [hj1]; exact hj2) with ⟨h, _⟩ | ⟨_, h⟩ | h
  · rw [hj1] at h; exact absurd h (by simp)
  · obtain ⟨k, hk, hk0⟩ := st2' (j + 1) (by omega) h
    exact from0 k (by omega) hk0
  · exact from0 (j + 1) (by omega) h

end MCtx

/-! ## Marking ends -/

/-- **Marking ends.** In an infinite run from a reachable state that is weakly fair, on effects,
to the collector's steps and to the steps finishing an operation in flight (`MFair`), in which
the collector abandons a round only after it has failed (`Abandon`, P22) and every frontier is
finite (`DFin`, A14), tracing reaches the end of marking. -/
theorem mark_ends (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = false) {ρ : Nat → St}
    (hr : Run C D ρ) (F : MFair C D ρ) (hA : Abandon C ρ) (hD : DFin ρ) {n : Nat}
    (h : (ρ n).cp = .trace) : ∃ m, n ≤ m ∧ (ρ m).cp = .ended := by
  refine Classical.byContradiction fun hn => ?_
  have htr : ∀ m, n ≤ m → (ρ m).cp = .trace := by
    intro m hm
    induction m with
    | zero => have : n = 0 := by omega
              subst this; exact h
    | succ m ih =>
      by_cases hk : n = m + 1
      · subst hk; exact h
      · obtain ⟨_, hs⟩ := hr.2 m
        rcases (tr_cp hs (ih (by omega))).1 with h' | h'
        · exact h'
        · exact absurd ⟨m + 1, by omega, h'⟩ hn
  have K : MCtx C D ρ n := ⟨hf4, hf5, hfs, hr, F, hA, hD, htr⟩
  obtain ⟨T, hT, hS⟩ := K.settled
  obtain ⟨T6, h6, hns⟩ := K.noslow_ev hT hS
  have hc := fun m (hm : T6 ≤ m) => K.cnt_fixed hT hS h6 hns hm
  obtain ⟨T7, h7⟩ := ev_all (P := fun t m => ∀ h, (ρ m).pc t h = .idle) C.nt (fun t _ => by
    obtain ⟨A, hA1, hA⟩ := K.idle_ev (T6 := T6) (by omega) hns t false
    obtain ⟨B, hB1, hB⟩ := K.idle_ev (T6 := T6) (by omega) hns t true
    refine ⟨max A B, fun m hm h => ?_⟩
    cases h
    · exact hA m (by omega)
    · exact hB m (by omega))
  obtain ⟨T8, h8, hb⟩ := K.buf_ev (T6 := T6) (by omega) hc
  obtain ⟨T9, h9, hq⟩ := K.q_ev (T8 := T8) (by omega) (fun m hm => hc m (by omega)) hb
  exact K.rounds_false (T := max T7 T9) (by omega) (fun m hm => hc m (by omega))
    (fun m hm t h ht => h7 m (by omega) t ht h) (fun m hm => hb m (by omega))
    (fun m hm => hq m (by omega)) (fun m hm => K.uf_empty hT hS (by omega))
    (fun m hm => K.ds_empty hT hS (by omega))

end Binman
