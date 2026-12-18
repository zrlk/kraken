import Binman.ProgressMW

/-! # Progress with several tracing workers: the measures settle, the counters stop

As in `Binman/Progress.lean`, on the base state of a run of the system with workers. -/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design} {nw : Nat}

/-- The conclusion of `MWCtx.settled`. -/
def SetPMW (C : Cfg) (ρ : Nat → SW) (T : Nat) : Prop := SetP C (fun m => (ρ m).s) T

namespace MWCtx

variable {ρ : Nat → SW} {n : Nat} (K : MWCtx C D nw ρ n)
include K

theorem umA {m : Nat} (hm : n ≤ m) {x : Nat} (h : UM (ρ (m + 1)).s x) : UM (ρ m).s x :=
  ⟨Classical.byContradiction fun hn => h.2 (K.newliveS hm hn h.1).1,
    fun hm' => h.2 (K.markS hm hm')⟩

theorem bfA {m : Nat} (hm : n ≤ m) {p : Nat × Nat} (h : BF (ρ (m + 1)).s p) : BF (ρ m).s p := by
  have hep := K.ep_succ hm
  obtain ⟨hl, hb⟩ := h
  rw [hep] at hb
  have hlm : (ρ m).s.live p.1 := Classical.byContradiction fun hn => by
    have := (K.newliveS hm hn hl).2 p.2
    rw [this] at hb; exact absurd hb (by simp [Ref.good])
  have heq : (ρ (m + 1)).s.fld p.1 p.2 = (ρ m).s.fld p.1 p.2 := Classical.byContradiction fun hne => by
    have := K.fwS hm hne; rw [this] at hb; exact absurd hb (by simp)
  exact ⟨hlm, by rw [← heq]; exact hb⟩

theorem svA {m : Nat} (hm : n ≤ m) {t : Nat} (h : SV C (ρ (m + 1)).s t) : SV C (ρ m).s t := by
  have hep := K.ep_succ hm
  obtain ⟨ht, hsv, i, hb⟩ := h
  rw [hep] at hb
  have hsvm : (ρ m).s.sv t := Classical.byContradiction fun hn => by
    have := K.svS hm hsv hn i; rw [this] at hb; exact absurd hb (by simp)
  have heq : (ρ (m + 1)).s.fld (C.tid t) i = (ρ m).s.fld (C.tid t) i := Classical.byContradiction fun hne => by
    have := K.fwS hm hne; rw [this] at hb; exact absurd hb (by simp)
  exact ⟨ht, hsvm, i, by rw [← heq]; exact hb⟩

/-- From some point on no measure loses an element. -/
theorem settled : ∃ T, n ≤ T ∧ SetPMW C ρ T := by
  obtain ⟨n1, hn1, -, h1⟩ := settle (S := fun m t => UF C (ρ m).s t) (b := n)
    (fun m hm t h => K.ufS hm h) (List.range C.nt) (fun t h => List.mem_range.2 h.1) n
  have dsA : ∀ m, n1 ≤ m → ∀ p, DS C (ρ (m + 1)).s p → DS C (ρ m).s p := by
    intro m hm p h
    refine ⟨h.1, Classical.byContradiction fun hn => ?_⟩
    obtain ⟨hlt, heq⟩ := K.deepS (by omega) h.2 hn
    have h2 := (h1 m hm p.1 ⟨h.1, hlt⟩).2
    rw [K.ep_succ (by omega), heq] at h2; omega
  obtain ⟨Kd, hKd⟩ := fin_bound (fun t i => (ρ n1).s.deep t i) (K.dfin n1) C.nt
  obtain ⟨n2, hn2, hb2, h2⟩ := settle (S := fun m p => DS C (ρ m).s p) (b := n1) dsA (pairs C.nt Kd)
    (fun p h => mem_pairs h.1 (Classical.byContradiction fun hk => hKd p.1 h.1 p.2 (by omega) h.2))
    n1
  obtain ⟨N, hN⟩ := liveMH_bnd K.f4 K.f5 K.fs (K.reach n2)
  obtain ⟨n3, hn3, hb3, h3⟩ := settle (S := fun m x => UM (ρ m).s x) (b := n2)
    (fun m hm x h => K.umA (by omega) h) (List.range N)
    (fun x h => List.mem_range.2 (Classical.byContradiction fun hx => hN x (by omega) h.1)) n2
  obtain ⟨n4, hn4, hb4, h4⟩ := settle (S := fun m t => SV C (ρ m).s t) (b := n3)
    (fun m hm t h => K.svA (by omega) h) (List.range C.nt) (fun t h => List.mem_range.2 h.1) n3
  obtain ⟨N5, hN5⟩ := liveMH_bnd K.f4 K.f5 K.fs (K.reach n4)
  obtain ⟨n5, hn5, hb5, h5⟩ := settle (S := fun m p => BF (ρ m).s p) (b := n4)
    (fun m hm p h => K.bfA (by omega) h) (pairs N5 C.nf)
    (fun p h => mem_pairs (Classical.byContradiction fun hx => hN5 p.1 (by omega) h.1)
      (Classical.byContradiction fun hf => by
        have h0 := (K.scan n4).fnull p.1 p.2 (by omega)
        have hb := h.2; rw [h0] at hb; exact absurd hb (by simp [Ref.good]))) n4
  exact ⟨n5, by omega, fun m hm => ⟨h1 m (by omega), h2 m (by omega), h3 m (by omega),
    h4 m (by omega), h5 m (by omega), dsA m (by omega)⟩⟩

theorem live_keep {m : Nat} (hm : n ≤ m) {a : Nat} (h : (ρ m).s.live a) :
    ∀ k, m ≤ k → (ρ k).s.live a := by
  intro k hk
  induction k with
  | zero => have : m = 0 := by omega
            subst this; exact h
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact h
    · exact K.liveS (by omega) (ih (by omega))

theorem ep_le {m k : Nat} (hm : n ≤ m) (hk : m ≤ k) : (ρ k).s.ep = (ρ m).s.ep := by
  rw [K.ep_eq (by omega), K.ep_eq hm]

theorem bf_fixed {T : Nat} (_hT : n ≤ T) (hS : SetPMW C ρ T) {m : Nat} (hm : T ≤ m) {a f : Nat}
    {v : Ref} (hl : (ρ m).s.live a) (hv : (ρ m).s.fld a f = v) (hb : v.good (ρ m).s.ep = false)
    {k : Nat} (hk : m ≤ k) : (ρ k).s.fld a f = v := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := first_change (P := fun k => (ρ k).s.fld a f = v) hv hne hk
  have hj4' : (ρ (j + 1)).s.fld a f ≠ (ρ j).s.fld a f := by rw [hj3]; exact hj4
  have hg := K.fwS (by omega) hj4'
  have hBF : BF (ρ j).s (a, f) :=
    ⟨K.live_keep (by omega) hl j hj1, by rw [hj3, K.ep_le (by omega) hj1]; exact hb⟩
  have h2 := ((hS j (by omega)).2.2.2.2.1 _ hBF).2
  rw [K.ep_succ (by omega)] at h2
  rw [hg] at h2; exact absurd h2 (by simp)

theorem ds_empty {T : Nat} (_hT : n ≤ T) (hS : SetPMW C ρ T) {m : Nat} (hm : T ≤ m) (p : Nat × Nat) :
    ¬ DS C (ρ m).s p := by
  intro hp
  have hpT : DS C (ρ T).s p := anti_from (S := fun k p => DS C (ρ k).s p) (b := T)
    (fun k hk p h => (hS k hk).2.2.2.2.2 p h) (Nat.le_refl _) hm hp
  have hall : ∀ k, T ≤ k → DS C (ρ k).s p := fun k hk =>
    keep_all (S := fun k p => DS C (ρ k).s p) (fun k hk p h => (hS k hk).2.1 p h) hk hpT
  obtain ⟨k, hk, hnd⟩ := wf_ev (K.fair.frC p.1 p.2 hpT.1) (fun k hk => (hall k hk).2)
  exact hnd (hall (k + 1) (by omega)).2

theorem uf_empty {T : Nat} (hT : n ≤ T) (hS : SetPMW C ρ T) {m : Nat} (hm : T ≤ m) (t : Nat) :
    ¬ UF C (ρ m).s t := by
  intro ht
  have htT : UF C (ρ T).s t := anti_from (S := fun k t => UF C (ρ k).s t) (b := n)
    (fun k hk t h => K.ufS hk h) hT hm ht
  have hall : ∀ k, T ≤ k → UF C (ρ k).s t := fun k hk =>
    keep_all (S := fun k t => UF C (ρ k).s t) (fun k hk t h => (hS k hk).1 t h) hk htT
  have hen : ∀ k, T ≤ k → (ρ k).s.parked t ∧ (ρ k).s.seen t < (ρ k).s.ep ∧ ∀ i, ¬ (ρ k).s.deep t i := by
    intro k hk
    have hu := hall k hk
    refine ⟨Classical.byContradiction fun hp => ?_, hu.2, fun i hd => K.ds_empty hT hS hk (t, i) ⟨hu.1, hd⟩⟩
    have := ((K.inv k).ep.hs (.inl (K.tr k (by omega)))).1 t hu.1 hp
    have := hu.2; omega
  obtain ⟨k, hk, hse⟩ := wf_ev (K.fair.scP t htT.1) hen
  have := (hall (k + 1) (by omega)).2; omega

theorem no_enter_slow {T : Nat} (hT : n ≤ T) (hS : SetPMW C ρ T) {m : Nat} (hm : T ≤ m)
    {t : Nat} {h : Bool} (hns : ∀ a f j sr v, (ρ m).s.pc t h ≠ .slow a f j sr v)
    (a f j : Nat) (sr v : Ref) : (ρ (m + 1)).s.pc t h ≠ .slow a f j sr v := by
  intro hs
  have hne : (ρ (m + 1)).s.pc t h ≠ (ρ m).s.pc t h := by
    rw [hs]; exact fun e => hns _ _ _ _ _ e.symm
  rcases K.pcS (show n ≤ m by omega) hne with
    ⟨_, a', f', j', sr', v', hs', hfv, hfv', hbad, hlive⟩ | ⟨a', f', j', sr', v', hsl, _⟩ |
    ⟨a', f', j', sr', v', w', _, hidle, _⟩
  · rw [hs] at hs'
    injection hs' with e1 e2 e3 e4 e5
    subst e1 e2 e3 e4 e5
    have hep := K.ep_succ (show n ≤ m by omega)
    have hl1 : (ρ (m + 1)).s.live a := K.live_keep (by omega) hlive (m + 1) (by omega)
    have hb1 : v.good (ρ (m + 1)).s.ep = false := by rw [hep]; exact hbad
    have hfix : ∀ k, m + 1 ≤ k → (ρ k).s.fld a f = v := fun k hk =>
      K.bf_fixed hT hS (m := m + 1) (by omega) hl1 hfv' hb1 hk
    obtain ⟨x, e, o, rfl⟩ : ∃ x e o, v = .ptr x e o := by
      cases v with
      | null => exact absurd hbad (by simp [Ref.good])
      | ptr x e o => exact ⟨x, e, o, rfl⟩
    obtain ⟨j1, hj1, hp1, hq1⟩ := wf_leave (P := fun k => (ρ k).s.pc t h = .slow a f j sr (.ptr x e o))
      (K.fair.sl t h a f j sr x e o) hs
    have hne1 : (ρ (j1 + 1)).s.pc t h ≠ (ρ j1).s.pc t h := by rw [hp1]; exact hq1
    rcases K.pcS (show n ≤ j1 by omega) hne1 with
      ⟨hi, _⟩ | ⟨a2, f2, j2, sr2, v2, hsl2, w, hh⟩ | ⟨_, _, _, _, _, _, hh, _⟩
    · rw [hp1] at hi; exact absurd hi (by simp)
    · rw [hp1] at hsl2
      injection hsl2 with e1 e2 e3 e4 e5
      subst e1 e2 e3 e4 e5
      obtain ⟨j3, hj3, hp3, hq3⟩ :=
        wf_leave (P := fun k => (ρ k).s.pc t h = .heal a f j sr (.ptr x e o) w)
        (K.fair.hl t h a f j sr _ w) hh
      have hne3 : (ρ (j3 + 1)).s.pc t h ≠ (ρ j3).s.pc t h := by rw [hp3]; exact hq3
      rcases K.pcS (show n ≤ j3 by omega) hne3 with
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

theorem ns_from {T : Nat} (hT : n ≤ T) (hS : SetPMW C ρ T) {t : Nat} {h : Bool} {m0 : Nat}
    (hm0 : T ≤ m0) (h0 : ∀ a f j sr v, (ρ m0).s.pc t h ≠ .slow a f j sr v) :
    ∀ m, m0 ≤ m → ∀ a f j sr v, (ρ m).s.pc t h ≠ .slow a f j sr v := by
  intro m hm
  induction m with
  | zero => have : m0 = 0 := by omega
            subst this; exact h0
  | succ m ih =>
    by_cases hmk : m0 = m + 1
    · subst hmk; exact h0
    · exact K.no_enter_slow hT hS (by omega) (ih (by omega))

theorem slow_end {T : Nat} (hT : n ≤ T) (hS : SetPMW C ρ T) (t : Nat) (h : Bool) :
    ∃ T', T ≤ T' ∧ ∀ m, T' ≤ m → ∀ a f j sr v, (ρ m).s.pc t h ≠ .slow a f j sr v := by
  by_cases h0 : ∃ a f j sr v, (ρ T).s.pc t h = .slow a f j sr v
  · obtain ⟨a, f, j, sr, v, hv⟩ := h0
    obtain ⟨x, e, o, rfl⟩ : ∃ x e o, v = .ptr x e o := by
      cases v with
      | null => exact absurd rfl ((K.scan T).vslow t h a f j sr _ hv)
      | ptr x e o => exact ⟨x, e, o, rfl⟩
    obtain ⟨j1, hj1, hp1, hq1⟩ := wf_leave (P := fun k => (ρ k).s.pc t h = .slow a f j sr (.ptr x e o))
      (K.fair.sl t h a f j sr x e o) hv
    have hne1 : (ρ (j1 + 1)).s.pc t h ≠ (ρ j1).s.pc t h := by rw [hp1]; exact hq1
    refine ⟨j1 + 1, by omega, K.ns_from hT hS (by omega) ?_⟩
    rcases K.pcS (show n ≤ j1 by omega) hne1 with
      ⟨hi, _⟩ | ⟨_, _, _, _, _, _, w, hh⟩ | ⟨_, _, _, _, _, _, hh, _⟩
    · rw [hp1] at hi; exact absurd hi (by simp)
    · intro a f j sr v; rw [hh]; simp
    · rw [hp1] at hh; exact absurd hh (by simp)
  · exact ⟨T, Nat.le_refl _, K.ns_from hT hS (Nat.le_refl _)
      (fun a f j sr v hv => h0 ⟨a, f, j, sr, v, hv⟩)⟩

theorem noslow_ev {T : Nat} (hT : n ≤ T) (hS : SetPMW C ρ T) :
    ∃ T6, T ≤ T6 ∧ ∀ m, T6 ≤ m → noSlow (ρ m).s := by
  obtain ⟨T1, h1⟩ := ev_all (P := fun t m => ∀ h a f j sr v, (ρ m).s.pc t h ≠ .slow a f j sr v)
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

/-- After that, the push counters stay fixed (the base ones). -/
theorem cnt_fixed {T : Nat} (hT : n ≤ T) (hS : SetPMW C ρ T) {T6 : Nat} (h6 : T ≤ T6)
    (hns : ∀ m, T6 ≤ m → noSlow (ρ m).s) {m : Nat} (hm : T6 ≤ m) :
    (ρ (m + 1)).s.cnt = (ρ m).s.cnt ∧ (ρ (m + 1)).s.ccnt = (ρ m).s.ccnt := by
  refine Classical.byContradiction fun hn => ?_
  have hc : (∃ c, (ρ (m + 1)).s.cnt c ≠ (ρ m).s.cnt c) ∨ (ρ (m + 1)).s.ccnt ≠ (ρ m).s.ccnt := by
    refine Classical.byContradiction fun hc => hn ⟨funext fun c => ?_, ?_⟩
    · exact Classical.byContradiction fun h => hc (.inl ⟨c, h⟩)
    · exact Classical.byContradiction fun h => hc (.inr h)
  have hSm := hS m (by omega)
  rcases K.pushS (show n ≤ m by omega) hc with
    (⟨t, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨x, h1, h2⟩ | ⟨t, h1, h2⟩ | ⟨t, h, a, f, j, sr, v, h1, _⟩) |
    ⟨p, h1, h2⟩
  · exact h2 (hSm.1 t h1)
  · exact h2 (hSm.2.1 p h1)
  · exact h2 (hSm.2.2.1 x h1)
  · exact h2 (hSm.2.2.2.1 t h1)
  · exact hns m hm t h a f j sr v h1
  · exact h2 (hSm.2.2.2.2.1 p h1)

theorem idle_ev {T6 : Nat} (h6 : n ≤ T6) (hns : ∀ m, T6 ≤ m → noSlow (ρ m).s) (t : Nat) (h : Bool) :
    ∃ T', T6 ≤ T' ∧ ∀ m, T' ≤ m → (ρ m).s.pc t h = .idle := by
  have keep : ∀ m0, T6 ≤ m0 → (ρ m0).s.pc t h = .idle → ∀ m, m0 ≤ m → (ρ m).s.pc t h = .idle := by
    intro m0 hm0 h0 m hm
    induction m with
    | zero => have : m0 = 0 := by omega
              subst this; exact h0
    | succ m ih =>
      by_cases hk : m0 = m + 1
      · subst hk; exact h0
      · have hi := ih (by omega)
        refine Classical.byContradiction fun hne => ?_
        have hne' : (ρ (m + 1)).s.pc t h ≠ (ρ m).s.pc t h := by rw [hi]; exact hne
        rcases K.pcS (show n ≤ m by omega) hne' with
          ⟨_, a, f, j, sr, v, hs, _⟩ | ⟨_, _, _, _, _, hsl, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩
        · exact hns (m + 1) (by omega) t h a f j sr v hs
        · rw [hi] at hsl; exact absurd hsl (by simp)
        · rw [hi] at hh; exact absurd hh (by simp)
  cases hp : (ρ T6).s.pc t h with
  | idle => exact ⟨T6, Nat.le_refl _, keep T6 (Nat.le_refl _) hp⟩
  | slow a f j sr v => exact absurd hp (hns T6 (Nat.le_refl _) t h a f j sr v)
  | heal a f j sr v w =>
    obtain ⟨j1, hj1, hp1, hq1⟩ := wf_leave (P := fun k => (ρ k).s.pc t h = .heal a f j sr v w)
      (K.fair.hl t h a f j sr v w) hp
    have hne : (ρ (j1 + 1)).s.pc t h ≠ (ρ j1).s.pc t h := by rw [hp1]; exact hq1
    rcases K.pcS (show n ≤ j1 by omega) hne with
      ⟨hi, _⟩ | ⟨_, _, _, _, _, hsl, _⟩ | ⟨_, _, _, _, _, _, _, hid, _⟩
    · rw [hp1] at hi; exact absurd hi (by simp)
    · rw [hp1] at hsl; exact absurd hsl (by simp)
    · exact ⟨j1 + 1, by omega, keep (j1 + 1) (by omega) hid⟩

theorem buf_ev {T6 : Nat} (h6 : n ≤ T6)
    (hc : ∀ m, T6 ≤ m → (ρ (m + 1)).s.cnt = (ρ m).s.cnt ∧ (ρ (m + 1)).s.ccnt = (ρ m).s.ccnt) :
    ∃ T8, T6 ≤ T8 ∧ ∀ m, T8 ≤ m → ∀ c x, c < C.nc → ¬ (ρ m).s.buf c x := by
  have keep : ∀ m, T6 ≤ m → ∀ c x, ¬ (ρ m).s.buf c x → ¬ (ρ (m + 1)).s.buf c x := by
    intro m hm c x hn hb
    exact K.bufS (show n ≤ m by omega) hb hn (by rw [(hc m hm).1])
  obtain ⟨T1, h1⟩ := ev_all (P := fun c m => ∀ x, ¬ (ρ m).s.buf c x) C.nc (fun c hcn => by
    obtain ⟨k, hk, he⟩ := wf_ev (K.fair.fl c hcn) (T := T6) (fun _ _ => trivial)
    exact ⟨k + 1, fun m hm x => keep_all (S := fun m x => ¬ (ρ m).s.buf c x)
      (fun m hm' x h => keep m (by omega) c x h) hm (he x)⟩)
  exact ⟨max T6 T1, by omega, fun m hm c x hcn => h1 m (by omega) c hcn x⟩

end MWCtx

end

end Binman
