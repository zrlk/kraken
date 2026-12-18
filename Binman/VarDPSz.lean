import Binman.ThmDP
import Binman.Sizes

/-!
# Variant (d+) with sizes: the copy reserve and racing copies

(d+) (`StepP`) with object sizes (`SzC`) and a copy reserve of `Z.rsv` words. A copy starts
only if its object fits in what is left of the reserve. The copiers are the threads below
`C.nt` and the workers below `Z.nw`. `nt` is the configured thread bound, not the number of
CPUs: a preempted thread may hold a copy in flight.

The state `SZ` adds to a (d+) state:

* `w k`: the words of copier `k`'s copy in flight (zero if none). It is taken from the reserve
  when the copy starts. A losing copy gives it back at its install.
* `iw`: the words of the copies installed since the last choose.
* ghost: `I`, the objects installed since the last choose; `ev0`, a list of addresses without
  repeats that covers every live object of the evacuation set at that choose; `O`, the
  identities at that choose. `ew` is the words of `ev0`.

`StepZ` is `StepP` with the reserve check on copy starts and the accounting on installs. Choose
records the ghost list (any list without repeats that covers the live evacuation set; for a
finite heap there is one). Every run of `StepZ` is a run of `StepP` (`ReachZ.toP`), so T1 to
T6 and the pin bound hold unchanged.

* `float_le`: the words held by copies in flight (including losing copies not yet given back)
  are at most `(nt + nw) x omax`, and the reserve is never overdrawn (`rsv_ok`). A loser gives
  its words back at its install (`ins_gives_back`).
* `copy_enabled_rsv`: if the words of the live evacuation set at choose plus
  `(nt + nw - 1) x omax` fit in the reserve, every copier with no copy in flight can start a
  copy of any live, untouched object of the evacuation set. `copy_enabled_rsv_nt` is the same
  with `(nt + nw) x omax`. `thread_copy_rsv` and `copy_enabled_sz` give the steps.
-/

namespace Binman

open Classical

noncomputable section

variable (C : Cfg) (D : Design) (Z : SzC)

/-- The copiers: threads below `nt`, workers below `nw`. -/
def cps : List Cid := (List.range C.nt).map Sum.inl ++ (List.range Z.nw).map Sum.inr

/-- A sized (d+) state. -/
structure SZ where
  S : SP
  w : Cid → Nat
  iw : Nat
  I : Nat → Prop
  ev0 : List Nat
  O : Nat → Nat

/-- Words of the copies in flight. -/
def SZ.fl (T : SZ) : Nat := ((cps C Z).map T.w).sum

/-- Words of the live evacuation set at the last choose (by the ghost list). -/
def SZ.ew (T : SZ) : Nat := (T.ev0.map (fun x => Z.sz (T.O x))).sum

/-- The steps of sized (d+). -/
inductive StepZ : SZ → Lbl → SZ → Prop
  /-- a base step of (d+), not choose -/
  | base {T : SZ} {l : Lbl} {s' : St} :
      Step C D T.S.s l s' → s'.cop = T.S.s.cop →
      (∀ k p, T.S.pd k = some p → ¬ s'.live p.b) →
      (∀ t p, T.S.pd (.inl t) = some p → s'.pc t false = T.S.s.pc t false) →
      (T.S.s.cp = .copy → s'.cp ≠ .copy → ∀ w, T.S.pd (.inr w) = none) →
      noPin C T.S.s s' → ¬ (T.S.s.cp = .ended ∧ s'.cp = .chosen) →
      StepZ T l { T with S := ⟨s', T.S.pd⟩ }
  /-- choose: resets the installed words and records the ghost list -/
  | ch {T : SZ} {l : Lbl} {s' : St} (L : List Nat) :
      Step C D T.S.s l s' → s'.cop = T.S.s.cop →
      (∀ k p, T.S.pd k = some p → ¬ s'.live p.b) →
      (∀ t p, T.S.pd (.inl t) = some p → s'.pc t false = T.S.s.pc t false) →
      (T.S.s.cp = .copy → s'.cp ≠ .copy → ∀ w, T.S.pd (.inr w) = none) →
      noPin C T.S.s s' → T.S.s.cp = .ended ∧ s'.cp = .chosen →
      L.Nodup → (∀ x, s'.live x → s'.ev (C.reg x) → x ∈ L) →
      StepZ T l ⟨⟨s', T.S.pd⟩, T.w, 0, fun _ => False, L, s'.oid⟩
  /-- a thread copies the object its load returned, if it fits in the reserve -/
  | tcp (T : SZ) (t a f j : Nat) (sr : Ref) (x e o b : Nat) :
      T.S.s.pc t false = .slow a f j sr (.ptr x e o) → T.S.pd (.inl t) = none →
      T.S.s.cp = .copy → T.S.s.ev (C.reg x) → T.S.s.mark x → T.S.s.rs x = .untouched →
      T.S.fresh C b → T.iw + T.fl C Z + Z.sz (T.S.s.oid x) ≤ Z.rsv →
      StepZ T { mu := fun y => y = x, hd := fun y => y = x }
        { T with S := ⟨T.S.s, upd T.S.pd (.inl t) (some ⟨x, b, T.S.s.fld x⟩)⟩,
                 w := upd T.w (.inl t) (Z.sz (T.S.s.oid x)) }
  /-- a worker copies, if the object fits in the reserve -/
  | wcp (T : SZ) (w x b : Nat) :
      w < Z.nw → T.S.pd (.inr w) = none →
      T.S.s.cp = .copy → T.S.s.ev (C.reg x) → T.S.s.mark x → T.S.s.rs x = .untouched →
      T.S.fresh C b → T.iw + T.fl C Z + Z.sz (T.S.s.oid x) ≤ Z.rsv →
      StepZ T { co := fun y => y = x, hd := fun y => y = x }
        { T with S := ⟨T.S.s, upd T.S.pd (.inr w) (some ⟨x, b, T.S.s.fld x⟩)⟩,
                 w := upd T.w (.inr w) (Z.sz (T.S.s.oid x)) }
  /-- the install: a winner's words stay taken, a loser's go back -/
  | ins (T : SZ) (k : Cid) (p : Pend) :
      T.S.pd k = some p →
      StepZ T { hd := fun y => y = p.x }
        (if T.S.s.rs p.x = .untouched then
           ⟨⟨insP T.S.s p.x p.b p.sn, upd T.S.pd k none⟩, upd T.w k 0, T.iw + T.w k,
            upd T.I p.x True, T.ev0, T.O⟩
         else ⟨⟨T.S.s, upd T.S.pd k none⟩, upd T.w k 0, T.iw, T.I, T.ev0, T.O⟩)

/-- Reachable states of sized (d+). -/
inductive ReachZ : SZ → Prop
  | init : ReachZ ⟨⟨init, fun _ => none⟩, fun _ => 0, 0, fun _ => False, [], init.oid⟩
  | step {T T' : SZ} {l : Lbl} : ReachZ T → StepZ C D Z T l T' → ReachZ T'

/-- The invariant of the accounting. -/
structure ZI (T : SZ) : Prop where
  w0 : ∀ k, T.S.pd k = none → T.w k = 0
  wsz : ∀ k p, T.S.pd k = some p → T.w k = Z.sz (T.S.s.oid p.x)
  inL : ∀ k p, T.S.pd k = some p → k ∈ cps C Z
  nd : T.ev0.Nodup
  lev : ∀ x, T.S.s.live x → T.S.s.ev (C.reg x) → x ∈ T.ev0 ∧ T.S.s.oid x = T.O x
  inst : ∀ x, T.I x → x ∈ T.ev0 ∧ T.S.s.rs x ≠ .untouched
  iwq : T.iw = (T.ev0.map (fun x => if T.I x then Z.sz (T.O x) else 0)).sum
  bud : T.iw + T.fl C Z ≤ Z.rsv

variable {C D Z}

theorem cps_nodup : (cps C Z).Nodup := by
  unfold cps
  rw [List.nodup_append]
  refine ⟨List.Pairwise.map (Sum.inl : Nat → Cid) (fun _ _ h he => h (Sum.inl.inj he)) List.nodup_range,
    List.Pairwise.map (Sum.inr : Nat → Cid) (fun _ _ h he => h (Sum.inr.inj he)) List.nodup_range, ?_⟩
  first
    | simp [List.Disjoint]
    | (intro a h1 b h2
       simp only [List.mem_map] at h1 h2
       obtain ⟨i, _, rfl⟩ := h1
       obtain ⟨j, _, rfl⟩ := h2
       simp)

theorem cps_length : (cps C Z).length = C.nt + Z.nw := by simp [cps]

theorem mem_cps_inl {t : Nat} : (Sum.inl t : Cid) ∈ cps C Z ↔ t < C.nt := by simp [cps]

theorem mem_cps_inr {w : Nat} : (Sum.inr w : Cid) ∈ cps C Z ↔ w < Z.nw := by simp [cps]

theorem sum_map_zero {α : Type} (f : α → Nat) (hf : ∀ a, f a = 0) :
    ∀ l : List α, (l.map f).sum = 0
  | [] => rfl
  | a :: l => by simp [hf a, sum_map_zero f hf l]

/-- Every step of sized (d+) is a step of (d+). -/
theorem StepZ.toP {T T' : SZ} {l : Lbl} (h : StepZ C D Z T l T') : StepP C D T.S l T'.S := by
  cases h with
  | base hs hco hfr hpc hrd hnp _ => exact StepP.base hs hco hfr hpc hrd hnp
  | ch L hs hco hfr hpc hrd hnp _ _ _ => exact StepP.base hs hco hfr hpc hrd hnp
  | tcp t a f j sr x e o b h1 h2 h3 h4 h5 h6 h7 _ => exact StepP.tcp _ t a f j sr x e o b h1 h2 h3 h4 h5 h6 h7
  | wcp w x b _ h2 h3 h4 h5 h6 h7 _ => exact StepP.wcp _ w x b h2 h3 h4 h5 h6 h7
  | ins k p hk =>
    have h := StepP.ins (C := C) (D := D) T.S k p hk
    split
    · rename_i hu; rw [ite_eq_left hu] at h; exact h
    · rename_i hu; rw [ite_eq_right hu] at h; exact h

theorem ReachZ.toP {T : SZ} (h : ReachZ C D Z T) : ReachP C D T.S := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact .step ih hs.toP

theorem ZI.init : ZI C Z (⟨⟨init, fun _ => none⟩, fun _ => 0, 0, fun _ => False, [], init.oid⟩ : SZ) := by
  constructor
  · intro k _; rfl
  · intro k p h; simp at h
  · intro k p h; simp at h
  · exact List.nodup_nil
  · intro x h; simp [Binman.init] at h
  · intro x h; exact absurd h id
  · rfl
  · simp [SZ.fl, sum_map_zero]

/-- The words of one copier change; the sum over the copiers changes by the same amount. -/
theorem fl_upd {T : SZ} {k : Cid} (hk : k ∈ cps C Z) (v : Nat) :
    ((cps C Z).map (upd T.w k v)).sum + T.w k = T.fl C Z + v := by
  have := sum_map_change T.w (upd T.w k v) (fun a ha => upd_ne _ _ ha) (cps C Z) cps_nodup hk
  rw [upd_same] at this
  exact this

theorem ZI.step (hf4 : D.f4 = true) (hf5 : D.f5 = true) {T T' : SZ} {l : Lbl}
    (hR : ReachP C D T.S) (Z0 : ZI C Z T) (hst : StepZ C D Z T l T') : ZI C Z T' := by
  obtain ⟨hR0, J⟩ := hR.sim hf4 hf5
  cases hst with
  | @base _ s' hs _ _ _ _ _ hnc =>
    have hev : s'.ev = T.S.s.ev := step_ev_nc hs hnc
    constructor
    · exact Z0.w0
    · intro k p hk; rw [Z0.wsz k p hk]; exact congrArg Z.sz (step_oid hs (J.xlive k p hk)).symm
    · exact Z0.inL
    · exact Z0.nd
    · intro x hl he
      have he' : T.S.s.ev (C.reg x) := by rw [← hev]; exact he
      by_cases hl0 : T.S.s.live x
      · obtain ⟨h1, h2⟩ := Z0.lev x hl0 he'
        exact ⟨h1, (step_oid hs hl0).trans h2⟩
      · exact absurd he' (step_live_new hs hl hl0)
    · intro x hI
      obtain ⟨h1, h2⟩ := Z0.inst x hI
      refine ⟨h1, ?_⟩
      rcases step_rsP hs J.cop0 hnc x with h | ⟨h, _⟩
      · show s'.rs x ≠ _; rw [h]; exact h2
      · exact absurd h h2
    · exact Z0.iwq
    · exact Z0.bud
  | @ch _ s' L hs _ _ _ _ _ hc hnd hL =>
    have hnone : ∀ k, T.S.pd k = none := by
      intro k
      cases hk : T.S.pd k with
      | none => rfl
      | some p => exact absurd hc.1 (J.phase k p hk).1
    constructor
    · exact Z0.w0
    · intro k p hk; simp [hnone k] at hk
    · intro k p hk; simp [hnone k] at hk
    · exact hnd
    · intro x hl he; exact ⟨hL x hl he, rfl⟩
    · intro x hI; exact absurd hI id
    · show 0 = _; simp [sum_map_zero]
    · show 0 + ((cps C Z).map T.w).sum ≤ Z.rsv
      rw [sum_map_zero T.w (fun k => Z0.w0 k (hnone k))]; simp
  | tcp t a f j sr x e o b hp hk _ _ _ _ _ hbud =>
    have hmem : (Sum.inl t : Cid) ∈ cps C Z := by
      obtain ⟨E, _⟩ := Inv.ofReach hf4 hf5 hR0
      exact mem_cps_inl.mpr (E.pend t false (by rw [hp]; simp)).1
    constructor
    · intro k hk'
      by_cases hkt : k = .inl t
      · subst hkt; simp at hk'
      · simp only [upd_ne _ _ hkt] at hk' ⊢; exact Z0.w0 k hk'
    · intro k p hk'
      by_cases hkt : k = .inl t
      · subst hkt; simp at hk' ⊢; subst hk'; rfl
      · simp only [upd_ne _ _ hkt] at hk' ⊢; exact Z0.wsz k p hk'
    · intro k p hk'
      by_cases hkt : k = .inl t
      · subst hkt; exact hmem
      · simp only [upd_ne _ _ hkt] at hk'; exact Z0.inL k p hk'
    · exact Z0.nd
    · exact Z0.lev
    · exact Z0.inst
    · exact Z0.iwq
    · show T.iw + ((cps C Z).map (upd T.w (.inl t) _)).sum ≤ Z.rsv
      have h1 := fl_upd (T := T) hmem (Z.sz (T.S.s.oid x))
      rw [Z0.w0 _ hk] at h1
      omega
  | wcp w x b hw hk _ _ _ _ _ hbud =>
    have hmem : (Sum.inr w : Cid) ∈ cps C Z := mem_cps_inr.mpr hw
    constructor
    · intro k hk'
      by_cases hkt : k = .inr w
      · subst hkt; simp at hk'
      · simp only [upd_ne _ _ hkt] at hk' ⊢; exact Z0.w0 k hk'
    · intro k p hk'
      by_cases hkt : k = .inr w
      · subst hkt; simp at hk' ⊢; subst hk'; rfl
      · simp only [upd_ne _ _ hkt] at hk' ⊢; exact Z0.wsz k p hk'
    · intro k p hk'
      by_cases hkt : k = .inr w
      · subst hkt; exact hmem
      · simp only [upd_ne _ _ hkt] at hk'; exact Z0.inL k p hk'
    · exact Z0.nd
    · exact Z0.lev
    · exact Z0.inst
    · exact Z0.iwq
    · show T.iw + ((cps C Z).map (upd T.w (.inr w) _)).sum ≤ Z.rsv
      have h1 := fl_upd (T := T) hmem (Z.sz (T.S.s.oid x))
      rw [Z0.w0 _ hk] at h1
      omega
  | ins k p hk =>
    have hmem := Z0.inL k p hk
    have h1 := fl_upd (T := T) hmem 0
    -- the copier's own entries
    have hw0 : ∀ k', upd T.S.pd k none k' = none → upd T.w k 0 k' = 0 := by
      intro k' hk'
      by_cases hkk : k' = k
      · subst hkk; simp
      · simp only [upd_ne _ _ hkk] at hk' ⊢; exact Z0.w0 k' hk'
    split
    · rename_i hu
      obtain ⟨_, hev, _, _⟩ := J.xun k p hk hu
      obtain ⟨hlb, hevb, _⟩ := J.bfree k p hk
      have hlx := J.xlive k p hk
      obtain ⟨hx0, hox⟩ := Z0.lev p.x hlx hev
      have hxb : p.x ≠ p.b := fun h => hlb (h ▸ hlx)
      have hnI : ¬ T.I p.x := fun h => (Z0.inst p.x h).2 hu
      constructor
      · intro k' hk'; exact hw0 k' hk'
      · intro k' p' hk'
        by_cases hkk : k' = k
        · subst hkk; simp at hk'
        · simp only [upd_ne _ _ hkk] at hk' ⊢
          have hne : p'.x ≠ p.b := fun h => hlb (h ▸ J.xlive k' p' hk')
          rw [Z0.wsz k' p' hk']
          show _ = Z.sz (upd T.S.s.oid p.b (T.S.s.oid p.x) p'.x)
          rw [upd_ne _ _ hne]
      · intro k' p' hk'
        by_cases hkk : k' = k
        · subst hkk; simp at hk'
        · simp only [upd_ne _ _ hkk] at hk'; exact Z0.inL k' p' hk'
      · exact Z0.nd
      · intro y hl he
        have hyb : y ≠ p.b := fun h => hevb (h ▸ he)
        have hl' : T.S.s.live y := by
          have : upd T.S.s.live p.b True y := hl
          rwa [upd_ne _ _ hyb] at this
        obtain ⟨h1, h2⟩ := Z0.lev y hl' he
        refine ⟨h1, ?_⟩
        show upd T.S.s.oid p.b (T.S.s.oid p.x) y = _
        rw [upd_ne _ _ hyb]; exact h2
      · intro y hI
        by_cases hyx : y = p.x
        · subst hyx
          refine ⟨hx0, ?_⟩
          show upd T.S.s.rs p.x (.moved p.b) p.x ≠ _
          simp
        · have hI' : T.I y := by
            have : upd T.I p.x True y := hI
            rwa [upd_ne _ _ hyx] at this
          obtain ⟨h1, h2⟩ := Z0.inst y hI'
          refine ⟨h1, ?_⟩
          show upd T.S.s.rs p.x (.moved p.b) y ≠ _
          rw [upd_ne _ _ hyx]; exact h2
      · show T.iw + T.w k =
          (T.ev0.map (fun x => if upd T.I p.x True x then Z.sz (T.O x) else 0)).sum
        have h2 := sum_map_change (fun x => if T.I x then Z.sz (T.O x) else 0)
          (fun x => if upd T.I p.x True x then Z.sz (T.O x) else 0)
          (fun a ha => by simp only [upd_ne _ _ ha]) T.ev0 Z0.nd hx0
        simp only [hnI, upd_same, ↓reduceIte] at h2
        rw [Z0.iwq, Z0.wsz k p hk, hox]
        omega
      · show T.iw + T.w k + ((cps C Z).map (upd T.w k 0)).sum ≤ Z.rsv
        have := Z0.bud
        unfold SZ.fl at this h1
        omega
    · rename_i hu
      constructor
      · intro k' hk'; exact hw0 k' hk'
      · intro k' p' hk'
        by_cases hkk : k' = k
        · subst hkk; simp at hk'
        · simp only [upd_ne _ _ hkk] at hk' ⊢; exact Z0.wsz k' p' hk'
      · intro k' p' hk'
        by_cases hkk : k' = k
        · subst hkk; simp at hk'
        · simp only [upd_ne _ _ hkk] at hk'; exact Z0.inL k' p' hk'
      · exact Z0.nd
      · exact Z0.lev
      · exact Z0.inst
      · exact Z0.iwq
      · show T.iw + ((cps C Z).map (upd T.w k 0)).sum ≤ Z.rsv
        have := Z0.bud
        unfold SZ.fl at this h1
        omega

theorem ReachZ.inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {T : SZ} (h : ReachZ C D Z T) :
    ZI C Z T := by
  induction h with
  | init => exact ZI.init
  | step h hs ih => exact ZI.step hf4 hf5 h.toP ih hs

theorem ZI.w_le (Z0 : ZI C Z T) (k : Cid) : T.w k ≤ Z.omax := by
  cases hk : T.S.pd k with
  | none => rw [Z0.w0 k hk]; exact Nat.zero_le _
  | some p => rw [Z0.wsz k p hk]; exact Z.hsz _

/-- **R3, the float bound**: the words held by copies in flight, including losing copies not
yet given back, are at most `(nt + nw) x omax`. -/
theorem float_le (hf4 : D.f4 = true) (hf5 : D.f5 = true) {T : SZ} (h : ReachZ C D Z T) :
    T.fl C Z ≤ (C.nt + Z.nw) * Z.omax := by
  have Z0 := h.inv hf4 hf5
  have := sum_map_le T.w Z.omax Z0.w_le (cps C Z)
  rw [cps_length] at this
  exact this

/-- The reserve is never overdrawn: installed words plus words in flight. -/
theorem rsv_ok (hf4 : D.f4 = true) (hf5 : D.f5 = true) {T : SZ} (h : ReachZ C D Z T) :
    T.iw + T.fl C Z ≤ Z.rsv :=
  (h.inv hf4 hf5).bud

/-- A losing install gives its words back: the copier holds nothing afterwards, and the
installed words do not change. -/
theorem ins_gives_back (hf4 : D.f4 = true) (hf5 : D.f5 = true) {T : SZ} (h : ReachZ C D Z T)
    {k : Cid} {p : Pend} (hk : T.S.pd k = some p) (hu : T.S.s.rs p.x ≠ .untouched) :
    StepZ C D Z T { hd := fun y => y = p.x }
        ⟨⟨T.S.s, upd T.S.pd k none⟩, upd T.w k 0, T.iw, T.I, T.ev0, T.O⟩ ∧
      upd T.w k 0 k = 0 ∧
      ((cps C Z).map (upd T.w k 0)).sum + T.w k = T.fl C Z := by
  have hs := StepZ.ins (C := C) (D := D) (Z := Z) T k p hk
  rw [ite_eq_right hu] at hs
  refine ⟨hs, upd_same _ _ _, ?_⟩
  have := fl_upd (T := T) ((h.inv hf4 hf5).inL k p hk) 0
  omega

/-- **R2, sharp form**: if the words of the live evacuation set at choose plus
`(nt + nw - 1) x omax` fit in the reserve, a copier with no copy in flight finds room for any
live, untouched object of the evacuation set. -/
theorem copy_enabled_rsv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {T : SZ} (h : ReachZ C D Z T)
    {k : Cid} {x : Nat} (hk : k ∈ cps C Z) (hk0 : T.S.pd k = none) (hl : T.S.s.live x)
    (hev : T.S.s.ev (C.reg x)) (hu : T.S.s.rs x = .untouched)
    (hR : T.ew Z + (C.nt + Z.nw) * Z.omax ≤ Z.rsv + Z.omax) :
    T.iw + T.fl C Z + Z.sz (T.S.s.oid x) ≤ Z.rsv := by
  have Z0 := h.inv hf4 hf5
  obtain ⟨hx0, hox⟩ := Z0.lev x hl hev
  have hnI : ¬ T.I x := fun h => (Z0.inst x h).2 hu
  have h1 := sum_map_le_pt (fun y => Z.sz (T.O y)) (fun y => if T.I y then Z.sz (T.O y) else 0)
    (fun y => by split <;> simp) (by simp [hnI]) T.ev0 hx0
  have h2 := sum_map_le_zero T.w Z.omax Z0.w_le (Z0.w0 k hk0) (cps C Z) hk
  rw [cps_length] at h2
  rw [← Z0.iwq] at h1
  unfold SZ.ew at hR; unfold SZ.fl
  rw [hox]
  omega

/-- **R2** with the figure `(nt + nw) x omax`. -/
theorem copy_enabled_rsv_nt (hf4 : D.f4 = true) (hf5 : D.f5 = true) {T : SZ}
    (h : ReachZ C D Z T) {k : Cid} {x : Nat} (hk : k ∈ cps C Z) (hk0 : T.S.pd k = none)
    (hl : T.S.s.live x) (hev : T.S.s.ev (C.reg x)) (hu : T.S.s.rs x = .untouched)
    (hR : T.ew Z + (C.nt + Z.nw) * Z.omax ≤ Z.rsv) :
    T.iw + T.fl C Z + Z.sz (T.S.s.oid x) ≤ Z.rsv :=
  copy_enabled_rsv hf4 hf5 h hk hk0 hl hev hu (by omega)

/-- **A thread can copy**: in the copy phase, a thread in the slow path of a load that returned
an untouched object of the evacuation set, with no copy in flight and a fresh address, can start
its copy under the reserve condition. -/
theorem thread_copy_rsv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {T : SZ} (h : ReachZ C D Z T)
    {t a f j x e o b : Nat} {sr : Ref} (hp : T.S.s.pc t false = .slow a f j sr (.ptr x e o))
    (hcp : T.S.s.cp = .copy) (hev : T.S.s.ev (C.reg x)) (hu : T.S.s.rs x = .untouched)
    (ht : T.S.pd (.inl t) = none) (hb : T.S.fresh C b)
    (hR : T.ew Z + (C.nt + Z.nw) * Z.omax ≤ Z.rsv + Z.omax) :
    ∃ T1 : SZ, StepZ C D Z T { mu := fun y => y = x, hd := fun y => y = x } T1 ∧
      T1.S.pd (.inl t) = some ⟨x, b, T.S.s.fld x⟩ := by
  have hP := h.toP
  have hR0 := hP.reach hf4 hf5
  obtain ⟨E, I⟩ := Inv.ofReach hf4 hf5 hR0
  have hrun := E.pend t false (by rw [hp]; simp)
  have hm : T.S.s.mark x := by
    rcases (T2 hf4 hf5 hR0).2.1 (by unfold postMark; rw [hcp]; simp) x
      (Rch.ofRoot (.inr (.inr (.inl ⟨t, false, a, f, j, sr, _, hrun.1, hp, .inr rfl⟩))) rfl |>
        fun h => by rwa [St.fwdA_of_not_moved (by rintro ⟨c, hc⟩; rw [hu] at hc; cases hc)] at h)
      with h | h
    · exact h
    · exact absurd h (young_ev hR0 _ hev)
  have hl : T.S.s.live x := (I.markL x hm).resolve_right (fun h => h.2 hev)
  have hbud := copy_enabled_rsv hf4 hf5 h (mem_cps_inl.mpr hrun.1) ht hl hev hu hR
  exact ⟨_, StepZ.tcp T t a f j sr x e o b hp ht hcp hev hm hu hb hbud, by simp⟩

/-- **Copying is always possible, with sizes**: under the reserve condition, in the copy phase,
a worker with no copy in flight can copy and install any reachable, untouched object of the
evacuation set, given a fresh address. -/
theorem copy_enabled_sz (hf4 : D.f4 = true) (hf5 : D.f5 = true) {T : SZ} (h : ReachZ C D Z T)
    {x w b : Nat} (hw : w < Z.nw) (hcp : T.S.s.cp = .copy) (hev : T.S.s.ev (C.reg x))
    (hu : T.S.s.rs x = .untouched) (hx : Rch C T.S.s x) (hw0 : T.S.pd (.inr w) = none)
    (hb : T.S.fresh C b) (hR : T.ew Z + (C.nt + Z.nw) * Z.omax ≤ Z.rsv + Z.omax) :
    ∃ T1 T2 : SZ, ∃ l1 l2, StepZ C D Z T l1 T1 ∧ StepZ C D Z T1 l2 T2 ∧
      T2.S.s.rs x = .moved b ∧ T2.S.pd = T.S.pd ∧ T2.S.s.cp = .copy := by
  have hR0 := h.toP.reach hf4 hf5
  have hm : T.S.s.mark x := by
    rcases (T2 hf4 hf5 hR0).2.1 (by unfold postMark; rw [hcp]; simp) x hx with h | h
    · exact h
    · exact absurd h (young_ev hR0 _ hev)
  have hl : T.S.s.live x := (T2 hf4 hf5 hR0).1 x hx
  have hbud := copy_enabled_rsv hf4 hf5 h (mem_cps_inr.mpr hw) hw0 hl hev hu hR
  have h1 := StepZ.wcp (C := C) (D := D) (Z := Z) T w x b hw hw0 hcp hev hm hu hb hbud
  have h2 := StepZ.ins (C := C) (D := D) (Z := Z)
    { T with S := ⟨T.S.s, upd T.S.pd (.inr w) (some ⟨x, b, T.S.s.fld x⟩)⟩,
             w := upd T.w (.inr w) (Z.sz (T.S.s.oid x)) }
    (.inr w) ⟨x, b, T.S.s.fld x⟩ (by simp)
  rw [ite_eq_left (show T.S.s.rs x = .untouched from hu)] at h2
  exact ⟨_, _, _, _, h1, h2, by simp [insP], upd_upd_none hw0, hcp⟩

end

end Binman
