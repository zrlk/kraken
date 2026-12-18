import Binman.SimDP

/-!
# Variant (d+): T1 to T6, the pin bound, and that copying is always possible

Designs with fixes F4 and F5.
-/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-- **T1 for (d+)**: a mutator context reads or writes only through a live, unmoved address;
once copying may have started, an object of the evacuation set it uses is pinned, or the
access is the context's own copy of it (the object is untouched, and the copy in flight holds
its fields). -/
theorem T1p (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : SP} {l : Lbl}
    (hR : ReachP C D S) (hst : StepP C D S l S') {a : Nat} (ha : l.mu a) :
    S.s.live a ∧ ¬ S.s.moved a ∧ ((S.s.cp = .copy ∨ S.s.cp = .done) → S.s.ev (C.reg a) →
      S.s.rs a = .pinned ∨
      (S.s.rs a = .untouched ∧ ∃ t p, S'.pd (.inl t) = some p ∧ p.x = a ∧ p.sn = S.s.fld a)) := by
  have hR0 := hR.reach hf4 hf5
  cases hst with
  | base h _ _ _ _ _ =>
    obtain ⟨h1, h2, h3⟩ := T1 hf4 hf5 hR0 h ha
    exact ⟨h1, h2, fun hc hev => .inl (h3 hc hev)⟩
  | tcp t a' f j sr x e o b _ _ _ hev hm hu _ =>
    have hax : a = x := ha
    subst hax
    obtain ⟨_, I⟩ := Inv.ofReach hf4 hf5 hR0
    refine ⟨(I.markL a hm).resolve_right (fun h => h.2 hev), ?_,
      fun _ _ => .inr ⟨hu, t, ⟨a, b, S.s.fld a⟩, by simp, rfl, rfl⟩⟩
    rintro ⟨c, hc⟩; rw [hu] at hc; cases hc
  | wcp => exact False.elim ha
  | ins => exact False.elim ha

/-- **T5 for (d+)**: no step touches a freed address (data or header). -/
theorem T5p (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : SP} {l : Lbl}
    (hR : ReachP C D S) (hst : StepP C D S l S') {a : Nat} (ha : l.mu a ∨ l.co a ∨ l.hd a) :
    S.s.live a := by
  obtain ⟨hR0, J⟩ := hR.sim hf4 hf5
  obtain ⟨_, I⟩ := Inv.ofReach hf4 hf5 hR0
  cases hst with
  | base h _ _ _ _ _ => exact T5 hf4 hf5 hR0 h ha
  | tcp t a' f j sr x e o b _ _ _ hev hm _ _ =>
    have hax : a = x := by rcases ha with h | h | h <;> first | exact h | exact False.elim h
    subst hax; exact (I.markL a hm).resolve_right (fun h => h.2 hev)
  | wcp w x b _ _ hev hm _ _ =>
    have hax : a = x := by rcases ha with h | h | h <;> first | exact h | exact False.elim h
    subst hax; exact (I.markL a hm).resolve_right (fun h => h.2 hev)
  | ins k p hk =>
    have hax : a = p.x := by rcases ha with h | h | h <;> first | exact h | exact False.elim h
    subst hax; exact J.xlive k p hk

/-- **T2 for (d+)**. -/
theorem T2p (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (hR : ReachP C D S) :
    (∀ x, Rch C S.s x → S.s.live x) ∧
    (postMark S.s → ∀ x, Rch C S.s x → S.s.mark x ∨ S.s.young (C.reg x)) ∧
    ((S.s.cp = .ended ∨ S.s.cp = .chosen) → ∀ x, Rch C S.s x → S.s.mark x) :=
  T2 hf4 hf5 (hR.reach hf4 hf5)

/-- **T3 for (d+)**. -/
theorem T3p (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (hR : ReachP C D S)
    {t i j a1 e1 o1 a2 e2 o2 : Nat}
    (hr : S.s.runs C t) (hi : ¬ S.s.deep t i) (hj : ¬ S.s.deep t j)
    (h1 : S.s.slot t i = .ptr a1 e1 o1) (h2 : S.s.slot t j = .ptr a2 e2 o2) :
    S.s.oid a1 = o1 ∧ S.s.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) :=
  T3 hf4 hf5 (hR.reach hf4 hf5) hr hi hj h1 h2

/-- **T4 for (d+)**. -/
theorem T4p (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (hR : ReachP C D S)
    (h2 : S.s.rstage = 2) (hra : ∀ t, t < C.nt → S.s.rack t)
    (hc : ∀ c, c < C.nc → S.s.cnt c = S.s.r0 c) (hcc : S.s.ccnt = S.s.rc0) :
    (∀ x, Rch C S.s x → S.s.mark x) ∧ noSlow S.s ∧ entMarked C S.s :=
  T4 hf4 hf5 (hR.reach hf4 hf5) h2 hra hc hcc

/-- **T6 for (d+)**: the slow path is the base one (T6); a copy start does not read the mask. -/
theorem T6p (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (hR : ReachP C D S) {t : Nat}
    {h : Bool} {a f j : Nat} {sr : Ref} {x e o : Nat} (hp : S.s.pc t h = .slow a f j sr (.ptr x e o)) :
    (S.s.seen t + 1 = S.s.ep ∨ S.s.seen t = S.s.ep) ∧
    (∀ m : Nat → Nat, slSt C { S.s with seen := m } t h a f j sr x e o =
      { slSt C S.s t h a f j sr x e o with seen := m }) ∧
    Inv C (slSt C S.s t h a f j sr x e o) :=
  T6 hf4 hf5 (Inv.ofReach hf4 hf5 (hR.reach hf4 hf5)) hp

/-- **Pin bound**: in the copy phase, the only step of (d+) that pins is the slow path of a
handler's load. (For base steps this is the guard PD4; the content is that PD4 costs nothing in
safety, by `ReachP.sim`, and can always be met, by `copy_enabled` and `thread_copy_load`.) -/
theorem pin_bound {S S' : SP} {l : Lbl} (hst : StepP C D S l S') (hcp : S.s.cp = .copy) {a : Nat}
    (hu : S.s.rs a = .untouched) (hp : S'.s.rs a = .pinned) :
    ∃ t a' f j sr e o, S.s.pc t true = .slow a' f j sr (.ptr a e o) ∧
      S'.s = slSt C S.s t true a' f j sr a e o := by
  cases hst with
  | base _ _ _ _ _ hnp => exact hnp hcp a hu hp
  | tcp => rw [hu] at hp; cases hp
  | wcp => rw [hu] at hp; cases hp
  | ins k p _ =>
    exfalso
    split at hp
    · simp only [insP] at hp
      by_cases hax : a = p.x
      · subst hax; simp at hp
      · rw [upd_ne _ _ hax, hu] at hp; cases hp
    · rw [hu] at hp; cases hp

theorem upd_upd_none {α β : Type} [DecidableEq α] {f : α → Option β} {k : α} {v : Option β}
    (h : f k = none) : upd (upd f k v) k none = f := by
  funext y; by_cases hy : y = k
  · subst hy; simp [h]
  · simp [upd, hy]

/-- **Copying is always possible**: in the copy phase, a worker can copy and install any
reachable, untouched object of the evacuation set, given a fresh buffer; afterwards the object is
moved (so a root heal or a thread's load of it no longer pins). -/
theorem copy_enabled (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (hR : ReachP C D S)
    {x w b : Nat} (hcp : S.s.cp = .copy) (hev : S.s.ev (C.reg x)) (hu : S.s.rs x = .untouched)
    (hx : Rch C S.s x) (hw : S.pd (.inr w) = none) (hb : S.fresh C b) :
    ∃ S1 S2 : SP, ∃ l1 l2, StepP C D S l1 S1 ∧ StepP C D S1 l2 S2 ∧
      S2.s.rs x = .moved b ∧ S2.pd = S.pd ∧ S2.s.cp = .copy := by
  have hR0 := hR.reach hf4 hf5
  have hm : S.s.mark x := by
    rcases (T2 hf4 hf5 hR0).2.1 (by unfold postMark; rw [hcp]; simp) x hx with h | h
    · exact h
    · exact absurd h (young_ev hR0 _ hev)
  have h1 := StepP.wcp (C := C) (D := D) S w x b hw hcp hev hm hu hb
  have h2 := StepP.ins (C := C) (D := D) ⟨S.s, upd S.pd (.inr w) (some ⟨x, b, S.s.fld x⟩)⟩
    (.inr w) ⟨x, b, S.s.fld x⟩ (by simp)
  rw [ite_eq_left (show S.s.rs x = .untouched from hu)] at h2
  refine ⟨_, _, _, _, h1, h2, by simp [insP], upd_upd_none hw, hcp⟩

/-- **A thread copies, then completes its load without pinning**: a thread in the slow path of a
load that returned an untouched object of the evacuation set, in the copy phase, can copy and
install it with a fresh buffer and then take its slow path, which forwards to the copy and pins
nothing. -/
theorem thread_copy_load (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SP} (hR : ReachP C D S)
    {t a f j x e o b : Nat} {sr : Ref} (hp : S.s.pc t false = .slow a f j sr (.ptr x e o))
    (hcp : S.s.cp = .copy) (hev : S.s.ev (C.reg x)) (hu : S.s.rs x = .untouched)
    (ht : S.pd (.inl t) = none) (hb : S.fresh C b) :
    ∃ S1 S2 S3 : SP, ∃ l1 l2 l3, StepP C D S l1 S1 ∧ StepP C D S1 l2 S2 ∧ StepP C D S2 l3 S3 ∧
      S3.s = slSt C S2.s t false a f j sr x e o ∧ S3.s.rs x = .moved b ∧
      (∀ y, S3.s.rs y = .pinned → S.s.rs y = .pinned) := by
  have hR0 := hR.reach hf4 hf5
  obtain ⟨_, J⟩ := hR.sim hf4 hf5
  have hm : S.s.mark x := by
    obtain ⟨E, I⟩ := Inv.ofReach hf4 hf5 hR0
    have hrun := E.pend t false (by rw [hp]; simp)
    have hl := I.live_of_lref (.inl (.inr (.inr (.inl ⟨t, false, a, f, j, sr, _, hrun.1, hp,
      .inr rfl⟩)))) rfl
    rcases (T2 hf4 hf5 hR0).2.1 (by unfold postMark; rw [hcp]; simp) x
      (Rch.ofRoot (.inr (.inr (.inl ⟨t, false, a, f, j, sr, _, hrun.1, hp, .inr rfl⟩))) rfl |>
        fun h => by rwa [St.fwdA_of_not_moved (by rintro ⟨c, hc⟩; rw [hu] at hc; cases hc)] at h)
      with h | h
    · exact h
    · exact absurd h (young_ev hR0 _ hev)
  have h1 := StepP.tcp (C := C) (D := D) S t a f j sr x e o b hp ht hcp hev hm hu hb
  have h2 := StepP.ins (C := C) (D := D) ⟨S.s, upd S.pd (.inl t) (some ⟨x, b, S.s.fld x⟩)⟩
    (.inl t) ⟨x, b, S.s.fld x⟩ (by simp)
  rw [ite_eq_left (show S.s.rs x = .untouched from hu)] at h2
  -- the slow path from the installed state
  let s2 := insP S.s x b (S.s.fld x)
  have hp2 : s2.pc t false = .slow a f j sr (.ptr x e o) := hp
  have hst := Step.sl (C := C) (D := D) s2 t false a f j sr x e o hp2
  have hrs2 : s2.rs x = .moved b := by simp [s2, insP]
  have hpd : upd (upd S.pd (.inl t) (some ⟨x, b, S.s.fld x⟩)) (.inl t) none = S.pd :=
    upd_upd_none ht
  have h3 : StepP C D ⟨s2, S.pd⟩ { hd := fun y => y = x } ⟨slSt C s2 t false a f j sr x e o, S.pd⟩ := by
    refine StepP.base hst rfl ?_ ?_ ?_ ?_
    · intro k p hk
      have := (J.bfree k p hk).1
      have hne : p.b ≠ b := fun he => hb.2.2 ⟨k, p, hk, he⟩
      simp [slSt, s2, insP, upd, hne, this]
    · intro t' p hk
      have htt : t' ≠ t := fun he => by subst he; rw [ht] at hk; cases hk
      simp [slSt, upd, htt]
    · intro hc h; exact absurd hc h
    · intro _ y hy hpy
      exfalso
      simp only [slSt] at hpy
      split at hpy
      · rename_i hc; rw [hrs2] at hc; exact absurd hc.2.2 (by simp)
      · rw [hy] at hpy; cases hpy
  rw [hpd] at h2
  refine ⟨_, _, _, _, _, _, h1, h2, h3, rfl, ?_, ?_⟩
  · simp only [slSt]; split
    · rename_i hc; rw [hrs2] at hc; exact absurd hc.2.2 (by simp)
    · exact hrs2
  · intro y hy
    simp only [slSt] at hy
    split at hy
    · rename_i hc; rw [hrs2] at hc; exact absurd hc.2.2 (by simp)
    · simp only [s2, insP] at hy
      by_cases hyx : y = x
      · subst hyx; simp at hy
      · rwa [upd_ne _ _ hyx] at hy

end Binman
