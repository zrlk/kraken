import Binman.DevSThm

/-! # The second device model: DB1 to DB3 and T1 to T6 (fixes F4 and F5, premise H) -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {Y : SCfg} {s : SSt}

/-- **DB1**: a lent buffer is never reclaimed: its pages are allocated. -/
theorem SDB1 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hH : Y.leafSP = false)
    (h : SReach C D Y s) {a : Nat} (hl : s.bs a = .lent) : s.dlive a :=
  ((SInv.ofReach hf4 hf5 hH h).live a).mpr (by rw [hl]; simp)

/-- **DB2**: a buffer held in a device slot, by a token, or by a leaf in flight has its pages
allocated, and the holder names the current incarnation. -/
theorem SDB2 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hH : Y.leafSP = false)
    (h : SReach C D Y s) {p : Pos} {a g : Nat} (ho : s.own p = some (a, g)) :
    s.dlive a ∧ g = s.gen a :=
  (SInv.ofReach hf4 hf5 hH h).hold p a g ho

/-- **DB2 for a thread parked in `park`**: its device slots keep their buffers allocated
(they stay roots of its descriptor; see the guard list). -/
theorem SDB2_parked (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hH : Y.leafSP = false)
    (h : SReach C D Y s) {t i a g : Nat} (_hsv : s.h.sv t) (ho : s.own (.sl t i) = some (a, g)) :
    s.dlive a ∧ g = s.gen a :=
  SDB2 hf4 hf5 hH h ho

/-- **DB2, step form**: no step reclaims a held or lent buffer. -/
theorem SDB2_step (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hH : Y.leafSP = false)
    (h : SReach C D Y s) {l : Lbl} {s' : SSt} (hst : SStep C D Y s l s') {a : Nat}
    (hr : (∃ p g, s.own p = some (a, g)) ∨ s.bs a = .lent) : s'.dlive a := by
  have J := SInv.ofReach hf4 hf5 hH h
  have hd : s.dlive a := by
    rcases hr with ⟨p, g, ho⟩ | hl
    · exact (J.hold p a g ho).1
    · exact SDB1 hf4 hf5 hH h hl
  cases hst with
  | dnew t j b =>
    show upd s.dlive b True a
    by_cases e : a = b
    · subst e; simp [upd]
    · simp [upd, e]; exact hd
  | dsw b hin hf hm hs =>
    show upd s.dlive b False a
    by_cases e : a = b
    · subst e
      exfalso
      have hp : postMark s.h := by rcases hin with h | h | h | h <;> simp [postMark, h]
      rcases hr with ⟨p, g, ho⟩ | hl
      · exact J.unheld hp hf hm hs p g ho
      · rw [hl] at hf; cases hf
    · simp [upd, e]; exact hd
  | base => exact hd
  | dmv => exact hd
  | ddrop => exact hd
  | dacc => exact hd
  | lend1 => exact hd
  | lend2 => exact hd
  | lendF => exact hd
  | take1 => exact hd
  | take2 => exact hd
  | dwr => exact hd

/-- **DB3, ownership**: a buffer has at most one holder (no double ownership). -/
theorem SDB3_uniq (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hH : Y.leafSP = false)
    (h : SReach C D Y s) {p q : Pos} {a g g' : Nat} (hp : s.own p = some (a, g))
    (hq : s.own q = some (a, g')) : p = q :=
  (SInv.ofReach hf4 hf5 hH h).uniq p q a g g' hp hq

theorem SRun.reach {s s'' : SSt} (h : SReach C D Y s) (hr : SRun C D Y s s'') :
    SReach C D Y s'' := by
  induction hr with
  | refl => exact h
  | step _ hst ih => exact ih.step hst

theorem SRun.gen {s s'' : SSt} {a : Nat} (hn : ¬ s.dlive a) (hr : SRun C D Y s s'') :
    s.gen a ≤ s''.gen a ∧ (s''.gen a = s.gen a → ¬ s''.dlive a) := by
  induction hr with
  | refl => exact ⟨Nat.le_refl _, fun _ => hn⟩
  | @step s1 s2 l _ hst ih =>
    obtain ⟨hle, hP⟩ := ih
    cases hst with
    | dnew t j b =>
      by_cases e : a = b
      · subst e
        refine ⟨by simp [upd]; omega, fun h => ?_⟩
        simp [upd] at h; omega
      · refine ⟨by simp [upd, e]; exact hle, fun h => ?_⟩
        simp [upd, e] at h ⊢; exact hP h
    | dsw b =>
      refine ⟨hle, fun h => ?_⟩
      show ¬ upd s1.dlive b False a
      by_cases e : a = b
      · subst e; simp [upd]
      · simp [upd, e]; exact hP h
    | base => exact ⟨hle, hP⟩
    | dmv => exact ⟨hle, hP⟩
    | ddrop => exact ⟨hle, hP⟩
    | dacc => exact ⟨hle, hP⟩
    | lend1 => exact ⟨hle, hP⟩
    | lend2 => exact ⟨hle, hP⟩
    | lendF => exact ⟨hle, hP⟩
    | take1 => exact ⟨hle, hP⟩
    | take2 => exact ⟨hle, hP⟩
    | dwr => exact ⟨hle, hP⟩

/-- **DB3**: a reclaimed buffer is never held or lent again unless it is created again: whatever
holds it later names a newer incarnation. -/
theorem SDB3 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hH : Y.leafSP = false) {s s'' : SSt}
    (h : SReach C D Y s) (hr : SRun C D Y s s'') {a : Nat} (hn : ¬ s.dlive a) {p : Pos}
    {g : Nat} (ho : s''.own p = some (a, g)) : s.gen a < g := by
  obtain ⟨hle, hP⟩ := SRun.gen hn hr
  obtain ⟨hd, hg⟩ := SDB2 hf4 hf5 hH (SRun.reach h hr) ho
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · omega
  · exact absurd hd (hP heq.symm)

/-! ## T1 to T6 with device buffers present -/

theorem SDT1 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s' : SSt} {l : Lbl}
    (h : SReach C D Y s) (hst : SStep C D Y s l s') {a : Nat} (ha : l.mu a) :
    s.h.live a ∧ ¬ s.h.moved a ∧
      ((s.h.cp = .copy ∨ s.h.cp = .done) → s.h.ev (C.reg a) → s.h.rs a = .pinned) := by
  cases hst with
  | base _ h' hs _ => exact T1 hf4 hf5 h.heap hs ha
  | _ => exact False.elim ha

theorem SDT2 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : SReach C D Y s) :
    (∀ x, Rch C s.h x → s.h.live x) ∧
    (postMark s.h → ∀ x, Rch C s.h x → s.h.mark x ∨ s.h.young (C.reg x)) ∧
    ((s.h.cp = .ended ∨ s.h.cp = .chosen) → ∀ x, Rch C s.h x → s.h.mark x) :=
  T2 hf4 hf5 h.heap

theorem SDT3 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : SReach C D Y s)
    {t i j a1 e1 o1 a2 e2 o2 : Nat}
    (hr : s.h.runs C t) (hi : ¬ s.h.deep t i) (hj : ¬ s.h.deep t j)
    (h1 : s.h.slot t i = .ptr a1 e1 o1) (h2 : s.h.slot t j = .ptr a2 e2 o2) :
    s.h.oid a1 = o1 ∧ s.h.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) :=
  T3 hf4 hf5 h.heap hr hi hj h1 h2

theorem SDT4 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : SReach C D Y s)
    (h2 : s.h.rstage = 2) (hra : ∀ t, t < C.nt → s.h.rack t)
    (hc : ∀ c, c < C.nc → s.h.cnt c = s.h.r0 c) (hcc : s.h.ccnt = s.h.rc0) :
    (∀ x, Rch C s.h x → s.h.mark x) ∧ noSlow s.h ∧ entMarked C s.h :=
  T4 hf4 hf5 h.heap h2 hra hc hcc

theorem SDT5 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s' : SSt} {l : Lbl}
    (h : SReach C D Y s) (hst : SStep C D Y s l s') {a : Nat}
    (ha : l.mu a ∨ l.co a ∨ l.hd a) : s.h.live a := by
  cases hst with
  | base _ h' hs _ => exact T5 hf4 hf5 h.heap hs ha
  | _ => rcases ha with h | h | h <;> exact False.elim h

theorem SDT6 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : SReach C D Y s) {t : Nat}
    {hh : Bool} {a f j : Nat} {sr : Ref} {x e o : Nat}
    (hp : s.h.pc t hh = .slow a f j sr (.ptr x e o)) :
    (s.h.seen t + 1 = s.h.ep ∨ s.h.seen t = s.h.ep) ∧
    (∀ m : Nat → Nat, slSt C { s.h with seen := m } t hh a f j sr x e o =
      { slSt C s.h t hh a f j sr x e o with seen := m }) ∧
    Inv C (slSt C s.h t hh a f j sr x e o) :=
  T6 hf4 hf5 (Inv.ofReach hf4 hf5 h.heap) hp

end Binman
