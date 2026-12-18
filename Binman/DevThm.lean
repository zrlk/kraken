import Binman.DevInv

/-! # Device buffers: the theorems DB0 to DB3, and T1 to T6 with device buffers present

T1 to T6 need fixes F4 and F5 only (the heap part of every reachable state is reachable in the
cycle model). DB0 to DB3 also need the sweep to check the stamp (`X.stamp = true`);
`Binman/DevCex.lean` shows DB2 fails without it. -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {X : DCfg C} {s : DSt}

/-- A record named by a closure entry of a CPU is live and has its pages. -/
theorem cl_ok (I : Inv C s.h) (J : DvInv C X s) {c k a e o : Nat} (hc : c < C.nc)
    (hcl : s.h.cl c k = .ptr a e o) (ha : X.dev a) : s.dlive a ∧ s.h.live a := by
  have h := I.r.live _ (RchG.cl c k a e o hc hcl)
  have hf : fwdR s.h.rs a = a := dev_fwd I J ha
  rw [hf] at h
  exact ⟨J.live a ha h, h⟩

/-- **DB0**: a device buffer holds no references and is never moved: not in an evacuation set,
no forwarding entry, no copy. -/
theorem DB0 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hs1 : X.stamp = true)
    (h : DReach C D X s) {a : Nat} (ha : X.dev a) :
    (∀ f, s.h.fld a f = .null) ∧ ¬ s.h.ev (C.reg a) ∧ s.h.rs a = .untouched ∧
      s.h.cop a = none := by
  have I := Inv.ofReach hf4 hf5 h.heap
  have J := DvInv.ofReach hf4 hf5 hs1 h
  refine ⟨J.fld a ha, J.ev a ha, I.r.rsun a (J.ev a ha), ?_⟩
  cases hq : s.h.cop a with
  | none => rfl
  | some b => exact absurd (I.r.cop a b hq).2.1 (J.ev a ha)

/-- **DB1**: a lent buffer is never reclaimed: its pages and its record are allocated, in every
reachable state (so a device write always lands in allocated pages). -/
theorem DB1 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hs1 : X.stamp = true)
    (h : DReach C D X s) {a : Nat} (hl : s.lent a ≠ none) : s.dlive a ∧ s.h.live a := by
  have I := Inv.ofReach hf4 hf5 h.heap
  have J := DvInv.ofReach hf4 hf5 hs1 h
  cases hq : s.lent a with
  | none => exact absurd hq hl
  | some ck =>
    obtain ⟨hc, -, ha, e, o, hcl⟩ := J.lent a ck.1 ck.2 hq
    exact cl_ok I J hc hcl ha

/-- **DB2**: a device buffer reachable from a root (through fields of reachable objects too),
named by a token a thread holds, or lent, has its pages and its record allocated. -/
theorem DB2 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hs1 : X.stamp = true)
    (h : DReach C D X s) {a : Nat} (ha : X.dev a)
    (hr : Rch C s.h a ∨ TokRch C s a ∨ s.lent a ≠ none) : s.dlive a ∧ s.h.live a := by
  have I := Inv.ofReach hf4 hf5 h.heap
  have J := DvInv.ofReach hf4 hf5 hs1 h
  rcases hr with hr | ⟨t, n, c, k, e, o, _, _, hc, hcl⟩ | hl
  · have hl := I.r.live a hr
    exact ⟨J.live a ha hl, hl⟩
  · exact cl_ok I J hc hcl ha
  · exact DB1 hf4 hf5 hs1 h hl

/-- **DB2, step form**: no step reclaims the pages of a device buffer that is reachable from a
root, named by a token, or lent. -/
theorem DB2_step (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hs1 : X.stamp = true)
    (h : DReach C D X s) {l : Lbl} {s' : DSt} (hst : DStep C D X s l s') {a : Nat}
    (ha : X.dev a) (hr : Rch C s.h a ∨ TokRch C s a ∨ s.lent a ≠ none) : s'.dlive a := by
  have J := DvInv.ofReach hf4 hf5 hs1 h
  obtain ⟨hd, hl⟩ := DB2 hf4 hf5 hs1 h ha hr
  cases hst with
  | base => exact hd
  | dnew t j b =>
    show upd s.dlive b True a
    by_cases hab : a = b
    · subst hab; simp [upd]
    · simp [upd, hab]; exact hd
  | lend => exact hd
  | take => exact hd
  | dwr => exact hd
  | dacc => exact hd
  | dsw b hin _ _ hnm _ hstp =>
    show upd s.dlive b False a
    by_cases hab : a = b
    · subst hab
      exfalso
      rcases J.post hin a ha hl with hm | hy
      · exact hnm hm
      · have h1 := J.young a ha hy
        have h2 := hstp hs1
        omega
    · simp [upd, hab]; exact hd

/-- Runs: the reflexive-transitive closure of the step relation. -/
inductive DRun (C : Cfg) (D : Design) (X : DCfg C) : DSt → DSt → Prop
  | refl (s : DSt) : DRun C D X s s
  | step {s s' s'' : DSt} {l : Lbl} : DRun C D X s s' → DStep C D X s' l s'' → DRun C D X s s''

theorem DRun.inv {s s'' : DSt} {a : Nat}
    (ha : X.dev a) (h : DReach C D X s) (hn : ¬ s.dlive a) (hr : DRun C D X s s'') :
    DReach C D X s'' ∧ s.h.nid ≤ s''.h.nid ∧ (¬ s''.dlive a ∨ s.h.nid ≤ s''.h.oid a) := by
  induction hr with
  | refl => exact ⟨h, Nat.le_refl _, .inl hn⟩
  | @step s1 s2 l hr1 hst ih =>
    obtain ⟨h1, hnid, hP⟩ := ih
    refine ⟨h1.step hst, ?_, ?_⟩
    · rcases hst.heap with he | ⟨l', hs⟩
      · rw [he]; exact hnid
      · exact Nat.le_trans hnid hs.nid_mono
    · cases hst with
      | base _ h' hs F =>
        rcases hP with hP | hP
        · exact .inl hP
        · refine .inr ?_
          show s.h.nid ≤ h'.oid a
          by_cases ho : h'.oid a = s1.h.oid a
          · rw [ho]; exact hP
          · have := hs.oid_change ho
            exact absurd (F.live a ha this.1) this.2
      | dnew t j b =>
        by_cases hab : a = b
        · subst hab; right; show s.h.nid ≤ upd s1.h.oid a s1.h.nid a; simp [upd]; exact hnid
        · rcases hP with hP | hP
          · left; show ¬ upd s1.dlive b True a; simp [upd, hab]; exact hP
          · right; show s.h.nid ≤ upd s1.h.oid b s1.h.nid a; simp [upd, hab]; exact hP
      | lend => exact hP
      | take => exact hP
      | dwr => exact hP
      | dacc => exact hP
      | dsw b =>
        by_cases hab : a = b
        · subst hab; left; show ¬ upd s1.dlive a False a; simp [upd]
        · rcases hP with hP | hP
          · left; show ¬ upd s1.dlive b False a; simp [upd, hab]; exact hP
          · exact .inr hP

/-- **DB3**: a device buffer whose pages are free is never lent again, nor held by a thread,
unless it is created again: whatever is lent or held at that address later carries an identity
created after the reclaim, different from every object that existed then. -/
theorem DB3 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hs1 : X.stamp = true) {s s'' : DSt}
    (h : DReach C D X s) (hr : DRun C D X s s'') {a : Nat} (ha : X.dev a) (hn : ¬ s.dlive a)
    (hl : s''.lent a ≠ none ∨ ∃ t i e o, t < C.nt ∧ s''.h.slot t i = .ptr a e o) :
    s.h.nid ≤ s''.h.oid a ∧ ∀ x, s.h.live x → s.h.oid x ≠ s''.h.oid a := by
  obtain ⟨h'', _, hP⟩ := DRun.inv ha h hn hr
  have hd : s''.dlive a := by
    rcases hl with hl | ⟨t, i, e, o, ht, hsl⟩
    · exact (DB1 hf4 hf5 hs1 h'' hl).1
    · have I := Inv.ofReach hf4 hf5 h''.heap
      have J := DvInv.ofReach hf4 hf5 hs1 h''
      have hf : fwdR s''.h.rs a = a := dev_fwd I J ha
      have := RchG.slot (C := C) (cl' := s''.h.cl) (pc' := s''.h.pc) (q' := s''.h.q)
        (bf := s''.h.buf) (fl := s''.h.fld) (rs' := s''.h.rs) t i a e o ht hsl
      rw [hf] at this
      exact (DB2 hf4 hf5 hs1 h'' ha (.inl this)).1
  have hle := hP.resolve_left (fun h => h hd)
  have I0 := Inv.ofReach hf4 hf5 h.heap
  exact ⟨hle, fun x hx => by have := I0.r.oidlt x hx; omega⟩

/-- A lend sees the current incarnation: the reference it lends names a record whose pages are
allocated and whose identity is the reference's. -/
theorem lend_ok (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hs1 : X.stamp = true)
    (h : DReach C D X s) {t i a e o : Nat} (ht : t < C.nt) (hsl : s.h.slot t i = .ptr a e o)
    (ha : X.dev a) : s.dlive a ∧ s.h.live a ∧ s.h.oid a = o := by
  have I := Inv.ofReach hf4 hf5 h.heap
  have J := DvInv.ofReach hf4 hf5 hs1 h
  have hf : fwdR s.h.rs a = a := dev_fwd I J ha
  have hR := RchG.slot (C := C) (cl' := s.h.cl) (pc' := s.h.pc) (q' := s.h.q)
    (bf := s.h.buf) (fl := s.h.fld) (rs' := s.h.rs) t i a e o ht hsl
  rw [hf] at hR
  have ho := I.r.oidref _ (.inl (.inl ⟨t, i, ht, rfl⟩)) a e o hsl
  have hf' : s.h.fwdA a = a := hf
  rw [hf'] at ho
  have := DB2 hf4 hf5 hs1 h ha (.inl hR)
  exact ⟨this.1, this.2, ho⟩

/-! ## T1 to T6 with device buffers present -/

/-- **T1** with device buffers. -/
theorem DT1 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s' : DSt} {l : Lbl}
    (h : DReach C D X s) (hst : DStep C D X s l s') {a : Nat} (ha : l.mu a) :
    s.h.live a ∧ ¬ s.h.moved a ∧
      ((s.h.cp = .copy ∨ s.h.cp = .done) → s.h.ev (C.reg a) → s.h.rs a = .pinned) := by
  cases hst with
  | base _ h' hs _ => exact T1 hf4 hf5 h.heap hs ha
  | dacc t hh i f v a' e o hc hi hsl _ =>
    exact T1 hf4 hf5 h.heap (Step.ld s.h t hh i 0 i a' e o hc hi hi hsl) ha
  | dnew => exact False.elim ha
  | lend => exact False.elim ha
  | take => exact False.elim ha
  | dwr => exact False.elim ha
  | dsw => exact False.elim ha

/-- **T2** with device buffers. -/
theorem DT2 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : DReach C D X s) :
    (∀ x, Rch C s.h x → s.h.live x) ∧
    (postMark s.h → ∀ x, Rch C s.h x → s.h.mark x ∨ s.h.young (C.reg x)) ∧
    ((s.h.cp = .ended ∨ s.h.cp = .chosen) → ∀ x, Rch C s.h x → s.h.mark x) :=
  T2 hf4 hf5 h.heap

/-- **T3** with device buffers. -/
theorem DT3 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : DReach C D X s)
    {t i j a1 e1 o1 a2 e2 o2 : Nat}
    (hr : s.h.runs C t) (hi : ¬ s.h.deep t i) (hj : ¬ s.h.deep t j)
    (h1 : s.h.slot t i = .ptr a1 e1 o1) (h2 : s.h.slot t j = .ptr a2 e2 o2) :
    s.h.oid a1 = o1 ∧ s.h.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) :=
  T3 hf4 hf5 h.heap hr hi hj h1 h2

/-- **T4** with device buffers. -/
theorem DT4 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : DReach C D X s) (h2 : s.h.rstage = 2)
    (hra : ∀ t, t < C.nt → s.h.rack t) (hc : ∀ c, c < C.nc → s.h.cnt c = s.h.r0 c)
    (hcc : s.h.ccnt = s.h.rc0) :
    (∀ x, Rch C s.h x → s.h.mark x) ∧ noSlow s.h ∧ entMarked C s.h :=
  T4 hf4 hf5 h.heap h2 hra hc hcc

/-- **T5** with device buffers: no step touches a freed address of the heap part; in addition,
a device record a mutator touches has its pages. -/
theorem DT5 (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s' : DSt} {l : Lbl}
    (h : DReach C D X s) (hst : DStep C D X s l s') {a : Nat} (ha : l.mu a ∨ l.co a ∨ l.hd a) :
    s.h.live a := by
  cases hst with
  | base _ h' hs _ => exact T5 hf4 hf5 h.heap hs ha
  | dacc t hh i f v a' e o hc hi hsl _ =>
    exact T5 hf4 hf5 h.heap (Step.ld s.h t hh i 0 i a' e o hc hi hi hsl) ha
  | lend t k i n a' e o hc hi =>
    exact T5 hf4 hf5 h.heap (Step.rb s.h t k i i hc hi hi) ha
  | take t k i n a' e o hc hi =>
    exact T5 hf4 hf5 h.heap (Step.rb s.h t k i i hc hi hi) ha
  | dnew => rcases ha with h | h | h <;> exact False.elim h
  | dwr => rcases ha with h | h | h <;> exact False.elim h
  | dsw => rcases ha with h | h | h <;> exact False.elim h

/-- A mutator touching a device record also finds its pages allocated. -/
theorem DT5_dev (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hs1 : X.stamp = true) {s' : DSt}
    {l : Lbl} (h : DReach C D X s) (hst : DStep C D X s l s') {a : Nat} (hd : X.dev a)
    (ha : l.mu a ∨ l.co a ∨ l.hd a) : s.dlive a :=
  (DvInv.ofReach hf4 hf5 hs1 h).live a hd (DT5 hf4 hf5 h hst ha)

/-- **T6** with device buffers. -/
theorem DT6 (hf4 : D.f4 = true) (hf5 : D.f5 = true) (h : DReach C D X s) {t : Nat} {hh : Bool}
    {a f j : Nat} {sr : Ref} {x e o : Nat} (hp : s.h.pc t hh = .slow a f j sr (.ptr x e o)) :
    (s.h.seen t + 1 = s.h.ep ∨ s.h.seen t = s.h.ep) ∧
    (∀ m : Nat → Nat, slSt C { s.h with seen := m } t hh a f j sr x e o =
      { slSt C s.h t hh a f j sr x e o with seen := m }) ∧
    Inv C (slSt C s.h t hh a f j sr x e o) :=
  T6 hf4 hf5 (Inv.ofReach hf4 hf5 h.heap) hp

end Binman
