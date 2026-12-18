import Binman.RColl

/-! # Group 2: the phase changes H1, choose, and H3 -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

theorem AllRefs.and {P Q : Ref → Prop} (hP : AllRefs s P) (hQ : AllRefs s Q) :
    AllRefs s (fun r => P r ∧ Q r) :=
  ⟨fun x f => ⟨hP.1 x f, hQ.1 x f⟩, fun t i => ⟨hP.2.1 t i, hQ.2.1 t i⟩,
    fun c k => ⟨hP.2.2.1 c k, hQ.2.2.1 c k⟩,
    fun t k a f j sr v hp => ⟨⟨(hP.2.2.2.1 t k a f j sr v hp).1, (hQ.2.2.2.1 t k a f j sr v hp).1⟩,
      ⟨(hP.2.2.2.1 t k a f j sr v hp).2, (hQ.2.2.2.1 t k a f j sr v hp).2⟩⟩,
    fun t k a f j sr v w hp => ⟨⟨(hP.2.2.2.2 t k a f j sr v w hp).1, (hQ.2.2.2.2 t k a f j sr v w hp).1⟩,
      ⟨(hP.2.2.2.2 t k a f j sr v w hp).2, (hQ.2.2.2.2 t k a f j sr v w hp).2⟩⟩⟩

theorem EpLe.mono {k k' : Nat} {r : Ref} (hk : k ≤ k') (h : EpLe k r) : EpLe k' r := by
  cases r with
  | null => trivial
  | ptr a e o => exact Nat.le_trans (h : e ≤ k) hk

/-- At an epoch bump (H1, H3), the targets of the references of the old epoch stay live and
unmoved. -/
theorem tgt_bump {s' : St} {a e : Nat} (h : TgtOK C s a e) (hle : e ≤ s.ep)
    (hep : s'.ep = s.ep + 1) (hl : s'.live = s.live) (hrs : s'.rs = s.rs) : TgtOK C s' a e := by
  refine ⟨fun he => by rw [hep] at he; omega, fun he _ => ?_⟩
  rw [hep] at he
  have := h.1 (by omega)
  rw [hl]; exact ⟨this.1, fun ⟨b, hb⟩ => this.2.1 ⟨b, by rw [← hrs]; exact hb⟩⟩

namespace RInv

/-- References in live places are covered by the facts about all references. -/
theorem lref_ok (I : RInv C s) {r : Ref} (hr : LRef C s r) : RefOK C s r ∧ EpLe s.ep r := by
  rcases hr with (⟨t, i, _, h⟩ | ⟨c, k, _, h⟩ | ⟨t, h', a, f, j, sr, v, _, hp, h | h⟩ |
      ⟨t, h', a, f, j, sr, v, w, _, hp, h | h⟩) | ⟨x, f, _, h⟩ <;> subst h
  · exact ⟨I.ok.2.1 t i, I.le.2.1 t i⟩
  · exact ⟨I.ok.2.2.1 c k, I.le.2.2.1 c k⟩
  · exact ⟨(I.ok.2.2.2.1 _ _ _ _ _ _ _ hp).1, (I.le.2.2.2.1 _ _ _ _ _ _ _ hp).1⟩
  · exact ⟨(I.ok.2.2.2.1 _ _ _ _ _ _ _ hp).2, (I.le.2.2.2.1 _ _ _ _ _ _ _ hp).2⟩
  · exact ⟨(I.ok.2.2.2.2 _ _ _ _ _ _ _ _ hp).1, (I.le.2.2.2.2 _ _ _ _ _ _ _ _ hp).1⟩
  · exact ⟨(I.ok.2.2.2.2 _ _ _ _ _ _ _ _ hp).2, (I.le.2.2.2.2 _ _ _ _ _ _ _ _ hp).2⟩
  · exact ⟨I.ok.1 x f, I.le.1 x f⟩

theorem hs_of (E : EpInv C s) (hcp : s.cp = .ended ∨ s.cp = .chosen) : s.hsDone C :=
  E.hs (hcp.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h))))

theorem rch_fin (E : EpInv C s) (I : RInv C s) (hcp : s.cp = .ended ∨ s.cp = .chosen) :
    ∀ x, Rch C s x → s.mark x :=
  I.rch_marked (E.parity.1 (hcp.elim (fun h => .inr (.inr (.inl h))) (fun h => .inr (.inr (.inr h)))))
    (I.fin hcp).1 (I.fin hcp).2 (E.flipped hcp) (hs_of E hcp).2

/-- After marking, every reference in a live place is of the current epoch. -/
theorem lref_ge (E : EpInv C s) (I : RInv C s) (hcp : s.cp = .ended ∨ s.cp = .chosen) {r : Ref}
    (hr : LRef C s r) : EpGe s.ep r := by
  have hm : isMark s.ep :=
    E.parity.1 (hcp.elim (fun h => .inr (.inr (.inl h))) (fun h => .inr (.inr (.inr h))))
  rcases hr with (⟨t, i, ht, h⟩ | ⟨c, k, hc, h⟩ | ⟨t, h', a, f, j, sr, v, ht, hp, h | h⟩ |
      ⟨t, h', a, f, j, sr, v, w, ht, hp, h | h⟩) | ⟨x, f, hx, h⟩ <;> subst h
  · have := I.fslot t i ((E.flipped hcp t ht).2 i); rwa [(E.flipped hcp t ht).1] at this
  · have := I.fcl c k; rwa [(hs_of E hcp).2 c hc] at this
  · exact absurd hp ((I.fin hcp).2 _ _ _ _ _ _ _)
  · exact absurd hp ((I.fin hcp).2 _ _ _ _ _ _ _)
  · have := (I.fheal _ _ _ _ _ _ _ _ hp).1; rwa [(E.flipped hcp t ht).1] at this
  · have := (I.fheal _ _ _ _ _ _ _ _ hp).2; rwa [(E.flipped hcp t ht).1] at this
  · exact I.black hm x hx (rch_fin E I hcp x hx) f

/-- After marking, a reference in a live place points at a live, unmoved, marked object. -/
theorem lref_cur (E : EpInv C s) (I : RInv C s) (hcp : s.cp = .ended ∨ s.cp = .chosen) {r : Ref}
    (hr : LRef C s r) {a e o : Nat} (he : r = .ptr a e o) :
    e = s.ep ∧ s.live a ∧ s.fwdA a = a ∧ s.mark a := by
  have hge := lref_ge E I hcp hr
  obtain ⟨hok, hle⟩ := lref_ok I hr
  subst he
  have hee : e = s.ep := by simp only [EpLe, EpGe] at hle hge; omega
  have ht := tgt_cur hok rfl hee
  have hm := rch_fin E I hcp _ (Rch.ofLRef hr rfl)
  rw [ht.2.1] at hm
  exact ⟨hee, ht.1, ht.2.1, hm⟩

theorem lowW_succ_rel {e : Nat} (h : ¬ isMark e) : lowW (e + 1) = lowW e := by
  have h1 : isMark (e + 1) := by unfold isMark at *; omega
  unfold lowW; rw [ite_eq_left h1, ite_eq_right h]; omega

theorem lowW_succ_mark {e : Nat} (h : isMark e) : lowW (e + 1) = e := by
  have h1 : ¬ isMark (e + 1) := by unfold isMark at *; omega
  unfold lowW; rw [ite_eq_right h1]; omega

theorem h1 (E : EpInv C s) (I : RInv C s) (hcp : s.cp = .done) :
    RInv C { s with ep := s.ep + 1, cp := .h1wait, mark := fun _ => False,
                    young := fun _ => False, rstage := 0 } := by
  have hnm : ¬ isMark s.ep := fun h => by
    rcases E.parity.2 h with h' | h' | h' | h' <;> rw [hcp] at h' <;> cases h'
  have hm' : isMark (s.ep + 1) := by simp only [isMark] at hnm ⊢; omega
  exact
  { I with
    le := (AllRefs.imp (s := s) I.le fun r h => EpLe.mono (Nat.le_succ _) h :)
    ok := (AllRefs.imp (s := s) (Q := RefOK C { s with ep := s.ep + 1, cp := .h1wait, mark := fun _ => False, young := fun _ => False, rstage := 0 }) (AllRefs.and I.le I.ok) fun r h => by
      cases r with
      | null => trivial
      | ptr a e o => exact tgt_bump (s' := { s with ep := s.ep + 1, cp := .h1wait, mark := fun _ => False, young := fun _ => False, rstage := 0 }) (h.2 : TgtOK C s a e) (h.1 : e ≤ s.ep) rfl rfl rfl :)
    win := fun r hr => by
      obtain ⟨h1, h2⟩ := I.win r hr
      refine ⟨EpLe.mono (Nat.le_succ _) h1, ?_⟩
      show EpGe (lowW (s.ep + 1)) r
      rw [lowW_succ_rel hnm]; exact h2
    black := fun _ _ _ h => h.elim
    markL := fun _ h => h.elim
    nomark := fun _ _ h => h
    cop := fun x b h => by have := (I.cop x b h).1; rw [hcp] at this; cases this
    copmv := fun x b h => by have := (I.cop x b h).1; rw [hcp] at this; cases this
    noent := fun h => absurd hm' h
    r1 := fun h => by simp at h
    rmono := fun h => absurd rfl h
    r2 := fun h => by simp at h
    fin := fun h => by rcases h with h | h <;> cases h
    post := fun h => by rcases h with h | h | h | h | h <;> cases h }

theorem h3 (E : EpInv C s) (I : RInv C s) (hcp : s.cp = .chosen) :
    RInv C { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False,
                    buf := fun _ _ => False } := by
  have hcp' : s.cp = .ended ∨ s.cp = .chosen := .inr hcp
  have hm : isMark s.ep := E.parity.1 (.inr (.inr (.inr hcp)))
  have hnm' : ¬ isMark (s.ep + 1) := by simp only [isMark] at hm ⊢; omega
  have hr0 : s.rstage = 0 := by
    by_cases h : s.rstage = 0
    · exact h
    · have := E.stage h; rw [hcp] at this; cases this
  have hR : ∀ y, Rch C { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False, buf := fun _ _ => False } y → Rch C s y :=
    rch_sub (fun _ => rfl) rfl (fun z hz => by rcases hz with h | ⟨_, _, h⟩ <;> exact h.elim)
      (fun r a e o hr he => Rch.ofRoot hr he)
  have hL : ∀ r, LRef C { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False, buf := fun _ _ => False } r → LRef C s r :=
    fun r hr => (lref_sub hR rfl hr).elim .inl id
  exact
  { I with
    le := (AllRefs.imp (s := s) I.le fun r h => EpLe.mono (Nat.le_succ _) h :)
    ok := (AllRefs.imp (s := s) (Q := RefOK C { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False, buf := fun _ _ => False }) (AllRefs.and I.le I.ok) fun r h => by
      cases r with
      | null => trivial
      | ptr a e o => exact tgt_bump (s' := { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False, buf := fun _ _ => False }) (h.2 : TgtOK C s a e) (h.1 : e ≤ s.ep) rfl rfl rfl :)
    win := fun r hr => by
      have hr0 := hL r hr
      refine ⟨EpLe.mono (Nat.le_succ _) (I.win r hr0).1, ?_⟩
      show EpGe (lowW (s.ep + 1)) r
      rw [lowW_succ_mark hm]; exact lref_ge E I hcp' hr0
    black := fun h => absurd h hnm'
    markL := fun a h => .inl ((I.markL a h).resolve_right (fun h' => h'.1 hm))
    nomark := fun h => by cases h
    cop := fun x b h => by have := (I.cop x b h).1; rw [hcp] at this; cases this
    noent := fun _ _ hz => by rcases hz with h | ⟨_, _, h⟩ <;> exact h.elim
    r1 := fun h => by simp only at h; omega
    rmono := fun h => absurd hr0 h
    r2 := fun h => by simp only at h; omega
    fin := fun h => by rcases h with h | h <;> cases h
    post := fun _ z hz => I.post (.inr (.inl hcp)) z (hR z hz)
    live := fun z hz => I.live z (hR z hz)
    entnm := fun _ hz => by rcases hz with h | ⟨_, _, h⟩ <;> exact h.elim
    oidref := fun r hr => I.oidref r (hL r hr)
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

theorem ch (E : EpInv C s) (I : RInv C s) (hcp : s.cp = .ended) (Ev : Nat → Prop) :
    RInv C (chSt C s Ev) := by
  have hcp' : s.cp = .ended ∨ s.cp = .chosen := .inl hcp
  have hm : isMark s.ep := E.parity.1 (.inr (.inr (.inl hcp)))
  have hcur := fun {r} (hr : LRef C s r) {a e o} (he : r = .ptr a e o) => lref_cur E I hcp' hr he
  have hra : ∀ r a e o, LRef C s r → r = .ptr a e o → Rch C s a := fun r a e o hr he => by
    have := Rch.ofLRef hr he; rwa [(hcur hr he).2.2.1] at this
  have hR : ∀ y, Rch C (chSt C s Ev) y → Rch C s y := fun y hy =>
    (rch_mono (s := s) (s' := chSt C s Ev) (fun _ => False)
      (fun r a e o hr he => .inl (hra r a e o (.inl hr) he))
      (fun x hx => .inl (Rch.ofEntry hx))
      (fun x f a e o hx hf => .inl (hra _ a e o (.inr ⟨x, f, hx.elim id False.elim, rfl⟩) hf))
      y hy).elim id False.elim
  have hL : ∀ r, LRef C (chSt C s Ev) r → LRef C s r := fun r hr => by
    rcases hr with h | ⟨x, f, hx, h⟩
    · exact .inl h
    · exact .inr ⟨x, f, hR x hx, h⟩
  have hnf : ∀ a, s.mark a → s.live a → (chSt C s Ev).live a := fun a hmk hl =>
    ⟨hl, fun ⟨_, h⟩ => h a rfl hmk⟩
  exact
  { I with
    ok := (AllRefs.imp (s := s) (Q := RefOK C (chSt C s Ev)) I.ok fun r h => by
      cases r with
      | null => trivial
      | ptr a e o =>
        refine ⟨fun he => ?_, fun _ h' => by simp [chSt] at h'⟩
        have h1 := (h : TgtOK C s a e).1 he
        have hmk : s.mark a := (h1.2.2.1 hm).elim id ((I.fin hcp').1 a)
        exact ⟨hnf a hmk h1.1, fun ⟨b, hb⟩ => by simp [chSt] at hb, fun _ => .inl hmk,
          fun hnm => absurd hm hnm⟩ :)
    win := fun r hr => I.win r (hL r hr)
    black := fun hm z hz => I.black hm z (hR z hz)
    nomark := fun h => by simp [chSt] at h
    markL := fun a h => .inl (hnf a h ((I.markL a h).resolve_right (fun h' => h'.1 hm)))
    rsun := fun _ _ => rfl
    mvd := fun a b h => by simp [chSt] at h
    cop := fun x b h => by have := (I.cop x b h).1; rw [hcp] at this; cases this
    copmv := fun x b h a hb => by simp [chSt] at hb
    fin := fun _ => I.fin hcp'
    post := fun _ z hz => I.post (.inl hcp) z (hR z hz)
    live := fun z hz => hnf z (rch_fin E I hcp' z (hR z hz)) (I.live z (hR z hz))
    entnm := fun z _ ⟨b, hb⟩ => by simp [chSt] at hb
    oidlt := fun a ha => I.oidlt a ha.1
    oidref := fun r hr a e o he => by
      have h1 := I.oidref r (hL r hr) a e o he
      rw [(hcur (hL r hr) he).2.2.1] at h1
      exact h1
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

end RInv

end Binman
