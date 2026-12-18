import Binman.RPhase

/-! # Group 2: the trace step -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

/-- A field the trace heals. -/
def trBad (s : St) (x f : Nat) : Prop := (s.fld x f).good s.ep = false

/-- The trace step on an unmarked object. -/
noncomputable def trUSt (s : St) (x : Nat) : St :=
  let bad : Nat → Prop := fun f => (s.fld x f).good s.ep = false
  { s with
    q := fun y => (y ≠ x ∧ s.q y) ∨ pushSet s (fun r => ∃ f, bad f ∧ s.fld x f = r) y
    mark := upd s.mark x True
    fld := upd s.fld x (fun f => if bad f then s.healR (s.fld x f) else s.fld x f)
    ccnt := if ∃ f, bad f then s.ccnt + 1 else s.ccnt }

namespace RInv

theorem trM (I : RInv C s) {x : Nat} (hcp : s.cp = .trace) (hmx : s.mark x) :
    RInv C { s with q := upd s.q x False } := by
  have hentS' : ∀ y, Entry C { s with q := upd s.q x False } y → Entry C s y := by
    rintro y (hq | ⟨c, hc, hb⟩)
    · by_cases h : y = x
      · subst h; simp [upd] at hq
      · exact .inl (by simpa [upd, h] using hq)
    · exact .inr ⟨c, hc, hb⟩
  have hentS : ∀ y, Entry C s y → y = x ∨ Entry C { s with q := upd s.q x False } y := by
    rintro y (hq | ⟨c, hc, hb⟩)
    · by_cases h : y = x
      · exact .inl h
      · exact .inr (.inl (by simpa [upd, h] using hq))
    · exact .inr (.inr ⟨c, hc, hb⟩)
  have hR : ∀ y, Rch C { s with q := upd s.q x False } y → Rch C s y :=
    rch_sub (fun _ => rfl) rfl (fun z hz => Rch.ofEntry (hentS' z hz))
      (fun r a e o hr he => Rch.ofRoot hr he)
  have hL : ∀ r, LRef C { s with q := upd s.q x False } r → LRef C s r := fun r hr =>
    (lref_sub hR rfl hr).elim .inl id
  have hsh : ∀ a, shaded C s a → shaded C { s with q := upd s.q x False } a := by
    rintro a (h | h)
    · exact .inl h
    · rcases hentS a h with rfl | h'
      · exact .inl hmx
      · exact .inr h'
  exact
  { I with
    ok := AllRefs.imp (s := s) I.ok fun r h =>
      RefOK.mono (s := s) (s' := { s with q := upd s.q x False }) rfl rfl (fun _ h => h)
        (fun _ _ h => h) (fun _ => hsh) rfl (fun _ h => h) h
    win := fun r hr => I.win r (hL r hr)
    black := fun hm z hz => I.black hm z (hR z hz)
    cop := fun y b h => by have := (I.cop y b h).1; rw [hcp] at this; cases this
    noent := fun hnm z hz => I.noent hnm z (hentS' z hz)
    r2 := fun h2 => (I.r2 h2).elim .inl (fun ⟨he, hs⟩ => .inr ⟨fun z hz => he z (hentS' z hz), hs⟩)
    fin := fun h => by rw [hcp] at h; rcases h with h | h <;> cases h
    post := fun h => by unfold postMark at h; rw [hcp] at h; rcases h with h | h | h | h | h <;> cases h
    live := fun z hz => I.live z (hR z hz)
    entnm := fun z hz => I.entnm z (hentS' z hz)
    oidref := fun r hr => I.oidref r (hL r hr)
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

theorem trU (E : EpInv C s) (I : RInv C s) {x : Nat} (hcp : s.cp = .trace) (hqx : s.q x)
    (hmx : ¬ s.mark x) : RInv C (trUSt s x) := by
  have hm : isMark s.ep := E.parity.1 (.inr (.inl hcp))
  have hxR : Rch C s x := Rch.ofEntry (.inl hqx)
  have hxL : ∀ f, LRef C s (s.fld x f) := fun f => .inr ⟨x, f, hxR, rfl⟩
  have hfwfix : ∀ a, s.fwdA (s.fwdA a) = s.fwdA a := fun a => St.fwdA_of_not_moved (I.fwd_fix a)
  have hfld : ∀ z f, (trUSt s x).fld z f = if z = x then
      (if trBad s x f then s.healR (s.fld x f) else s.fld x f)
      else s.fld z f := fun z f => by
    show upd s.fld x _ z f = _; unfold upd
    by_cases h1 : z = x <;> by_cases h2 : trBad s x f <;> simp_all [trBad]
  have hmk : ∀ z, (trUSt s x).mark z ↔ s.mark z ∨ z = x := by
    intro z; show upd s.mark x True z ↔ _; unfold upd; by_cases h : z = x <;> simp [h]
  have hentS' : ∀ y, Entry C (trUSt s x) y → Entry C s y ∨
      ∃ f a e o, trBad s x f ∧ s.fld x f = .ptr a e o ∧ y = s.fwdA a := by
    rintro y ((⟨_, hq⟩ | ⟨_, a, e, o, ⟨f, hb, hf⟩, rfl⟩) | ⟨c, hc, hb⟩)
    · exact .inl (.inl hq)
    · exact .inr ⟨f, a, e, o, hb, hf, rfl⟩
    · exact .inl (.inr ⟨c, hc, hb⟩)
  have hentS : ∀ y, Entry C s y → y = x ∨ Entry C (trUSt s x) y := by
    rintro y (hq | ⟨c, hc, hb⟩)
    · by_cases h : y = x
      · exact .inl h
      · exact .inr (.inl (.inl ⟨h, hq⟩))
    · exact .inr (.inr ⟨c, hc, hb⟩)
  have hpush : ∀ f a e o, trBad s x f → s.fld x f = .ptr a e o →
      Entry C (trUSt s x) (s.fwdA a) :=
    fun f a e o hb hf => .inl (.inr ⟨hm, a, e, o, ⟨f, hb, hf⟩, rfl⟩)
  have hR : ∀ y, Rch C (trUSt s x) y → Rch C s y := fun y hy =>
    (rch_mono (s := s) (s' := trUSt s x) (fun _ => False)
      (fun r a e o hr he => .inl (Rch.ofRoot (s := s) hr he))
      (fun y hy => .inl ((hentS' y hy).elim Rch.ofEntry (fun ⟨f, a, e, o, _, hf, h⟩ => by
        rw [h]; exact RchG.fld x f a e o hxR hf)))
      (fun z f a e o hz hfz => hz.elim (fun hz => .inl (by
        rw [hfld] at hfz
        by_cases hzx : z = x
        · rw [ite_eq_left hzx] at hfz; rw [hzx] at hz
          split at hfz
          · obtain ⟨a', e', hr', rfl, _⟩ := healR_ptr hfz
            show Rch C s (s.fwdA (s.fwdA a')); rw [hfwfix]; exact RchG.fld x f a' e' o hz hr'
          · exact RchG.fld x f a e o hz hfz
        · rw [ite_eq_right hzx] at hfz; exact RchG.fld z f a e o hz hfz)) False.elim)
      y hy).elim id False.elim
  have hL : ∀ r, LRef C (trUSt s x) r → LRef C s r ∨ ∃ f a e o,
      trBad s x f ∧ s.fld x f = .ptr a e o ∧ r = .ptr (s.fwdA a) s.ep o := by
    rintro r (h | ⟨z, f, hz, hfz⟩)
    · exact .inl (.inl h)
    · rw [hfld] at hfz
      by_cases hzx : z = x
      · rw [ite_eq_left hzx] at hfz
        split at hfz
        · rename_i hb
          cases hr0 : s.fld x f with
          | null => rw [hr0] at hfz; exact .inl (.inr ⟨x, f, hxR, hr0.trans hfz⟩)
          | ptr a e o => rw [hr0] at hfz; exact .inr ⟨f, a, e, o, hb, hr0, hfz.symm⟩
        · exact .inl (.inr ⟨x, f, hxR, hfz⟩)
      · rw [ite_eq_right hzx] at hfz; exact .inl (.inr ⟨z, f, hR z hz, hfz⟩)
  have hnew : ∀ f a e o, trBad s x f → s.fld x f = .ptr a e o →
      s.live (s.fwdA a) ∧ ¬ s.moved (s.fwdA a) ∧ Entry C (trUSt s x) (s.fwdA a) ∧
        s.oid (s.fwdA a) = o := fun f a e o hb hf =>
    ⟨I.live _ (Rch.ofLRef (hxL f) hf), I.fwd_fix a, hpush f a e o hb hf,
      I.oidref _ (hxL f) a e o hf⟩
  have hsh : ∀ a, shaded C s a → shaded C (trUSt s x) a := by
    rintro a (h | h)
    · exact .inl ((hmk a).2 (.inl h))
    · rcases hentS a h with rfl | h'
      · exact .inl ((hmk a).2 (.inr rfl))
      · exact .inr h'
  have hmono : ∀ r, RefOK C s r → RefOK C (trUSt s x) r := fun r h =>
    RefOK.mono (s := s) (s' := trUSt s x) rfl rfl (fun _ h => h) (fun _ _ h => h) (fun _ => hsh) rfl
      (fun _ h => h) h
  have hnewok : ∀ f a e o, trBad s x f → s.fld x f = .ptr a e o →
      RefOK C (trUSt s x) (.ptr (s.fwdA a) s.ep o) := fun f a e o hb hf =>
    have hn := hnew f a e o hb hf
    ⟨fun _ => ⟨hn.1, hn.2.1, fun _ => .inr hn.2.2.1, fun h => absurd hm h⟩,
      fun he => absurd (show s.ep + 1 = s.ep from he) (by omega)⟩
  have hfok : ∀ z f, RefOK C (trUSt s x) ((trUSt s x).fld z f) ∧ EpLe s.ep ((trUSt s x).fld z f) := by
    intro z f; rw [hfld]
    by_cases hzx : z = x
    · rw [ite_eq_left hzx]; split
      · rename_i hb
        cases hr0 : s.fld x f with
        | null => exact ⟨trivial, trivial⟩
        | ptr a e o => exact ⟨hnewok f a e o hb hr0, Nat.le_refl _⟩
      · exact ⟨hmono _ (I.ok.1 x f), I.le.1 x f⟩
    · rw [ite_eq_right hzx]; exact ⟨hmono _ (I.ok.1 z f), I.le.1 z f⟩
  have hblack : ∀ z, Rch C (trUSt s x) z → (trUSt s x).mark z → ∀ f,
      EpGe s.ep ((trUSt s x).fld z f) := by
    intro z hz hmz f
    rw [hfld]
    by_cases hzx : z = x
    · rw [ite_eq_left hzx]; split
      · exact EpGe_healR (Nat.le_refl _) _
      · rename_i hb
        have hg : (s.fld x f).good s.ep = true := by unfold trBad at hb; simpa using hb
        have hw := I.win _ (hxL f)
        have hall := (good_win hw.2 hw.1 (Nat.le_succ _) (Nat.le_refl _)).mp hg
        cases hr0 : s.fld x f with
        | null => trivial
        | ptr a e o => exact Nat.le_of_eq (hall a e o hr0).symm
    · rw [ite_eq_right hzx]
      exact I.black hm z (hR z hz) (((hmk z).1 hmz).resolve_right hzx) f
  have hcc : s.ccnt ≤ (trUSt s x).ccnt := by
    unfold trUSt; dsimp only; split <;> omega
  exact
  { I with
    le := ⟨fun z f => (hfok z f).2, I.le.2.1, I.le.2.2.1, I.le.2.2.2.1, I.le.2.2.2.2⟩
    ok := ⟨fun z f => (hfok z f).1, fun t i => hmono _ (I.ok.2.1 t i),
      fun c k => hmono _ (I.ok.2.2.1 c k),
      fun t k a f j sr v hp => ⟨hmono _ (I.ok.2.2.2.1 t k a f j sr v hp).1,
        hmono _ (I.ok.2.2.2.1 t k a f j sr v hp).2⟩,
      fun t k a f j sr v w hp => ⟨hmono _ (I.ok.2.2.2.2 t k a f j sr v w hp).1,
        hmono _ (I.ok.2.2.2.2 t k a f j sr v w hp).2⟩⟩
    win := fun r hr => (hL r hr).elim (I.win r) (fun ⟨_, _, _, _, _, _, h⟩ => by
      subst h; exact ⟨Nat.le_refl _, lowW_le _⟩)
    black := fun _ => hblack
    markL := fun a h => ((hmk a).1 h).elim (I.markL a) (fun e => .inl (e ▸ I.live x hxR))
    nomark := fun h => by have h' : s.cp = .h1wait := h; rw [hcp] at h'; cases h'
    cop := fun y b h => by have := (I.cop y b h).1; rw [hcp] at this; cases this
    noent := fun h => absurd hm h
    rmono := fun h => ⟨(I.rmono h).1, Nat.le_trans (I.rmono h).2 hcc⟩
    r2 := fun h2 => by
      rcases I.r2 h2 with hd | ⟨he, _⟩
      · left
        rcases hd with ⟨c, hc, h⟩ | h
        · exact .inl ⟨c, hc, h⟩
        · right
          have h2' : s.rstage = 2 := h2
          have := (I.rmono (by omega)).2
          show (trUSt s x).ccnt ≠ s.rc0
          omega
      · exact absurd (he x (.inl hqx)) hmx
    fin := fun h => by
      have h' : s.cp = .ended ∨ s.cp = .chosen := h
      rw [hcp] at h'; rcases h' with h' | h' <;> cases h'
    post := fun h => by
      have h' : postMark s := h
      unfold postMark at h'; rw [hcp] at h'; rcases h' with h' | h' | h' | h' | h' <;> cases h'
    live := fun z hz => I.live z (hR z hz)
    entnm := fun z hz => (hentS' z hz).elim (I.entnm z) (fun ⟨_, a, _, _, _, _, h⟩ => by
      rw [h]; exact I.fwd_fix a)
    oidref := fun r hr a e o he => by
      show s.oid (s.fwdA a) = o
      rcases hL r hr with h | ⟨f, a', e', o', hb, hf, h⟩
      · exact I.oidref r h a e o he
      · rw [h] at he; cases he; rw [hfwfix]; exact (hnew f a' _ _ hb hf).2.2.2
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

theorem tr (E : EpInv C s) (I : RInv C s) {x : Nat} (hcp : s.cp = .trace) (hqx : s.q x) :
    RInv C (trSt s x) := by
  unfold trSt
  dsimp only
  split
  · rename_i hmx; exact trM I hcp hmx
  · rename_i hmx
    exact trU E I hcp hqx hmx

end RInv

end Binman
