import Binman.RTrace

/-! # Group 2: copying and installing forwarding entries -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

/-- The copy step. -/
def cpySt (s : St) (x b : Nat) : St :=
  { s with live := upd s.live b True, fld := upd s.fld b (s.fld x),
           oid := upd s.oid b (s.oid x), mark := upd s.mark b True,
           cop := upd s.cop x (some b) }

/-- Install on an untouched object: the forwarding entry. -/
def insMSt (s : St) (x b : Nat) : St :=
  { s with rs := upd s.rs x (.moved b), cop := upd s.cop x none }

/-- Install on a pinned object: the copy is discarded. -/
def insPSt (s : St) (x b : Nat) : St :=
  { s with live := upd s.live b False, cop := upd s.cop x none }

namespace RInv

theorem not_mark_copy (E : EpInv C s) (hcp : s.cp = .copy) : ¬ isMark s.ep := fun h => by
  rcases E.parity.2 h with h' | h' | h' | h' <;> rw [hcp] at h' <;> cases h'

theorem rstage0_copy (E : EpInv C s) (hcp : s.cp = .copy) : s.rstage = 0 := by
  by_cases h : s.rstage = 0
  · exact h
  · have := E.stage h; rw [hcp] at this; cases this

theorem cpy (E : EpInv C s) (I : RInv C s) {x b : Nat} (hcp : s.cp = .copy) (hev : s.ev (C.reg x))
    (hmx : s.mark x) (hav : s.avail C b) : RInv C (cpySt s x b) := by
  have hlx : s.live x := (I.markL x hmx).resolve_right (fun h => h.2 hev)
  have hbl : ¬ s.live b := hav.1
  have hbev : ¬ s.ev (C.reg b) := hav.2
  have hbx : b ≠ x := fun h => hbl (h ▸ hlx)
  have hnm := not_mark_copy E hcp
  have hr0 := rstage0_copy E hcp
  have hbR : ¬ Rch C s b := fun h => hbl (I.live b h)
  have hlv : ∀ a, (cpySt s x b).live a ↔ s.live a ∨ a = b := by
    intro a; show upd s.live b True a ↔ _; unfold upd; by_cases h : a = b <;> simp [h]
  have hmk : ∀ a, (cpySt s x b).mark a ↔ s.mark a ∨ a = b := by
    intro a; show upd s.mark b True a ↔ _; unfold upd; by_cases h : a = b <;> simp [h]
  have hfl : ∀ z, (cpySt s x b).fld z = if z = b then s.fld x else s.fld z := fun z => rfl
  have hoid : ∀ z, (cpySt s x b).oid z = if z = b then s.oid x else s.oid z := fun z => rfl
  have hcop : ∀ y, (cpySt s x b).cop y = if y = x then some b else s.cop y := fun y => rfl
  have hR : ∀ y, Rch C (cpySt s x b) y → Rch C s y := fun y hy =>
    (rch_mono (s := s) (s' := cpySt s x b) (fun _ => False)
      (fun r a e o hr he => .inl (Rch.ofRoot (s := s) hr he))
      (fun z hz => .inl (Rch.ofEntry (s := s) hz))
      (fun z f a e o hz hf => hz.elim (fun hz => .inl (by
        have hzb : z ≠ b := fun h => hbR (h ▸ hz)
        rw [hfl, ite_eq_right hzb] at hf
        exact RchG.fld z f a e o hz hf)) False.elim) y hy).elim id False.elim
  have hL : ∀ r, LRef C (cpySt s x b) r → LRef C s r := by
    rintro r (h | ⟨z, f, hz, hf⟩)
    · exact .inl h
    · have hz' := hR z hz
      have hzb : z ≠ b := fun h => hbR (h ▸ hz')
      rw [hfl, ite_eq_right hzb] at hf
      exact .inr ⟨z, f, hz', hf⟩
  have hAll : ∀ P : Ref → Prop, AllRefs s P → AllRefs (cpySt s x b) P := fun P h =>
    ⟨fun z f => by
      rw [hfl]; split
      · exact h.1 x f
      · exact h.1 z f, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hfb : s.fwdA b = b :=
    St.fwdA_of_not_moved (fun ⟨c, hc⟩ => by rw [I.rsun b hbev] at hc; cases hc)
  have hnotb : ∀ r, LRef C s r → ∀ e o, r ≠ .ptr b e o := fun r hr e o he => hbR (by
    have := Rch.ofLRef hr he; rwa [hfb] at this)
  have hnob : AllRefs s (fun r => ∀ e o, r = .ptr b e o → e ≠ s.ep) :=
    AllRefs.imp I.ok (fun r h e o he hee => by subst he; exact hbl ((h : TgtOK C s b e).1 hee).1)
  have hmono : ∀ r, RefOK C s r → RefOK C (cpySt s x b) r := fun r h =>
    RefOK.mono (s := s) (s' := cpySt s x b) rfl rfl (fun a h => (hlv a).2 (.inl h)) (fun _ _ h => h)
      (fun _ a h => h.elim (fun h => .inl ((hmk a).2 (.inl h))) .inr) rfl (fun _ h => h) h
  have hxb : x ≠ b := fun h => hbx h.symm
  exact
  { I with
    le := hAll _ I.le
    ok := hAll _ (AllRefs.imp I.ok hmono)
    win := fun r hr => I.win r (hL r hr)
    black := fun h => absurd h hnm
    nomark := fun h => by have h' : s.cp = .h1wait := h; rw [hcp] at h'; cases h'
    markL := fun a h => ((hmk a).1 h).elim
      (fun h => (I.markL a h).elim (fun h => .inl ((hlv a).2 (.inl h))) .inr)
      (fun e => .inl ((hlv a).2 (.inr e)))
    mvd := fun a c hc => by
      have h := I.mvd a c hc
      have haev : s.ev (C.reg a) := by
        by_cases h' : s.ev (C.reg a)
        · exact h'
        · have hc' : s.rs a = .moved c := hc
          rw [I.rsun a h'] at hc'; cases hc'
      have hab : a ≠ b := fun e => hbev (e ▸ haev)
      have hcb : c ≠ b := fun e => hbl (e ▸ h.2.1)
      refine ⟨(hlv a).2 (.inl h.1), (hlv c).2 (.inl h.2.1), h.2.2.1, ?_⟩
      rw [hoid, hoid, ite_eq_right hcb, ite_eq_right hab]; exact h.2.2.2
    cop := fun y c h => by
      rw [hcop] at h
      split at h
      · rename_i hyx
        have hcb : c = b := (Option.some.inj h).symm
        rw [hyx, hcb]
        refine ⟨hcp, hev, (hlv x).2 (.inl hlx), (hlv b).2 (.inr rfl), hbev, ?_, (hmk b).2 (.inr rfl),
          hbx, ?_, ?_, ?_, hAll _ hnob, fun r hr => hnotb r (hL r hr), fun h => hbR (hR b h)⟩
        · rw [hoid, hoid, ite_eq_left rfl, ite_eq_right hxb]
        · intro _; rw [hfl, hfl, ite_eq_left rfl, ite_eq_right hxb]
        · intro y' h'
          rw [hcop] at h'; split at h'
          · assumption
          · exact absurd (I.cop y' b h').2.2.2.1 hbl
        · intro y' c' h'
          rw [hcop] at h'; split at h'
          · have : c' = b := (Option.some.inj h').symm
            rw [this]; exact hbx
          · exact fun e => (I.cop y' c' h').2.2.2.2.1 (e ▸ hev)
      · rename_i hyx
        obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ := I.cop y c h
        have hyb : y ≠ b := fun e => hbl (e ▸ d3)
        have hcb : c ≠ b := fun e => hbl (e ▸ d4)
        refine ⟨d1, d2, (hlv y).2 (.inl d3), (hlv c).2 (.inl d4), d5, ?_, (hmk c).2 (.inl d7), d8,
          ?_, ?_, ?_, hAll _ d12, fun r hr => d13 r (hL r hr), fun h => d14 (hR c h)⟩
        · rw [hoid, hoid, ite_eq_right hcb, ite_eq_right hyb]; exact d6
        · intro hu; rw [hfl, hfl, ite_eq_right hcb, ite_eq_right hyb]; exact d9 hu
        · intro y' h'
          rw [hcop] at h'; split at h'
          · exact absurd (Option.some.inj h') (fun e => hcb e.symm)
          · exact d10 y' h'
        · intro y' c' h'
          rw [hcop] at h'; split at h'
          · have : c' = b := (Option.some.inj h').symm
            rw [this]; exact fun e => hyb e.symm
          · exact d11 y' c' h'
    copmv := fun y c h a => by
      rw [hcop] at h
      split at h
      · have hcb : c = b := (Option.some.inj h).symm
        rw [hcb]; exact fun hm => hbl (I.mvd a b hm).2.1
      · exact I.copmv y c h a
    r2 := fun h => by have h' : s.rstage = 2 := h; omega
    fin := fun h => by
      have h' : s.cp = .ended ∨ s.cp = .chosen := h
      rw [hcp] at h'; rcases h' with h' | h' <;> cases h'
    post := fun h z hz => (I.post h z (hR z hz)).elim (fun hm => .inl ((hmk z).2 (.inl hm))) .inr
    live := fun z hz => (hlv z).2 (.inl (I.live z (hR z hz)))
    oidlt := fun a ha => by
      show (if a = b then s.oid x else s.oid a) < s.nid
      rcases (hlv a).1 ha with h | h
      · split
        · exact I.oidlt x hlx
        · exact I.oidlt a h
      · rw [ite_eq_left h]; exact I.oidlt x hlx
    oidref := fun r hr a e o he => by
      have hr' := hL r hr
      have h1 := I.oidref r hr' a e o he
      have hne : s.fwdA a ≠ b := fun h => hbR (h ▸ Rch.ofLRef hr' he)
      show (if s.fwdA a = b then s.oid x else s.oid (s.fwdA a)) = o
      rw [ite_eq_right hne]; exact h1
    oidinj := fun a c ha hc h => by
      have ha' := hR a ha
      have hc' := hR c hc
      have hab : a ≠ b := fun e => hbR (e ▸ ha')
      have hcb : c ≠ b := fun e => hbR (e ▸ hc')
      rw [hoid, hoid, ite_eq_right hab, ite_eq_right hcb] at h
      exact I.oidinj a c ha' hc' h }

theorem insM (E : EpInv C s) (I : RInv C s) {x b : Nat} (hco : s.cop x = some b)
    (hun : s.rs x = .untouched) : RInv C (insMSt s x b) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x b hco
  have hnm := not_mark_copy E c1
  have hnoe := I.noent hnm
  have hrs : ∀ a, a ≠ x → (insMSt s x b).rs a = s.rs a := fun a h => by simp [insMSt, upd, h]
  have hrsx : (insMSt s x b).rs x = .moved b := by simp [insMSt, upd]
  have hfxx : s.fwdA x = x := St.fwdA_of_not_moved (fun ⟨c, hc⟩ => by rw [hun] at hc; cases hc)
  have hfw : ∀ a, (insMSt s x b).fwdA a = if a = x then b else s.fwdA a := by
    intro a
    by_cases h : a = x
    · rw [ite_eq_left h, h]; unfold St.fwdA fwdR; rw [hrsx]
    · rw [ite_eq_right h]; unfold St.fwdA fwdR; rw [hrs a h]
  have hcopS : ∀ y c, (insMSt s x b).cop y = some c → y ≠ x ∧ s.cop y = some c := by
    intro y c h
    have hyx : y ≠ x := by intro e; rw [e] at h; simp [insMSt, upd] at h
    exact ⟨hyx, by simpa [insMSt, upd, hyx] using h⟩
  have hfne : ∀ a, (insMSt s x b).fwdA a ≠ x := by
    intro a; rw [hfw]; split
    · exact c8
    · rename_i hax
      intro h
      by_cases hm : s.moved a
      · obtain ⟨c, hc⟩ := hm
        have : s.fwdA a = c := by unfold St.fwdA fwdR; rw [hc]
        rw [this] at h
        exact (I.mvd a c hc).2.2.1 (h ▸ c2)
      · rw [St.fwdA_of_not_moved hm] at h; exact hax h
  have hR0 : ∀ y, Rch C (insMSt s x b) y → Rch C s y ∨ (y = b ∧ Rch C s x) := fun y hy =>
    rch_mono (s := s) (s' := insMSt s x b) (fun y => y = b ∧ Rch C s x)
      (fun r a e o hr he => by
        rw [hfw]; split
        · rename_i hax
          have := Rch.ofRoot (s := s) hr he; rw [hax, hfxx] at this
          exact .inr ⟨rfl, this⟩
        · exact .inl (Rch.ofRoot (s := s) hr he))
      (fun z hz => absurd hz (hnoe z))
      (fun z f a e o hz hf => by
        have hz0 : ∃ z0, Rch C s z0 ∧ s.fld z0 f = .ptr a e o := by
          rcases hz with hz | ⟨hzb, hx⟩
          · exact ⟨z, hz, hf⟩
          · refine ⟨x, hx, ?_⟩; rw [← c9 hun, ← hzb]; exact hf
        obtain ⟨z0, hz0, hf0⟩ := hz0
        rw [hfw]; split
        · rename_i hax
          have := RchG.fld z0 f a e o hz0 hf0
          have h2 : Rch C s (s.fwdA a) := this
          rw [hax, hfxx] at h2
          exact .inr ⟨rfl, h2⟩
        · exact .inl (RchG.fld z0 f a e o hz0 hf0))
      y hy
  have hRx : ∀ y, Rch C (insMSt s x b) y → y ≠ x := by
    intro y hy
    rcases Rch.cases' hy with ⟨r, a, e, o, _, _, rfl⟩ | he | ⟨z, f, a, e, o, _, _, rfl⟩
    · exact hfne a
    · exact absurd he (hnoe y)
    · exact hfne a
  have hR : ∀ y, Rch C (insMSt s x b) y → (Rch C s y ∧ y ≠ x) ∨ (y = b ∧ Rch C s x) :=
    fun y hy => (hR0 y hy).elim (fun h => .inl ⟨h, hRx y hy⟩) .inr
  have hL : ∀ r, LRef C (insMSt s x b) r → LRef C s r := by
    rintro r (h | ⟨z, f, hz, hf⟩)
    · exact .inl h
    · rcases hR0 z hz with hz' | ⟨hzb, hx⟩
      · exact .inr ⟨z, f, hz', hf⟩
      · refine .inr ⟨x, f, hx, ?_⟩; rw [← c9 hun, ← hzb]; exact hf
  have hcb' : ∀ y c, s.cop y = some c → y ≠ x → c ≠ b := fun y c h hyx e =>
    hyx (c10 y (e ▸ h))
  exact
  { I with
    ok := (AllRefs.imp (s := s) (Q := RefOK C (insMSt s x b)) I.ok fun r h => by
      cases r with
      | null => trivial
      | ptr a e o =>
        refine ⟨fun he => ?_, fun _ hc => ?_⟩
        · have h1 := (h : TgtOK C s a e).1 he
          have hax : a ≠ x := fun hax => by
            have := h1.2.2.2 hnm (hax ▸ c2)
            rw [hax, hun] at this; cases this
          refine ⟨h1.1, fun ⟨c, hc⟩ => h1.2.1 ⟨c, by rw [← hrs a hax]; exact hc⟩, h1.2.2.1, ?_⟩
          intro hn hev'; rw [hrs a hax]; exact h1.2.2.2 hn hev'
        · have hc' : s.cp = .h1wait ∨ s.cp = .trace ∨ s.cp = .h3wait := hc
          rw [c1] at hc'
          exact hc'.elim (fun h' => by cases h') (fun h' => h'.elim (fun h' => by cases h') (fun h' => by cases h')) :)
    win := fun r hr => I.win r (hL r hr)
    black := fun h => absurd h hnm
    rsun := fun a ha => by rw [hrs a (fun e => ha (e ▸ c2))]; exact I.rsun a ha
    mvd := fun a c hc => by
      by_cases hax : a = x
      · rw [hax, hrsx] at hc
        have hbc : b = c := RS.moved.inj hc
        rw [hax, ← hbc]; exact ⟨c3, c4, c5, c6⟩
      · rw [hrs a hax] at hc; exact I.mvd a c hc
    cop := fun y c h => by
      obtain ⟨hyx, h'⟩ := hcopS y c h
      obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ := I.cop y c h'
      have hcb := hcb' y c h' hyx
      refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, fun hu => d9 (by rwa [hrs y hyx] at hu),
        fun y' h'' => d10 y' (hcopS y' c h'').2, fun y' c' h'' => d11 y' c' (hcopS y' c' h'').2,
        d12, fun r hr => d13 r (hL r hr), fun hc => ?_⟩
      rcases hR c hc with ⟨hc', _⟩ | ⟨e, _⟩
      · exact d14 hc'
      · exact hcb e
    copmv := fun y c h a hm => by
      obtain ⟨hyx, h'⟩ := hcopS y c h
      by_cases hax : a = x
      · rw [hax, hrsx] at hm
        exact hcb' y c h' hyx (RS.moved.inj hm).symm
      · rw [hrs a hax] at hm; exact I.copmv y c h' a hm
    post := fun h y hy => (hR y hy).elim (fun ⟨hy, _⟩ => I.post h y hy) (fun ⟨e, _⟩ => .inl (e ▸ c7))
    live := fun y hy => (hR y hy).elim (fun ⟨hy, _⟩ => I.live y hy) (fun ⟨e, _⟩ => e ▸ c4)
    entnm := fun z hz => absurd hz (hnoe z)
    oidref := fun r hr a e o he => by
      have h1 := I.oidref r (hL r hr) a e o he
      show s.oid ((insMSt s x b).fwdA a) = o
      rw [hfw]; split
      · rename_i hax; rw [hax, hfxx] at h1; rw [c6]; exact h1
      · exact h1
    oidinj := fun a c ha hc h => by
      have h' : s.oid a = s.oid c := h
      rcases hR a ha with ⟨ha', hax⟩ | ⟨hab, hx⟩ <;> rcases hR c hc with ⟨hc', hcx⟩ | ⟨hcb, hx'⟩
      · exact I.oidinj a c ha' hc' h'
      · rw [hcb, c6] at h'; exact absurd (I.oidinj a x ha' hx' h') hax
      · rw [hab, c6] at h'; exact absurd (I.oidinj c x hc' hx h'.symm) hcx
      · rw [hab, hcb] }

theorem insP (E : EpInv C s) (I : RInv C s) {x b : Nat} (hco : s.cop x = some b) :
    RInv C (insPSt s x b) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x b hco
  have hnm := not_mark_copy E c1
  have hlv : ∀ a, (insPSt s x b).live a ↔ s.live a ∧ a ≠ b := by
    intro a; show upd s.live b False a ↔ _; unfold upd; by_cases h : a = b <;> simp [h]
  have hcopS : ∀ y c, (insPSt s x b).cop y = some c → y ≠ x ∧ s.cop y = some c := by
    intro y c h
    have hyx : y ≠ x := by intro e; rw [e] at h; simp [insPSt, upd] at h
    exact ⟨hyx, by simpa [insPSt, upd, hyx] using h⟩
  have hevb : ∀ a, s.ev (C.reg a) → a ≠ b := fun a h e => c5 (e ▸ h)
  have hcb' : ∀ y c, s.cop y = some c → y ≠ x → c ≠ b := fun y c h hyx e =>
    hyx (c10 y (e ▸ h))
  exact
  { I with
    ok := (AllRefs.imp (s := s) (Q := RefOK C (insPSt s x b)) (AllRefs.and I.ok c12) fun r h => by
      cases r with
      | null => trivial
      | ptr a e o =>
        refine ⟨fun he => ?_, fun _ hc => ?_⟩
        · have h1 := (h.1 : TgtOK C s a e).1 he
          have hab : a ≠ b := fun hab => h.2 e o (by rw [hab]) he
          exact ⟨(hlv a).2 ⟨h1.1, hab⟩, h1.2.1, h1.2.2.1, h1.2.2.2⟩
        · have hc' : s.cp = .h1wait ∨ s.cp = .trace ∨ s.cp = .h3wait := hc
          rw [c1] at hc'
          exact hc'.elim (fun h' => by cases h') (fun h' => h'.elim (fun h' => by cases h') (fun h' => by cases h')) :)
    mvd := fun a c hc => by
      have h := I.mvd a c hc
      have haev : s.ev (C.reg a) := by
        by_cases h' : s.ev (C.reg a)
        · exact h'
        · have hc' : s.rs a = .moved c := hc
          rw [I.rsun a h'] at hc'; cases hc'
      have hcb : c ≠ b := fun e => I.copmv x b hco a (e ▸ hc)
      exact ⟨(hlv a).2 ⟨h.1, hevb a haev⟩, (hlv c).2 ⟨h.2.1, hcb⟩, h.2.2.1, h.2.2.2⟩
    cop := fun y c h => by
      obtain ⟨hyx, h'⟩ := hcopS y c h
      obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ := I.cop y c h'
      exact ⟨d1, d2, (hlv y).2 ⟨d3, hevb y d2⟩, (hlv c).2 ⟨d4, hcb' y c h' hyx⟩, d5, d6, d7, d8, d9,
        fun y' h'' => d10 y' (hcopS y' c h'').2, fun y' c' h'' => d11 y' c' (hcopS y' c' h'').2,
        d12, d13, d14⟩
    copmv := fun y c h => I.copmv y c (hcopS y c h).2
    live := fun y hy => (hlv y).2 ⟨I.live y hy, fun e => c14 (e ▸ hy)⟩
    markL := fun a h => by
      by_cases hab : a = b
      · exact .inr ⟨hnm, hab ▸ c5⟩
      · exact (I.markL a h).elim (fun hl => .inl ((hlv a).2 ⟨hl, hab⟩)) .inr
    oidlt := fun a ha => I.oidlt a ((hlv a).1 ha).1 }

theorem ins (E : EpInv C s) (I : RInv C s) {x b : Nat} (hco : s.cop x = some b) :
    RInv C (if s.rs x = .untouched then { s with rs := upd s.rs x (.moved b), cop := upd s.cop x none } else { s with live := upd s.live b False, cop := upd s.cop x none }) := by
  split
  · rename_i hun; exact insM E I hco hun
  · exact insP E I hco

end RInv

end Binman
