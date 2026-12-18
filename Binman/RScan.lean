import Binman.RPark

/-! # The scan one field at a time (design switch `fs`)

The collector starts the scan of a queued unmarked object (`trM`; the object stays queued),
heals and pushes one field at a time (`trF`) while the mutators run, and at the end marks the
object and dequeues it (`trE`). A third invariant group (`ScanInv`) records what holds of the
object under scan: it is queued and unmarked, and every field already scanned carries the
current epoch (a mutator can only store or heal current references into it). -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

/-- Invariant group 3: object sizes, values inside a load, the object under scan. -/
structure ScanInv (C : Cfg) (s : St) : Prop where
  /-- fields beyond the object's size are null -/
  fnull : ∀ x f, C.nf ≤ f → s.fld x f = .null
  /-- a load in flight read a pointer (null always passes the fast path) -/
  vslow : ∀ t h a f j sr v, s.pc t h = .slow a f j sr v → v ≠ .null
  vheal : ∀ t h a f j sr v w, s.pc t h = .heal a f j sr v w → v ≠ .null
  /-- the object under scan, and the collector's field read in flight -/
  scan : ∀ x, s.sc = some x → s.cp = .trace ∧ s.q x ∧ ¬ s.mark x ∧
    (∀ f, s.sd f → EpGe s.ep (s.fld x f)) ∧
    (∀ f v, s.cr = some (f, v) → f < C.nf ∧ ¬ s.sd f ∧ (s.fld x f = v ∨ EpGe s.ep (s.fld x f)) ∧
      (v.good s.ep = true → EpGe s.ep v) ∧ ∀ a e o, v = .ptr a e o → s.live a)
  crn : s.sc = none → s.cr = none

theorem ScanInv.ofInit : ScanInv C Binman.init :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ h => by simp [Binman.init] at h,
    fun _ _ _ _ _ _ _ _ h => by simp [Binman.init] at h, fun _ h => by simp [Binman.init] at h,
    fun _ => rfl⟩

theorem ScanInv.none_of (S : ScanInv C s) (hcp : s.cp ≠ .trace) : s.sc = none := by
  cases h : s.sc with
  | none => rfl
  | some x => exact absurd (S.scan x h).1 hcp

theorem ScanInv.frame (S : ScanInv C s) {s' : St} (hfld : s'.fld = s.fld) (hpc : s'.pc = s.pc)
    (hsc : s'.sc = s.sc) (hsd : s'.sd = s.sd) (hcp : s'.cp = s.cp) (hep : s'.ep = s.ep)
    (hmark : s'.mark = s.mark) (hq : ∀ x, s.q x → s'.q x) (hcr : s'.cr = s.cr)
    (hl : ∀ a, s.live a → s'.live a) : ScanInv C s' :=
  ⟨by rw [hfld]; exact S.fnull, by rw [hpc]; exact S.vslow, by rw [hpc]; exact S.vheal,
    fun x h => (by
      rw [hsc] at h
      have := S.scan x h
      rw [hcp, hmark, hsd, hfld, hep, hcr]
      refine ⟨this.1, hq x this.2.1, this.2.2.1, this.2.2.2.1, fun f v hv => ?_⟩
      have h5 := this.2.2.2.2 f v hv
      exact ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, fun a e o he => hl a (h5.2.2.2.2 a e o he)⟩),
    fun h => by rw [hsc] at h; rw [hcr]; exact S.crn h⟩

theorem ScanInv.noscan (S : ScanInv C s) {s' : St} (hfn : ∀ x f, C.nf ≤ f → s'.fld x f = .null)
    (hpc : s'.pc = s.pc) (hsc : s'.sc = none) (hcr : s'.cr = none) : ScanInv C s' :=
  ⟨hfn, by rw [hpc]; exact S.vslow, by rw [hpc]; exact S.vheal,
    fun x h => (by rw [hsc] at h; cases h), fun _ => hcr⟩

section proj
variable (s : St) (c : Nat)
@[simp] theorem ackSt_sc : (ackSt C s c).sc = s.sc := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_sd : (ackSt C s c).sd = s.sd := by unfold ackSt; split <;> rfl
@[simp] theorem ckSt_sc (t : Nat) (Dp : Nat → Prop) : (ckSt C s t Dp).sc = s.sc := by
  simp [ckSt, healToBuf]
@[simp] theorem ckSt_sd (t : Nat) (Dp : Nat → Prop) : (ckSt C s t Dp).sd = s.sd := by
  simp [ckSt, healToBuf]
@[simp] theorem ackSt_cr : (ackSt C s c).cr = s.cr := by unfold ackSt; split <;> rfl
@[simp] theorem ckSt_cr (t : Nat) (Dp : Nat → Prop) : (ckSt C s t Dp).cr = s.cr := by
  simp [ckSt, healToBuf]
end proj

/-! ## Group 2 on the scan steps -/

namespace RInv

theorem trMU (I : RInv C s) (x : Nat) :
    RInv C { s with sc := some x, sd := fun _ => False } := by
  rcopy I

/-- A reference in a live place names a live address. -/
theorem live_of_lref' (I : RInv C s) {r : Ref} (hr : LRef C s r) {a e o : Nat}
    (he : r = .ptr a e o) : s.live a := by
  by_cases hm : s.moved a
  · obtain ⟨b, hb⟩ := hm; exact (I.mvd a b hb).1
  · have := I.live _ (Rch.ofLRef hr he); rwa [St.fwdA_of_not_moved hm] at this

/-- One field of an unmarked queued object, not good: heal it and push its target. -/
theorem scFB (E : EpInv C s) (I : RInv C s) {x f : Nat} {sd' : Nat → Prop}
    {cr' : Option (Nat × Ref)} (hcp : s.cp = .trace) (hqx : s.q x)
    (hmx : ¬ s.mark x) (hb : (s.fld x f).good s.ep = false) :
    RInv C { s with
      fld := upd s.fld x (upd (s.fld x) f (s.healR (s.fld x f)))
      q := fun y => s.q y ∨ pushSet s (fun r => r = s.fld x f) y
      ccnt := s.ccnt + 1
      sd := sd'
      cr := cr' } := by
  -- the new state
  generalize hs' : ({ s with
      fld := upd s.fld x (upd (s.fld x) f (s.healR (s.fld x f)))
      q := fun y => s.q y ∨ pushSet s (fun r => r = s.fld x f) y
      ccnt := s.ccnt + 1
      sd := sd'
      cr := cr' } : St) = s'
  have hm : isMark s.ep := E.parity.1 (.inr (.inl hcp))
  have hxR : Rch C s x := Rch.ofEntry (.inl hqx)
  have hxL : ∀ g, LRef C s (s.fld x g) := fun g => .inr ⟨x, g, hxR, rfl⟩
  have hfwfix : ∀ a, s.fwdA (s.fwdA a) = s.fwdA a := fun a => St.fwdA_of_not_moved (I.fwd_fix a)
  have hfld : ∀ z g, s'.fld z g = if z = x ∧ g = f then s.healR (s.fld x f) else s.fld z g := by
    intro z g; subst hs'
    show upd s.fld x _ z g = _; unfold upd
    by_cases h1 : z = x <;> by_cases h2 : g = f <;> simp_all
  have hep : s'.ep = s.ep := by subst hs'; rfl
  have hcp' : s'.cp = s.cp := by subst hs'; rfl
  have hmk : s'.mark = s.mark := by subst hs'; rfl
  have hfw : ∀ a, s'.fwdA a = s.fwdA a := fun a => by subst hs'; rfl
  have hentS' : ∀ y, Entry C s' y → Entry C s y ∨
      ∃ a e o, s.fld x f = .ptr a e o ∧ y = s.fwdA a := by
    subst hs'
    rintro y ((hq | ⟨_, a, e, o, hr, rfl⟩) | ⟨c, hc, hb⟩)
    · exact .inl (.inl hq)
    · exact .inr ⟨a, e, o, hr.symm, rfl⟩
    · exact .inl (.inr ⟨c, hc, hb⟩)
  have hentS : ∀ y, Entry C s y → Entry C s' y := by
    subst hs'
    rintro y (hq | h)
    · exact .inl (.inl hq)
    · exact .inr h
  have hpush : ∀ a e o, s.fld x f = .ptr a e o → Entry C s' (s.fwdA a) := by
    subst hs'
    intro a e o h; exact .inl (.inr ⟨hm, a, e, o, h.symm, rfl⟩)
  have hroot : ∀ r, Root C s' r → Root C s r := by
    subst hs'; intro r h; exact h
  have hR : ∀ y, Rch C s' y → Rch C s y := fun y hy =>
    (rch_mono (s := s) (s' := s') (fun _ => False)
      (fun r a e o hr he => .inl (by rw [hfw]; exact Rch.ofRoot (s := s) (hroot r hr) he))
      (fun y hy => .inl ((hentS' y hy).elim Rch.ofEntry (fun ⟨a, e, o, hf, h⟩ => by
        rw [h]; exact RchG.fld x f a e o hxR hf)))
      (fun z g a e o hz hfz => hz.elim (fun hz => .inl (by
        rw [hfw]; rw [hfld] at hfz
        split at hfz
        · rename_i hzg; obtain ⟨rfl, rfl⟩ := hzg
          obtain ⟨a', e', hr', rfl, _⟩ := healR_ptr hfz
          show Rch C s (s.fwdA (s.fwdA a')); rw [hfwfix]; exact RchG.fld z g a' e' o hz hr'
        · exact RchG.fld z g a e o hz hfz)) False.elim)
      y hy).elim id False.elim
  have hL : ∀ r, LRef C s' r → LRef C s r ∨ ∃ a e o,
      s.fld x f = .ptr a e o ∧ r = .ptr (s.fwdA a) s.ep o := by
    rintro r (h | ⟨z, g, hz, hfz⟩)
    · exact .inl (.inl (hroot r h))
    · rw [hfld] at hfz
      split at hfz
      · rename_i hzg; obtain ⟨rfl, rfl⟩ := hzg
        cases hr0 : s.fld z g with
        | null => rw [hr0] at hfz; exact .inl (.inr ⟨z, g, hxR, hr0.trans hfz⟩)
        | ptr a e o => rw [hr0] at hfz; exact .inr ⟨a, e, o, rfl, hfz.symm⟩
      · exact .inl (.inr ⟨z, g, hR z hz, hfz⟩)
  have hnew : ∀ a e o, s.fld x f = .ptr a e o →
      s.live (s.fwdA a) ∧ ¬ s.moved (s.fwdA a) ∧ Entry C s' (s.fwdA a) ∧
        s.oid (s.fwdA a) = o := fun a e o hf =>
    ⟨I.live _ (Rch.ofLRef (hxL f) hf), I.fwd_fix a, hpush a e o hf,
      I.oidref _ (hxL f) a e o hf⟩
  have hsh : ∀ a, shaded C s a → shaded C s' a := by
    rintro a (h | h)
    · exact .inl (by rw [hmk]; exact h)
    · exact .inr (hentS a h)
  have hmono : ∀ r, RefOK C s r → RefOK C s' r := fun r h => by
    subst hs'
    exact RefOK.mono (s := s) rfl rfl (fun _ h => h) (fun _ _ h => h) (fun _ => hsh) rfl
      (fun _ h => h) h
  have hnewok : ∀ a e o, s.fld x f = .ptr a e o →
      RefOK C s' (.ptr (s.fwdA a) s.ep o) := fun a e o hf => by
    have hn := hnew a e o hf
    subst hs'
    exact ⟨fun _ => ⟨hn.1, hn.2.1, fun _ => .inr hn.2.2.1, fun h => absurd hm h⟩,
      fun he => absurd (show s.ep + 1 = s.ep from he) (by omega)⟩
  have hfok : ∀ z g, RefOK C s' (s'.fld z g) ∧ EpLe s.ep (s'.fld z g) := by
    intro z g; rw [hfld]
    split
    · rename_i hzg; obtain ⟨rfl, rfl⟩ := hzg
      cases hr0 : s.fld z g with
      | null => exact ⟨trivial, trivial⟩
      | ptr a e o => exact ⟨hnewok a e o hr0, Nat.le_refl _⟩
    · exact ⟨hmono _ (I.ok.1 z g), I.le.1 z g⟩
  have hblack : ∀ z, Rch C s' z → s'.mark z → ∀ g, EpGe s.ep (s'.fld z g) := by
    intro z hz hmz g
    rw [hmk] at hmz
    have hzx : z ≠ x := fun h => hmx (h ▸ hmz)
    rw [hfld, ite_eq_right (fun h => hzx h.1)]
    exact I.black hm z (hR z hz) hmz g
  subst hs'
  exact
  { I with
    le := ⟨fun z g => (hfok z g).2, I.le.2.1, I.le.2.2.1, I.le.2.2.2.1, I.le.2.2.2.2⟩
    ok := ⟨fun z g => (hfok z g).1, fun t i => hmono _ (I.ok.2.1 t i),
      fun c k => hmono _ (I.ok.2.2.1 c k),
      fun t k a g j sr v hp => ⟨hmono _ (I.ok.2.2.2.1 t k a g j sr v hp).1,
        hmono _ (I.ok.2.2.2.1 t k a g j sr v hp).2⟩,
      fun t k a g j sr v w hp => ⟨hmono _ (I.ok.2.2.2.2 t k a g j sr v w hp).1,
        hmono _ (I.ok.2.2.2.2 t k a g j sr v w hp).2⟩⟩
    win := fun r hr => (hL r hr).elim (I.win r) (fun ⟨_, _, _, _, h⟩ => by
      subst h; exact ⟨Nat.le_refl _, lowW_le _⟩)
    black := fun _ => hblack
    cop := fun y b h => by have := (I.cop y b h).1; rw [hcp] at this; cases this
    noent := fun h => absurd hm h
    rmono := fun h => ⟨(I.rmono h).1, Nat.le_trans (I.rmono h).2 (Nat.le_succ _)⟩
    r2 := fun h2 => by
      rcases I.r2 h2 with hd | ⟨he, _⟩
      · left
        rcases hd with ⟨c, hc, h⟩ | h
        · exact .inl ⟨c, hc, h⟩
        · right
          have h2' : s.rstage = 2 := h2
          have := (I.rmono (by omega)).2
          show s.ccnt + 1 ≠ s.rc0
          omega
      · exact absurd (he x (.inl hqx)) hmx
    fin := fun h => by
      have h' : s.cp = .ended ∨ s.cp = .chosen := h
      rw [hcp] at h'; rcases h' with h' | h' <;> cases h'
    post := fun h => by
      have h' : postMark s := h
      unfold postMark at h'; rw [hcp] at h'; rcases h' with h' | h' | h' | h' | h' <;> cases h'
    live := fun z hz => I.live z (hR z hz)
    entnm := fun z hz => (hentS' z hz).elim (I.entnm z) (fun ⟨a, _, _, _, h⟩ => by
      rw [h]; exact I.fwd_fix a)
    oidref := fun r hr a e o he => by
      show s.oid (s.fwdA a) = o
      rcases hL r hr with h | ⟨a', e', o', hf, h⟩
      · exact I.oidref r h a e o he
      · rw [h] at he; cases he; rw [hfwfix]; exact (hnew a' _ _ hf).2.2.2
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

theorem scC (E : EpInv C s) (I : RInv C s) {x f : Nat} {v : Ref} (hcp : s.cp = .trace)
    (hqx : s.q x) (hmx : ¬ s.mark x) : RInv C (scC s x f v) := by
  unfold Binman.scC
  split
  · rename_i h; exact scFB E I hcp hqx hmx (by rw [h.2]; exact h.1)
  · rcopy I

/-- The end of a scan: every field of the object carries the current epoch; mark it and
dequeue it. -/
theorem scE (E : EpInv C s) (I : RInv C s) {x : Nat} (hcp : s.cp = .trace) (hqx : s.q x)
    (hcur : ∀ g, EpGe s.ep (s.fld x g)) :
    RInv C { s with mark := upd s.mark x True, q := upd s.q x False, sc := none } := by
  generalize hs' : ({ s with mark := upd s.mark x True, q := upd s.q x False, sc := none } : St)
    = s'
  have hm : isMark s.ep := E.parity.1 (.inr (.inl hcp))
  have hxR : Rch C s x := Rch.ofEntry (.inl hqx)
  have hmk : ∀ z, s'.mark z ↔ s.mark z ∨ z = x := by
    intro z; subst hs'; show upd s.mark x True z ↔ _; unfold upd; by_cases h : z = x <;> simp [h]
  have hentS' : ∀ y, Entry C s' y → Entry C s y := by
    subst hs'
    rintro y (hq | ⟨c, hc, hb⟩)
    · by_cases h : y = x
      · subst h; simp [upd] at hq
      · exact .inl (by simpa [upd, h] using hq)
    · exact .inr ⟨c, hc, hb⟩
  have hentS : ∀ y, Entry C s y → y = x ∨ Entry C s' y := by
    subst hs'
    rintro y (hq | ⟨c, hc, hb⟩)
    · by_cases h : y = x
      · exact .inl h
      · exact .inr (.inl (by simpa [upd, h] using hq))
    · exact .inr (.inr ⟨c, hc, hb⟩)
  have hR : ∀ y, Rch C s' y → Rch C s y := by
    subst hs'
    exact rch_sub (fun _ => rfl) rfl (fun z hz => Rch.ofEntry (hentS' z hz))
      (fun r a e o hr he => Rch.ofRoot hr he)
  have hL : ∀ r, LRef C s' r → LRef C s r := fun r hr => by
    subst hs'; exact (lref_sub hR rfl hr).elim .inl id
  have hsh : ∀ a, shaded C s a → shaded C s' a := by
    rintro a (h | h)
    · exact .inl ((hmk a).2 (.inl h))
    · rcases hentS a h with rfl | h'
      · exact .inl ((hmk a).2 (.inr rfl))
      · exact .inr h'
  subst hs'
  exact
  { I with
    ok := AllRefs.imp (s := s) I.ok fun r h =>
      RefOK.mono (s := s) rfl rfl (fun _ h => h) (fun _ _ h => h) (fun _ => hsh) rfl
        (fun _ h => h) h
    win := fun r hr => I.win r (hL r hr)
    black := fun _ z hz hmz g => ((hmk z).1 hmz).elim (fun h => I.black hm z (hR z hz) h g)
      (fun h => by subst h; exact hcur g)
    nomark := fun h => by have h' : s.cp = .h1wait := h; rw [hcp] at h'; cases h'
    markL := fun a h => ((hmk a).1 h).elim (I.markL a) (fun e => .inl (e ▸ I.live x hxR))
    cop := fun y b h => by have := (I.cop y b h).1; rw [hcp] at this; cases this
    noent := fun hnm z hz => I.noent hnm z (hentS' z hz)
    r2 := fun h2 => (I.r2 h2).elim .inl (fun ⟨he, hs⟩ =>
      .inr ⟨fun z hz => (hmk z).2 (.inl (he z (hentS' z hz))), hs⟩)
    fin := fun h => by
      have h' : s.cp = .ended ∨ s.cp = .chosen := h
      rw [hcp] at h'; rcases h' with h' | h' <;> cases h'
    post := fun h => by
      have h' : postMark s := h
      unfold postMark at h'; rw [hcp] at h'; rcases h' with h' | h' | h' | h' | h' <;> cases h'
    live := fun z hz => I.live z (hR z hz)
    entnm := fun z hz => I.entnm z (hentS' z hz)
    oidref := fun r hr => I.oidref r (hL r hr)
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

end RInv

end Binman
