import Binman.RFrame

/-! # Group 2: loads, slow paths, heals -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

/-- A reference no older than the mask of a runnable context names a live, unmoved object. -/
theorem cur_of_ge (E : EpInv C s) {t a e : Nat} (hr : s.runs C t) (hle : e ≤ s.ep)
    (hge : s.seen t ≤ e) (hok : TgtOK C s a e) : s.live a ∧ ¬ s.moved a := by
  have h4 := E.seen_ge t hr.1 hr.2.1
  by_cases he : e = s.ep
  · exact ⟨(hok.1 he).1, (hok.1 he).2.1⟩
  · apply hok.2 (by omega)
    have hne : s.seen t ≠ s.ep := by omega
    rcases unflipped E hr hne with h | h <;> simp [h]

/-- The object a load in flight reads is live, unmoved and reachable. -/
theorem src_cur (E : EpInv C s) (I : RInv C s) {t : Nat} {h : Bool} {a f j : Nat} {sr : Ref}
    (hP : (∃ v, s.pc t h = .slow a f j sr v) ∨ (∃ v w, s.pc t h = .heal a f j sr v w)) :
    s.runs C t ∧ s.live a ∧ s.fwdA a = a ∧ Rch C s a := by
  have hr : s.runs C t := E.pend t h (by rcases hP with ⟨v, hp⟩ | ⟨v, w, hp⟩ <;> rw [hp] <;> simp)
  obtain ⟨e, o, hsr, hle, hok, hge, hroot⟩ : ∃ e o, sr = .ptr a e o ∧ EpLe s.ep sr ∧
      RefOK C s sr ∧ EpGe (s.seen t) sr ∧ Root C s sr := by
    rcases hP with ⟨v, hp⟩ | ⟨v, w, hp⟩
    · obtain ⟨e, o, he⟩ := I.psrc.1 t h a f j sr v hp
      exact ⟨e, o, he, (I.le.2.2.2.1 t h a f j sr v hp).1, (I.ok.2.2.2.1 t h a f j sr v hp).1,
        I.fslow t h a f j sr v hp, .inr (.inr (.inl ⟨t, h, a, f, j, sr, v, hr.1, hp, .inl rfl⟩))⟩
    · obtain ⟨e, o, he⟩ := I.psrc.2 t h a f j sr v w hp
      exact ⟨e, o, he, (I.le.2.2.2.2 t h a f j sr v w hp).1,
        (I.ok.2.2.2.2 t h a f j sr v w hp).1, (I.fheal t h a f j sr v w hp).1,
        .inr (.inr (.inr ⟨t, h, a, f, j, sr, v, w, hr.1, hp, .inl rfl⟩))⟩
  subst hsr
  simp only [EpLe, EpGe] at hle hge
  have hlm := cur_of_ge E hr hle hge hok
  have hf := St.fwdA_of_not_moved hlm.2
  have h5 : Rch C s (s.fwdA a) := Rch.ofRoot hroot rfl
  rw [hf] at h5
  exact ⟨hr, hlm.1, hf, h5⟩

namespace RInv

theorem ldSlow (E : EpInv C s) (I : RInv C s) {t : Nat} {h : Bool} {i f j a e o : Nat}
    (hc : s.ctxOK C t h) (hi : ¬ s.deep t i) (hs : s.slot t i = .ptr a e o)
    (hg : ¬ (s.fld a f).good (s.seen t) = true) :
    RInv C { s with pc := upd s.pc t (upd (s.pc t) h (.slow a f j (s.slot t i) (s.fld a f))) } := by
  have hc' := slot_cur E I hc.1 hi hs
  have hrootS : Root C s (s.slot t i) := .inl ⟨t, i, hc.1.1, rfl⟩
  have hvL : LRef C s (s.fld a f) := .inr ⟨a, f, hc'.2.2.1, rfl⟩
  have hPL : ∀ r, PcRef (.slow a f j (s.slot t i) (s.fld a f)) r → LRef C s r := by
    intro r hr; simp only [PcRef] at hr
    rcases hr with rfl | rfl
    · exact .inl hrootS
    · exact hvL
  have hroot' : ∀ r, Root C { s with pc := upd s.pc t (upd (s.pc t) h
      (.slow a f j (s.slot t i) (s.fld a f))) } r → LRef C s r :=
    fun r hr => (root_setPc hr).elim (fun hh => .inl hh)
      (fun hh => hPL r hh.2)
  have hR : ∀ y, Rch C { s with pc := upd s.pc t (upd (s.pc t) h
      (.slow a f j (s.slot t i) (s.fld a f))) } y → Rch C s y := rch_sub (fun _ => rfl) rfl (fun x hx => Rch.ofEntry hx)
    (fun r a e o hr he => Rch.ofLRef (hroot' r hr) he)
  have hL : ∀ r, LRef C { s with pc := upd s.pc t (upd (s.pc t) h
      (.slow a f j (s.slot t i) (s.fld a f))) } r → LRef C s r :=
    fun r hr => (lref_sub hR rfl hr).elim (hroot' r) id
  have hgood : isMark s.ep → s.seen t = s.ep → s.mark a → False :=
    fun hm hseen hma => hg (ld_good E I hc.1 hi hs hm hseen hma f)
  exact
  { I with
    le := AllRefs.setPc I.le rfl rfl rfl rfl (fun r hr => (I.win r (hPL r hr)).1)
    ok := AllRefs.setPc I.ok rfl rfl rfl rfl (fun r hr => by
      simp only [PcRef] at hr
      rcases hr with rfl | rfl
      · exact I.ok.2.1 t i
      · exact I.ok.1 a f)
    win := fun r hr => I.win r (hL r hr)
    fslow := fun u k a' f' j' sr v hp => by
      dsimp only at hp; rw [upd2_eq] at hp; split at hp
      · rename_i hh; obtain ⟨rfl, rfl⟩ := hh; cases hp; exact I.fslot _ i hi
      · exact I.fslow u k a' f' j' sr v hp
    fheal := fun u k a' f' j' sr v w hp => by
      dsimp only at hp; rw [upd2_eq] at hp; split at hp
      · cases hp
      · exact I.fheal u k a' f' j' sr v w hp
    psrc := ⟨fun u k a' f' j' sr v hp => by
        dsimp only at hp; rw [upd2_eq] at hp; split at hp
        · cases hp; exact ⟨e, o, hs⟩
        · exact I.psrc.1 u k a' f' j' sr v hp,
      fun u k a' f' j' sr v w hp => by
        dsimp only at hp; rw [upd2_eq] at hp; split at hp
        · cases hp
        · exact I.psrc.2 u k a' f' j' sr v w hp⟩
    black := fun hm x hx hmx f => I.black hm x (hR x hx) hmx f
    cop := fun x b hcb => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x b hcb
      refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
        AllRefs.setPc c12 rfl rfl rfl rfl (fun r hr => ?_), fun r hr => c13 r (hL r hr),
        fun hb => c14 (hR b hb)⟩
      simp only [PcRef] at hr
      rcases hr with rfl | rfl
      · exact c12.2.1 t i
      · exact c12.1 a f
    r2 := fun h2 => by
      rcases I.r2 h2 with hd | ⟨he, hsl⟩
      · exact .inl hd
      · refine .inr ⟨he, fun u k a' f' j' sr v hp => ?_⟩
        dsimp only at hp; rw [upd2_eq] at hp; split at hp
        · exfalso
          have h2' : s.rstage = 2 := h2
          have hst := E.st2 h2 t hc.1.1
          have hm : isMark s.ep := E.parity.1 (.inr (.inl (E.stage (by omega))))
          have hee : e = s.ep := by have := hc'.2.2.2; omega
          have hok := I.ok.2.1 t i; rw [hs] at hok
          rcases (tgt_cur hok rfl hee).2.2.1 hm with hma | hma
          · exact hgood hm hst.1 hma
          · exact hgood hm hst.1 (he a hma)
        · exact hsl u k a' f' j' sr v hp
    fin := fun hcp => by
      have hcp : s.cp = .ended ∨ s.cp = .chosen := hcp
      have h0 := I.fin hcp
      refine ⟨h0.1, fun u k a' f' j' sr v hp => ?_⟩
      dsimp only at hp; rw [upd2_eq] at hp; split at hp
      · have hm : isMark s.ep := E.parity.1 (by rcases hcp with h | h <;> simp [h])
        have hsd := E.hs (by rcases hcp with h | h <;> simp [h])
        exact hgood hm (E.flipped hcp t hc.1.1).1
          (I.rch_marked hm h0.1 h0.2 (E.flipped hcp) hsd.2 a hc'.2.2.1)
      · exact h0.2 u k a' f' j' sr v hp
    post := fun hp x hx => I.post hp x (hR x hx)
    live := fun x hx => I.live x (hR x hx)
    oidref := fun r hr a e o he => I.oidref r (hL r hr) a e o he
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

theorem ld (E : EpInv C s) (I : RInv C s) {t : Nat} {h : Bool} {i f j a e o : Nat}
    (hc : s.ctxOK C t h) (hi : ¬ s.deep t i) (hs : s.slot t i = .ptr a e o) :
    RInv C (ldSt s t h a f j (s.slot t i)) := by
  unfold ldSt; dsimp only
  split
  · rename_i hg
    have hc' := slot_cur E I hc.1 hi hs
    have hvL : LRef C s (s.fld a f) := .inr ⟨a, f, hc'.2.2.1, rfl⟩
    have hW := I.win _ hvL
    have hv4 : EpGe (s.seen t) (s.fld a f) := by
      have := (good_win hW.2 hW.1 (E.seen_ge t hc.1.1 hc.1.2.1) (E.seen_le t)).mp hg
      cases hv : s.fld a f with
      | null => trivial
      | ptr a' e' o' => simp only [EpGe]; rw [this a' e' o' hv]; exact Nat.le_refl _
    exact I.setSlot rfl (fun _ _ _ he => Rch.ofLRef hvL he)
      (fun a' e' o' he => I.oidref _ hvL a' e' o' he) hW (I.ok.1 a f) hv4
  · rename_i hg
    exact ldSlow E I hc hi hs hg

end RInv

end Binman
