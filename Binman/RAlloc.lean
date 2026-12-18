import Binman.RStore

/-! # Group 2: allocation (fix F4) -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {s : St}

namespace RInv

theorem al (hf4 : D.f4 = true) (E : EpInv C s) (I : RInv C s) {t j b : Nat}
    (hc : s.ctxOK C t false) (hav : s.avail C b) : RInv C (alSt C D s t j b) := by
  have hr := hc.1
  have hcn : s.cpu t < C.nc := hr.2.2.1
  have hbl : ¬ s.live b := hav.1
  have hbev : ¬ s.ev (C.reg b) := hav.2
  have hbR : ¬ Rch C s b := fun h => hbl (I.live b h)
  have hrsb : s.rs b = .untouched := I.rsun b hbev
  have hfb : s.fwdA b = b := by unfold St.fwdA fwdR; rw [hrsb]
  have hbnm : ¬ s.moved b := by rintro ⟨c, hc'⟩; rw [hrsb] at hc'; cases hc'
  -- the components of the new state
  have hlive : (alSt C D s t j b).live = upd s.live b True := rfl
  have hfld : (alSt C D s t j b).fld = upd s.fld b (fun _ => .null) := rfl
  have hoid : (alSt C D s t j b).oid = upd s.oid b s.nid := rfl
  have hslot : (alSt C D s t j b).slot =
      upd s.slot t (upd (s.slot t) j (.ptr b (s.cseen (s.cpu t)) s.nid)) := rfl
  have hmark : (alSt C D s t j b).mark =
      if isMark s.ep ∧ ¬ (isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait) then upd s.mark b True
      else s.mark := rfl
  have hbuf : (alSt C D s t j b).buf = if (isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait) then
      upd s.buf (s.cpu t) (upd (s.buf (s.cpu t)) b True) else s.buf := rfl
  have hcnt : (alSt C D s t j b).cnt = if (isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait) then
      upd s.cnt (s.cpu t) (s.cnt (s.cpu t) + 1) else s.cnt := rfl
  have hlm : ∀ x, s.live x → (alSt C D s t j b).live x := fun x hx => by
    rw [hlive]; by_cases h : x = b
    · subst h; simp [upd]
    · simpa [upd, h] using hx
  have hlb : (alSt C D s t j b).live b := by rw [hlive]; simp [upd]
  have hmk : ∀ x, x ≠ b → (alSt C D s t j b).mark x = s.mark x := fun x hx => by
    rw [hmark]; split
    · simp [upd, hx]
    · rfl
  have hmk' : ∀ x, s.mark x → (alSt C D s t j b).mark x := fun x hx => by
    rw [hmark]; split
    · by_cases h : x = b
      · subst h; simp [upd]
      · simpa [upd, h] using hx
    · exact hx
  have hfx : ∀ x, x ≠ b → (alSt C D s t j b).fld x = s.fld x := fun x hx => by
    rw [hfld]; funext f'; simp [upd, hx]
  have hfbn : ∀ f', (alSt C D s t j b).fld b f' = .null := fun f' => by rw [hfld]; simp [upd]
  have hGc : (isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait) → s.cp = .h1wait := fun h => h.2.2
  have hbufE : ¬ (isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait) → (alSt C D s t j b).buf = s.buf :=
    fun h => by rw [hbuf, ite_eq_right h]
  have hcntE : ¬ (isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait) → (alSt C D s t j b).cnt = s.cnt :=
    fun h => by rw [hcnt, ite_eq_right h]
  have hnG : s.cp ≠ .h1wait → ¬ (isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait) :=
    fun h hG => h hG.2.2
  have hsb : isMark s.ep → shaded C (alSt C D s t j b) b := by
    intro hm
    by_cases hG : isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait
    · exact .inr (.inr ⟨s.cpu t, hcn, by rw [hbuf, ite_eq_left hG, upd_push]; exact .inr ⟨rfl, rfl⟩⟩)
    · exact .inl (by rw [hmark, ite_eq_left ⟨hm, hG⟩]; simp [upd])
  have hentS : ∀ z, Entry C s z → Entry C (alSt C D s t j b) z := by
    intro z hz
    rcases hz with hq | ⟨c', hc', hb⟩
    · exact .inl hq
    · refine .inr ⟨c', hc', ?_⟩
      rw [hbuf]; split
      · rw [upd_push]; exact .inl hb
      · exact hb
  have hent : ∀ z, Entry C (alSt C D s t j b) z → Entry C s z ∨ z = b := by
    intro z hz
    rcases hz with hq | ⟨c', hc', hb⟩
    · exact .inl (.inl hq)
    · rw [hbuf] at hb; split at hb
      · rw [upd_push] at hb
        rcases hb with hb | ⟨_, hz⟩
        · exact .inl (.inr ⟨c', hc', hb⟩)
        · exact .inr hz
      · exact .inl (.inr ⟨c', hc', hb⟩)
  have hroot' : ∀ r, Root C (alSt C D s t j b) r →
      Root C s r ∨ r = .ptr b (s.cseen (s.cpu t)) s.nid := by
    intro r hr'
    rcases hr' with ⟨u, k, hu, h'⟩ | h' | h' | h'
    · rw [hslot, upd2_eq] at h'; split at h'
      · exact .inr h'.symm
      · exact .inl (.inl ⟨u, k, hu, h'⟩)
    · exact .inl (.inr (.inl h'))
    · exact .inl (.inr (.inr (.inl h')))
    · exact .inl (.inr (.inr (.inr h')))
  have hR : ∀ y, Rch C (alSt C D s t j b) y → Rch C s y ∨ y = b := by
    intro y hy
    refine rch_mono (s := s) (fun z => z = b) ?_ ?_ ?_ y hy
    · intro r a' e' o' hr' he
      rcases hroot' r hr' with h' | h'
      · exact .inl (Rch.ofRoot h' he)
      · rw [h'] at he; cases he; exact .inr hfb
    · intro x hx
      rcases hent x hx with h' | h'
      · exact .inl (Rch.ofEntry h')
      · exact .inr h'
    · intro x f' a' e' o' hx hf
      rcases hx with hx | hx
      · have hxb : x ≠ b := fun h' => hbR (h' ▸ hx)
        rw [hfx x hxb] at hf
        exact .inl (RchG.fld x f' a' e' o' hx hf)
      · subst hx; rw [hfbn] at hf; cases hf
  have hL : ∀ r, LRef C (alSt C D s t j b) r →
      LRef C s r ∨ r = .ptr b (s.cseen (s.cpu t)) s.nid ∨ r = .null := by
    intro r hr'
    rcases hr' with h' | ⟨x, f', hx, hf⟩
    · rcases hroot' r h' with h'' | h''
      · exact .inl (.inl h'')
      · exact .inr (.inl h'')
    · rcases hR x hx with hx | hx
      · have hxb : x ≠ b := fun h' => hbR (h' ▸ hx)
        rw [hfx x hxb] at hf
        exact .inl (.inr ⟨x, f', hx, hf⟩)
      · subst hx; rw [hfbn] at hf; exact .inr (.inr hf.symm)
  have hAll : ∀ Q : Ref → Prop, AllRefs s Q → Q (.ptr b (s.cseen (s.cpu t)) s.nid) → Q .null →
      AllRefs (alSt C D s t j b) Q := by
    intro Q hA hN h0
    refine ⟨fun x f' => ?_, fun u k => ?_, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
    · by_cases hxb : x = b
      · subst hxb; rw [hfbn]; exact h0
      · rw [hfx x hxb]; exact hA.1 x f'
    · rw [hslot, upd2_eq]; split
      · exact hN
      · exact hA.2.1 u k
  have hmono : ∀ r, RefOK C s r → RefOK C (alSt C D s t j b) r := fun r h' =>
    RefOK.mono (s := s) (s' := alSt C D s t j b) rfl rfl hlm (fun _ _ hm => hm)
      (fun _ z hz => hz.elim (fun hm => .inl (hmk' z hm)) (fun he => .inr (hentS z he))) rfl
      (fun _ hpn => hpn) h'
  have hNok : RefOK C (alSt C D s t j b) (.ptr b (s.cseen (s.cpu t)) s.nid) :=
    ⟨fun _ => ⟨hlb, hbnm, hsb, fun _ hev => absurd hev hbev⟩, fun _ _ => ⟨hlb, hbnm⟩⟩
  have hcs := E.cseen_le (s.cpu t)
  have hcg := E.cseen_ge (s.cpu t) hcn
  have hseen : s.seen t = s.cseen (s.cpu t) := hr.2.2.2
  have hbnR : ∀ a', Rch C s a' → a' ≠ b := fun a' ha h' => hbR (h' ▸ ha)
  have hnoent : ¬ isMark (alSt C D s t j b).ep → ∀ x, ¬ Entry C (alSt C D s t j b) x := by
    intro hnm x hx
    have hnm' : ¬ isMark s.ep := hnm
    have hbE := hbufE (fun h => hnm' h.1)
    rcases hx with hq | ⟨c', hc', hb⟩
    · exact I.noent hnm' x (.inl hq)
    · rw [hbE] at hb; exact I.noent hnm' x (.inr ⟨c', hc', hb⟩)
  have hmarkL : ∀ a, (alSt C D s t j b).mark a → (alSt C D s t j b).live a ∨
      (¬ isMark (alSt C D s t j b).ep ∧ ¬ (alSt C D s t j b).ev (C.reg a)) := by
    intro a ha
    rw [hmark] at ha
    by_cases hab : a = b
    · subst hab; exact .inl hlb
    · have ha' : s.mark a := by split at ha <;> simp_all [upd]
      exact (I.markL a ha').elim (fun h => .inl (hlm a h)) .inr
  exact
  { I with
    noent := hnoent
    markL := hmarkL
    le := hAll _ I.le (show s.cseen (s.cpu t) ≤ s.ep from hcs) trivial
    ok := hAll _ (AllRefs.imp (s := s) I.ok hmono) hNok trivial
    win := fun r hr' => by
      rcases hL r hr' with h' | h' | h'
      · exact I.win r h'
      · subst h'
        refine ⟨hcs, ?_⟩
        show lowW s.ep ≤ s.cseen (s.cpu t)
        unfold lowW; split <;> omega
      · subst h'; exact ⟨trivial, trivial⟩
    fslot := fun u k hd => by
      show EpGe (s.seen u) ((alSt C D s t j b).slot u k)
      rw [hslot, upd2_eq]; split
      · rename_i hh; obtain ⟨rfl, rfl⟩ := hh
        show s.seen _ ≤ s.cseen (s.cpu _); omega
      · exact I.fslot u k hd
    black := fun hm x hx hmx f' => by
      rcases hR x hx with hx | hx
      · have hxb := hbnR x hx
        rw [hmk x hxb] at hmx
        show EpGe s.ep ((alSt C D s t j b).fld x f')
        rw [hfx x hxb]; exact I.black hm x hx hmx f'
      · show EpGe s.ep ((alSt C D s t j b).fld x f'); rw [hx, hfbn]; trivial
    nomark := fun hcp x => by
      have hcp : s.cp = .h1wait := hcp
      have hm : isMark s.ep := E.parity.1 (.inl hcp)
      show ¬ (alSt C D s t j b).mark x
      rw [hmark, ite_eq_right (fun h => h.2 ⟨hm, hf4, hcp⟩)]
      exact I.nomark hcp x
    mvd := fun a' b' hb' => by
      obtain ⟨m1, m2, m3, m4⟩ := I.mvd a' b' hb'
      have ha : a' ≠ b := fun h' => hbl (h' ▸ m1)
      have hb2 : b' ≠ b := fun h' => hbl (h' ▸ m2)
      refine ⟨hlm a' m1, hlm b' m2, m3, ?_⟩
      show upd s.oid b s.nid b' = upd s.oid b s.nid a'
      simp [upd, ha, hb2, m4]
    cop := fun x' b'' hcb => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x' b'' hcb
      have hx : x' ≠ b := fun h' => hbl (h' ▸ c3)
      have hb2 : b'' ≠ b := fun h' => hbl (h' ▸ c4)
      refine ⟨c1, c2, hlm x' c3, hlm b'' c4, c5, ?_, hmk' b'' c7, c8, fun hu => ?_, c10, c11,
        hAll _ c12 (fun e' o' he => by cases he; exact absurd rfl hb2) (fun _ _ he => by cases he),
        fun r hr' e' o' => ?_, fun hb' => ?_⟩
      · show upd s.oid b s.nid b'' = upd s.oid b s.nid x'
        simp [upd, hx, hb2, c6]
      · rw [hfx b'' hb2, hfx x' hx]; exact c9 hu
      · rcases hL r hr' with h' | h' | h'
        · exact c13 r h' e' o'
        · subst h'; intro he; cases he; exact hb2 rfl
        · subst h'; intro he; cases he
      · rcases hR b'' hb' with h' | h'
        · exact c14 h'
        · exact hb2 h'
    r1 := fun h1 => by
      have h1' : s.rstage = 1 := h1
      have hG := hnG (by rw [E.stage (by omega)]; decide)
      have := I.r1 h1'
      refine ⟨this.1, fun c' hc' => ?_⟩
      rw [hbufE hG, hcntE hG]; exact this.2 c' hc'
    rmono := fun h0 => by
      have h0' : s.rstage ≠ 0 := h0
      have hG := hnG (by rw [E.stage h0']; decide)
      rw [hcntE hG]; exact I.rmono h0'
    r2 := fun h2 => by
      have h2' : s.rstage = 2 := h2
      have hG := hnG (by rw [E.stage (by omega)]; decide)
      rcases I.r2 h2' with hd | ⟨he, hs⟩
      · left; show dirty C (alSt C D s t j b); unfold dirty; rw [hcntE hG]; exact hd
      · refine .inr ⟨fun z hz => ?_, hs⟩
        unfold Entry at hz; rw [hbufE hG] at hz
        exact hmk' z (he z hz)
    fin := fun hcp => by
      have hcp : s.cp = .ended ∨ s.cp = .chosen := hcp
      have hG := hnG (by rcases hcp with h | h <;> rw [h] <;> decide)
      have h0 := I.fin hcp
      refine ⟨fun z hz => ?_, h0.2⟩
      unfold Entry at hz; rw [hbufE hG] at hz
      exact hmk' z (h0.1 z hz)
    post := fun hpm x hx => by
      rcases hR x hx with hx | hx
      · rcases I.post hpm x hx with h' | h'
        · exact .inl (hmk' x h')
        · right; show upd s.young (C.reg b) True (C.reg x)
          by_cases hh : C.reg x = C.reg b
          · rw [hh]; simp [upd]
          · simpa [upd, hh] using h'
      · subst hx; right; show upd s.young (C.reg x) True (C.reg x); simp [upd]
    live := fun x hx => by
      rcases hR x hx with hx | hx
      · exact hlm x (I.live x hx)
      · subst hx; exact hlb
    entnm := fun z hz => by
      rcases hent z hz with h' | h'
      · exact I.entnm z h'
      · subst h'; exact hbnm
    oidlt := fun a' ha => by
      show upd s.oid b s.nid a' < s.nid + 1
      by_cases hh : a' = b
      · subst hh; simp [upd]
      · have : s.live a' := by rw [hlive] at ha; simpa [upd, hh] using ha
        have := I.oidlt a' this
        simp [upd, hh]; omega
    oidref := fun r hr' a' e' o' he => by
      show upd s.oid b s.nid (s.fwdA a') = o'
      rcases hL r hr' with h' | h' | h'
      · have := Rch.ofLRef h' he
        simp [upd, hbnR _ this]; exact I.oidref r h' a' e' o' he
      · rw [h'] at he; cases he; rw [hfb]; simp [upd]
      · rw [h'] at he; cases he
    oidinj := fun a1 a2 ha1 ha2 hoe => by
      have hoe : upd s.oid b s.nid a1 = upd s.oid b s.nid a2 := hoe
      rcases hR a1 ha1 with h1 | h1 <;> rcases hR a2 ha2 with h2 | h2
      · have n1 := hbnR a1 h1; have n2 := hbnR a2 h2
        simp [upd, n1, n2] at hoe; exact I.oidinj a1 a2 h1 h2 hoe
      · subst h2; have n1 := hbnR a1 h1
        have := I.oidlt a1 (I.live a1 h1)
        simp [upd, n1] at hoe; omega
      · subst h1; have n2 := hbnR a2 h2
        have := I.oidlt a2 (I.live a2 h2)
        simp [upd, n2] at hoe; omega
      · rw [h1, h2] }

end RInv

end Binman
