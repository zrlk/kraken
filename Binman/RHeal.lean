import Binman.RLoad

/-! # Group 2: the slow path (variant (a)) and the heal -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

theorem lowW_le (e : Nat) : lowW e ≤ e := by unfold lowW; split <;> omega

namespace RInv

theorem sl (E : EpInv C s) (I : RInv C s) {t : Nat} {h : Bool} {a f j : Nat} {sr : Ref}
    {x e o : Nat} (hp : s.pc t h = .slow a f j sr (.ptr x e o)) :
    RInv C (slSt C s t h a f j sr x e o) := by
  have hr : s.runs C t := E.pend t h (by rw [hp]; simp)
  have hcn : s.cpu t < C.nc := hr.2.2.1
  have hvroot : Root C s (.ptr x e o) :=
    .inr (.inr (.inl ⟨t, h, a, f, j, sr, _, hr.1, hp, .inr rfl⟩))
  have hsroot : Root C s sr := .inr (.inr (.inl ⟨t, h, a, f, j, sr, _, hr.1, hp, .inl rfl⟩))
  have hy : Rch C s (s.fwdA x) := Rch.ofRoot hvroot rfl
  have hyl := I.live _ hy
  have hyf := I.fwd_fix x
  have hyy : s.fwdA (s.fwdA x) = s.fwdA x := St.fwdA_of_not_moved hyf
  have hO : s.oid (s.fwdA x) = o := I.oidref _ (.inl hvroot) x e o rfl
  have hrs : (slSt C s t h a f j sr x e o).rs =
      if (¬ isMark s.ep ∧ s.ev (C.reg x) ∧ s.rs x = .untouched) then upd s.rs x .pinned
      else s.rs := rfl
  have hpc : (slSt C s t h a f j sr x e o).pc = upd s.pc t (upd (s.pc t) h
      (.heal a f j sr (.ptr x e o) (.ptr (s.fwdA x) s.ep o))) := rfl
  have hbuf : (slSt C s t h a f j sr x e o).buf = if isMark s.ep then
      upd s.buf (s.cpu t) (upd (s.buf (s.cpu t)) (s.fwdA x) True) else s.buf := rfl
  have hcnt : (slSt C s t h a f j sr x e o).cnt = if isMark s.ep then
      upd s.cnt (s.cpu t) (s.cnt (s.cpu t) + 1) else s.cnt := rfl
  have hr0 : (slSt C s t h a f j sr x e o).r0 = s.r0 := rfl
  have hps : PinStep C s.ev s.rs (slSt C s t h a f j sr x e o).rs := by
    intro a'
    rw [hrs]; split
    · rename_i hc
      by_cases ha : a' = x
      · subst ha; right; exact ⟨hc.2.2, by simp [upd], hc.2.1⟩
      · left; simp [upd, ha]
    · left; rfl
  have hfw : ∀ a', (slSt C s t h a f j sr x e o).fwdA a' = s.fwdA a' := fun a' => hps.fwd a'
  have hsame : ∀ c', ¬ (c' = s.cpu t ∧ isMark s.ep) →
      (slSt C s t h a f j sr x e o).buf c' = s.buf c' ∧
      (slSt C s t h a f j sr x e o).cnt c' = s.cnt c' := by
    intro c' hn; rw [hbuf, hcnt]; split
    · rename_i hm
      have hcc : c' ≠ s.cpu t := fun h' => hn ⟨h', hm⟩
      simp [upd, hcc]
    · exact ⟨rfl, rfl⟩
  have hbump : isMark s.ep → (slSt C s t h a f j sr x e o).cnt (s.cpu t) = s.cnt (s.cpu t) + 1 :=
    fun hm => by rw [hcnt, ite_eq_left hm]; simp [upd]
  have hent : ∀ z, Entry C (slSt C s t h a f j sr x e o) z →
      Entry C s z ∨ (isMark s.ep ∧ z = s.fwdA x) := by
    intro z hz
    rcases hz with hq | ⟨c', hc', hb⟩
    · exact .inl (.inl hq)
    · rw [hbuf] at hb; split at hb
      · rename_i hm; rw [upd_push] at hb
        rcases hb with hb | ⟨_, hz⟩
        · exact .inl (.inr ⟨c', hc', hb⟩)
        · exact .inr ⟨hm, hz⟩
      · exact .inl (.inr ⟨c', hc', hb⟩)
  have hentS : ∀ z, Entry C s z → Entry C (slSt C s t h a f j sr x e o) z := by
    intro z hz
    rcases hz with hq | ⟨c', hc', hb⟩
    · exact .inl hq
    · refine .inr ⟨c', hc', ?_⟩
      rw [hbuf]; split
      · rw [upd_push]; exact .inl hb
      · exact hb
  have hentY : isMark s.ep → Entry C (slSt C s t h a f j sr x e o) (s.fwdA x) := fun hm =>
    .inr ⟨s.cpu t, hcn, by rw [hbuf, ite_eq_left hm, upd_push]; exact .inr ⟨rfl, rfl⟩⟩
  have hroot' : ∀ r, Root C (slSt C s t h a f j sr x e o) r →
      Root C s r ∨ r = .ptr (s.fwdA x) s.ep o := by
    intro r hr'
    rcases root_pc (s := s) (s' := slSt C s t h a f j sr x e o) (t := t) (h := h)
      (P := .heal a f j sr (.ptr x e o) (.ptr (s.fwdA x) s.ep o)) rfl rfl hpc hr' with h' | h'
    · exact .inl h'
    · rcases h'.2 with rfl | rfl
      · exact .inl hsroot
      · exact .inr rfl
  have hR : ∀ y, Rch C (slSt C s t h a f j sr x e o) y → Rch C s y :=
    rch_sub hfw rfl
      (fun z hz => by
        rcases hent z hz with h' | ⟨_, rfl⟩
        · exact Rch.ofEntry h'
        · exact hy)
      (fun r a' e' o' hr' he => by
        rcases hroot' r hr' with h' | rfl
        · exact Rch.ofRoot h' he
        · cases he; rw [hyy]; exact hy)
  have hL : ∀ r, LRef C (slSt C s t h a f j sr x e o) r →
      LRef C s r ∨ r = .ptr (s.fwdA x) s.ep o := fun r hr' =>
    (lref_sub hR rfl hr').elim (fun h' => (hroot' r h').elim (fun h'' => .inl (.inl h'')) .inr)
      .inl
  have hmono : ∀ r, RefOK C s r → RefOK C (slSt C s t h a f j sr x e o) r := fun r h' =>
    RefOK.mono (s := s) (s' := slSt C s t h a f j sr x e o) rfl rfl (fun _ h => h) (fun _ _ hm => hps.moved hm)
      (fun _ z hz => hz.elim .inl (fun he => .inr (hentS z he))) rfl
      (fun _ hpn => hps.pinned hpn) h'
  have hWok : RefOK C (slSt C s t h a f j sr x e o) (.ptr (s.fwdA x) s.ep o) := by
    refine ⟨fun _ => ⟨hyl, fun ⟨b, hb⟩ => hyf ⟨b, hps.moved hb⟩, fun hm => .inr (hentY hm),
      fun hm hev => ?_⟩, fun he => absurd (show s.ep + 1 = s.ep from he) (by omega)⟩
    by_cases hxm : ∃ b, s.rs x = .moved b
    · obtain ⟨b, hb⟩ := hxm
      have hfx : s.fwdA x = b := by unfold St.fwdA fwdR; rw [hb]
      rw [hfx] at hev; exact absurd hev (I.mvd x b hb).2.2.1
    · have hfx : s.fwdA x = x := St.fwdA_of_not_moved hxm
      rw [hfx] at hev ⊢
      cases hrx : s.rs x with
      | untouched => rw [hrs, ite_eq_left ⟨hm, hev, hrx⟩]; simp [upd]
      | pinned => exact hps.pinned hrx
      | moved b => exact absurd ⟨b, hrx⟩ hxm
  exact
  { I with
    le := AllRefs.setPc I.le rfl rfl rfl hpc (fun r hr' => by
      rcases hr' with rfl | rfl
      · exact (I.le.2.2.2.1 t h a f j _ _ hp).1
      · exact Nat.le_refl _)
    ok := AllRefs.setPc (AllRefs.imp (s := s) I.ok hmono) rfl rfl rfl hpc (fun r hr' => by
      rcases hr' with rfl | rfl
      · exact hmono _ (I.ok.2.2.2.1 t h a f j _ _ hp).1
      · exact hWok)
    win := fun r hr' => (hL r hr').elim (I.win r) (fun h' => by
      subst h'; exact ⟨Nat.le_refl _, lowW_le _⟩)
    fslow := fun u k a' f' j' sr' v hp' => by
      rw [hpc, upd2_eq] at hp'; split at hp'
      · cases hp'
      · exact I.fslow u k a' f' j' sr' v hp'
    fheal := fun u k a' f' j' sr' v w hp' => by
      rw [hpc, upd2_eq] at hp'; split at hp'
      · rename_i hh; obtain ⟨rfl, rfl⟩ := hh; cases hp'
        exact ⟨I.fslow _ _ a f j sr _ hp, E.seen_le _⟩
      · exact I.fheal u k a' f' j' sr' v w hp'
    psrc := ⟨fun u k a' f' j' sr' v hp' => by
        rw [hpc, upd2_eq] at hp'; split at hp'
        · cases hp'
        · exact I.psrc.1 u k a' f' j' sr' v hp',
      fun u k a' f' j' sr' v w hp' => by
        rw [hpc, upd2_eq] at hp'; split at hp'
        · rename_i hh; obtain ⟨rfl, rfl⟩ := hh; cases hp'
          exact I.psrc.1 _ _ a f j sr _ hp
        · exact I.psrc.2 u k a' f' j' sr' v w hp'⟩
    black := fun hm z hz hmz f' => I.black hm z (hR z hz) hmz f'
    rsun := fun a' hn => by rw [hps.ev_of_ne hn]; exact I.rsun a' hn
    mvd := fun a' b hb => I.mvd a' b (hps.moved hb)
    copmv := fun x' b hb a' hm => I.copmv x' b hb a' (hps.moved hm)
    noent := fun hnm z hz => (hent z hz).elim (I.noent hnm z) (fun h' => hnm h'.1)
    cop := fun x' b hcb => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x' b hcb
      have hyb : s.fwdA x ≠ b := fun h' => c14 (h' ▸ hy)
      refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, fun hu => c9 (hps.untouched hu), c10, c11,
        AllRefs.setPc c12 rfl rfl rfl hpc (fun r hr' => ?_), fun r hr' e' o' => ?_,
        fun hb' => c14 (hR b hb')⟩
      · rcases hr' with rfl | rfl
        · exact (c12.2.2.2.1 t h a f j _ _ hp).1
        · intro e' o' he; cases he; exact absurd rfl hyb
      · rcases hL r hr' with h' | rfl
        · exact c13 r h' e' o'
        · intro he; cases he; exact hyb rfl
    r1 := fun h1 => by
      have h1' : s.rstage = 1 := h1
      have r1 := I.r1 h1'
      have rm := I.rmono (by omega)
      refine ⟨r1.1, fun c' hc' => ?_⟩
      by_cases hcc : c' = s.cpu t ∧ isMark s.ep
      · right; rw [hcc.1, hbump hcc.2]
        show s.cnt (s.cpu t) + 1 ≠ s.r0 (s.cpu t); have := rm.1 (s.cpu t); omega
      · rw [(hsame c' hcc).1, (hsame c' hcc).2]; exact r1.2 c' hc'
    rmono := fun h0 => by
      have rm := I.rmono h0
      refine ⟨fun c' => ?_, rm.2⟩
      by_cases hcc : c' = s.cpu t ∧ isMark s.ep
      · rw [hcc.1, hbump hcc.2]; show s.r0 (s.cpu t) ≤ s.cnt (s.cpu t) + 1
        have := rm.1 (s.cpu t); omega
      · rw [(hsame c' hcc).2]; exact rm.1 c'
    r2 := fun h2 => by
      have h2' : s.rstage = 2 := h2
      have hm : isMark s.ep := E.parity.1 (.inr (.inl (E.stage (by omega))))
      refine .inl (.inl ⟨s.cpu t, hcn, ?_⟩)
      rw [hbump hm]
      show s.cnt (s.cpu t) + 1 ≠ s.r0 (s.cpu t); have := (I.rmono (by omega)).1 (s.cpu t); omega
    fin := fun hcp => absurd hp ((I.fin hcp).2 t h a f j sr _)
    post := fun hpm z hz => I.post hpm z (hR z hz)
    live := fun z hz => I.live z (hR z hz)
    entnm := fun z hz => by
      rcases hent z hz with h' | ⟨_, rfl⟩
      · exact fun ⟨b, hb⟩ => I.entnm z h' ⟨b, hps.moved hb⟩
      · exact fun ⟨b, hb⟩ => hyf ⟨b, hps.moved hb⟩
    oidref := fun r hr' a' e' o' he => by
      rw [hfw]
      rcases hL r hr' with h' | rfl
      · exact I.oidref r h' a' e' o' he
      · cases he; rw [hyy]; exact hO
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

end RInv

end Binman
