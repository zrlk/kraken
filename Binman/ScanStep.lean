import Binman.RScan

/-! # Invariant group 3 is preserved by every step -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-- The facts recorded for the collector's field read in flight. -/
def CrOK (C : Cfg) (s : St) (x f : Nat) (v : Ref) : Prop :=
  f < C.nf ∧ ¬ s.sd f ∧ (s.fld x f = v ∨ EpGe s.ep (s.fld x f)) ∧
    (v.good s.ep = true → EpGe s.ep v) ∧ ∀ a e o, v = .ptr a e o → s.live a

/-- A step that writes only current references into fields keeps the scan facts. -/
theorem scan_write {s s' : St} (S : ScanInv C s) (hfn : ∀ x f, C.nf ≤ f → s'.fld x f = .null)
    (hvs : ∀ t h a f j sr v, s'.pc t h = .slow a f j sr v → v ≠ .null)
    (hvh : ∀ t h a f j sr v w, s'.pc t h = .heal a f j sr v w → v ≠ .null) (hsc : s'.sc = s.sc) (hsd : s'.sd = s.sd) (hcp : s'.cp = s.cp)
    (hep : s'.ep = s.ep) (hcr : s'.cr = s.cr) (hl : ∀ a, s.live a → s'.live a)
    (hscan : ∀ x, s.sc = some x → s'.q x ∧ ¬ s'.mark x)
    (hw : ∀ x f, s.sc = some x → s'.fld x f = s.fld x f ∨ EpGe s.ep (s'.fld x f)) :
    ScanInv C s' := by
  refine ⟨hfn, hvs, hvh, fun x hx => ?_,
    fun h => by rw [hsc] at h; rw [hcr]; exact S.crn h⟩
  rw [hsc] at hx
  obtain ⟨hc, _, _, hd, hcrk⟩ := S.scan x hx
  refine ⟨by rw [hcp]; exact hc, (hscan x hx).1, (hscan x hx).2, fun f hf => ?_,
    fun f v hv => ?_⟩
  · rw [hsd] at hf; rw [hep]
    rcases hw x f hx with h | h
    · rw [h]; exact hd f hf
    · exact h
  · rw [hcr] at hv
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcrk f v hv
    refine ⟨h1, by rw [hsd]; exact h2, ?_, by rw [hep]; exact h4,
      fun a e o he => hl a (h5 a e o he)⟩
    rw [hep]
    rcases hw x f hx with h | h
    · rw [h]; exact h3
    · exact .inr h

/-- Allocation keeps the scan facts. -/
theorem ScanInv.al {s : St} (I : RInv C s) (S : ScanInv C s) {t j b : Nat} (hav : s.avail C b) :
    ScanInv C (alSt C D s t j b) := by
  have hyb : ∀ y, s.sc = some y → y ≠ b := fun y hy h =>
    hav.1 (h ▸ I.live y (Rch.ofEntry (.inl (S.scan y hy).2.1)))
  refine scan_write S (fun z g hg => ?_) S.vslow S.vheal rfl rfl rfl rfl rfl
    (fun a h => by show upd s.live b True a; unfold upd; split; trivial; exact h)
    (fun y hy => ⟨(S.scan y hy).2.1, ?_⟩) (fun y g hy => ?_)
  · show (upd s.fld b (fun _ => .null)) z g = _
    unfold upd; split
    · rfl
    · exact S.fnull _ _ hg
  · show ¬ (alSt C D s t j b).mark y
    simp only [alSt]; split
    · rw [upd_ne _ _ (hyb y hy)]; exact (S.scan y hy).2.2.1
    · exact (S.scan y hy).2.2.1
  · left; show (upd s.fld b (fun _ => .null)) y g = _
    rw [upd_ne _ _ (hyb y hy)]

theorem ScanInv.step {s s' : St} {l : Lbl} (E : EpInv C s) (I : RInv C s) (S : ScanInv C s)
    (hst : Step C D s l s') : ScanInv C s' := by
  have hseen : s.cp = .trace → ∀ t, s.runs C t → s.seen t = s.ep := fun hcp t hr =>
    (E.hs (.inl hcp)).1 t hr.1 hr.2.1
  have hnt : ∀ {c : CP}, s.cp = c → c ≠ .trace → s.sc = none := fun h hc =>
    S.none_of (by rw [h]; exact hc)
  have hfr : ∀ {s' : St}, s'.fld = s.fld → s'.pc = s.pc → s'.sc = s.sc → s'.sd = s.sd →
      s'.cp = s.cp → s'.ep = s.ep → s'.mark = s.mark → (∀ x, s.q x → s'.q x) → s'.cr = s.cr →
      s'.live = s.live → ScanInv C s' := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    S.frame h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun a h => by rw [h10]; exact h)
  cases hst with
  | ld t h i f j a e o hc _ _ _ =>
    unfold ldSt; dsimp only; split
    · exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
    · rename_i hng
      refine ⟨S.fnull, ?_, ?_, S.scan, S.crn⟩
      · intro u k a' f' j' sr' v' hp
        dsimp only at hp; rw [upd2_eq] at hp
        split at hp
        · simp only [Pc.slow.injEq] at hp
          obtain ⟨-, -, -, -, rfl⟩ := hp
          intro hv; rw [hv] at hng; exact hng rfl
        · exact S.vslow _ _ _ _ _ _ _ hp
      · intro u k a' f' j' sr' v' w' hp
        dsimp only at hp; rw [upd2_eq] at hp
        split at hp
        · cases hp
        · exact S.vheal _ _ _ _ _ _ _ _ hp
  | sl t h a f j sr x e o hp =>
    refine ⟨S.fnull, ?_, ?_, S.scan, S.crn⟩
    · intro u k a' f' j' sr' v' hp'
      simp only [slSt] at hp'
      rw [upd2_eq] at hp'
      split at hp'
      · cases hp'
      · exact S.vslow _ _ _ _ _ _ _ hp'
    · intro u k a' f' j' sr' v' w' hp'
      simp only [slSt] at hp'
      rw [upd2_eq] at hp'
      split at hp'
      · simp only [Pc.heal.injEq] at hp'
        obtain ⟨-, -, -, -, rfl, -⟩ := hp'
        intro h; cases h
      · exact S.vheal _ _ _ _ _ _ _ _ hp'
  | hl t h a f j sr v w hp =>
    have hfl : ∀ z g, (hlSt s t h a f j v w).fld z g =
        if s.fld a f = v ∧ z = a ∧ g = f then w else s.fld z g := by
      intro z g
      simp only [hlSt]
      split
      · rename_i heq; rw [upd2_eq]; by_cases h1 : z = a ∧ g = f <;> simp [h1, heq]
      · rename_i hne; simp [hne]
    have hvs : ∀ u k a' f' j' sr' v', (hlSt s t h a f j v w).pc u k = .slow a' f' j' sr' v' →
        v' ≠ .null := by
      intro u k a' f' j' sr' v' hp'
      simp only [hlSt] at hp'
      rw [upd2_eq] at hp'
      split at hp'
      · cases hp'
      · exact S.vslow _ _ _ _ _ _ _ hp'
    have hvh : ∀ u k a' f' j' sr' v' w', (hlSt s t h a f j v w).pc u k =
        .heal a' f' j' sr' v' w' → v' ≠ .null := by
      intro u k a' f' j' sr' v' w' hp'
      simp only [hlSt] at hp'
      rw [upd2_eq] at hp'
      split at hp'
      · cases hp'
      · exact S.vheal _ _ _ _ _ _ _ _ hp'
    exact scan_write (s' := hlSt s t h a f j v w) S (fun z g hg => by
        rw [hfl]
        split
        · rename_i hh; obtain ⟨heq, rfl, rfl⟩ := hh
          exact absurd (heq.symm.trans (S.fnull _ _ hg)) (S.vheal t h _ _ j sr v w hp)
        · exact S.fnull _ _ hg) hvs hvh rfl rfl rfl rfl rfl (fun _ h => h)
      (fun x hx => (S.scan x hx).2.1 |> fun hq => ⟨hq, (S.scan x hx).2.2.1⟩)
      (fun x g hx => by
        rw [hfl]
        split
        · right
          have hr := E.pend t h (by rw [hp]; simp)
          have := (I.fheal t h a f j sr v w hp).2
          rwa [hseen (S.scan x hx).1 t hr] at this
        · left; rfl)
  | st t h i f j a e o hc _ hj _ hf =>
    have hfl : ∀ z g, (upd s.fld a (upd (s.fld a) f (s.slot t j))) z g =
        if z = a ∧ g = f then s.slot t j else s.fld z g := fun z g => upd2_eq _ _ _ _ _ _
    refine scan_write S (fun z g hg => ?_) S.vslow S.vheal rfl rfl rfl rfl rfl (fun _ h => h)
      (fun x hx => ⟨(S.scan x hx).2.1, (S.scan x hx).2.2.1⟩) (fun x g hx => ?_)
    · show (upd s.fld a (upd (s.fld a) f (s.slot t j))) z g = _
      rw [hfl, ite_eq_right (fun h => by omega)]; exact S.fnull _ _ hg
    · by_cases hh : x = a ∧ g = f
      · right
        show EpGe s.ep ((upd s.fld a (upd (s.fld a) f (s.slot t j))) x g)
        rw [hfl, ite_eq_left hh]
        have := I.fslot t j hj; rwa [hseen (S.scan x hx).1 t hc.1] at this
      · left
        show (upd s.fld a (upd (s.fld a) f (s.slot t j))) x g = _
        rw [hfl, ite_eq_right hh]
  | mv => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | nul => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | al t j b hc _ hav _ => exact ScanInv.al I S hav
  | rc => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | rb => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | frT => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | frC => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => .inl h) rfl rfl
  | ck =>
    exact hfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ h => by simpa using h) (by simp) (by simp)
  | cAck =>
    exact hfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ h => by simpa using h) (by simp) (by simp)
  | pk => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | res =>
    dsimp only; split
    · exact hfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun _ h => by simpa using h) (by simp) (by simp)
    · exact hfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun _ h => by simpa using h) (by simp) (by simp)
  | mg => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | pkP t k e o hc hd hnf hk =>
    have hfl : ∀ z g, (pkPSt C s t).fld z g = if z = C.tid t then s.slot t g else s.fld z g := by
      intro z g; show upd s.fld (C.tid t) (s.slot t) z g = _; unfold upd; split <;> rfl
    refine scan_write S (fun z g hg => ?_) S.vslow S.vheal rfl rfl rfl rfl rfl (fun _ h => h)
      (fun x hx => ⟨(S.scan x hx).2.1, (S.scan x hx).2.2.1⟩) (fun x g hx => ?_)
    · rw [hfl]; split
      · exact hnf g hg
      · exact S.fnull _ _ hg
    · by_cases hxa : x = C.tid t
      · right; rw [hfl, ite_eq_left hxa]
        have := I.fslot t g (hd g); rwa [hseen (S.scan x hx).1 t hc.1] at this
      · left; rw [hfl, ite_eq_right hxa]
  | wk => exact S.frame rfl rfl rfl rfl rfl rfl rfl (fun _ h => .inl h) rfl (fun _ h => h)
  | sp t u c j A arg hc _ _ _ _ _ hav _ =>
    exact (ScanInv.al (D := D) (t := t) (j := j) I S hav).frame (s' := spSt _ t u c A arg) rfl rfl
      rfl rfl rfl rfl rfl (fun _ h => h) rfl (fun _ h => h)
  | ex => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | scP => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => .inl h) rfl rfl
  | h1 hcp =>
    have h := hnt hcp (by simp); exact S.noscan S.fnull rfl h (S.crn h)
  | h1c hcp =>
    have h := hnt hcp (by simp); exact S.noscan S.fnull rfl h (S.crn h)
  | fl => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => .inl h) rfl rfl
  | tr x _ _ _ hsc =>
    unfold trSt; dsimp only; split
    · exact S.noscan S.fnull rfl hsc (S.crn hsc)
    · refine S.noscan (fun z g hg => ?_) rfl hsc (S.crn hsc)
      show (upd s.fld x _) z g = _
      unfold upd; split
      · have h0 := S.fnull x g hg
        simp [h0, Ref.good]
      · exact S.fnull _ _ hg
  | trM x _ hcp hq hsc =>
    split
    · exact S.noscan S.fnull rfl hsc (S.crn hsc)
    · rename_i hmx
      refine ⟨S.fnull, S.vslow, S.vheal, fun y hy => ?_, fun h => by simp at h⟩
      have hy' : x = y := by simpa using hy
      subst hy'
      refine ⟨hcp, hq, hmx, fun g hg => hg.elim, fun f v hv => ?_⟩
      have : s.cr = some (f, v) := hv
      rw [S.crn hsc] at this; cases this
  | trR x f _ hsc hf hnd hcr0 =>
    obtain ⟨hcp, hqx, hmx, hd, _⟩ := S.scan x hsc
    refine ⟨S.fnull, S.vslow, S.vheal, fun y hy => ?_, fun h => by simp [hsc] at h⟩
    have hy' : x = y := by rw [hsc] at hy; simpa using hy
    subst hy'
    refine ⟨hcp, hqx, hmx, hd, fun f' v hv => ?_⟩
    have hv' : (f, s.fld x f) = (f', v) := by simpa using hv
    simp only [Prod.mk.injEq] at hv'
    obtain ⟨rfl, rfl⟩ := hv'
    have hxL : LRef C s (s.fld x f) := .inr ⟨x, f, Rch.ofEntry (.inl hqx), rfl⟩
    refine ⟨hf, hnd, .inl rfl, fun hgood => ?_, fun a e o he => I.live_of_lref' hxL he⟩
    have hw := I.win _ hxL
    have hall := (good_win hw.2 hw.1 (Nat.le_succ _) (Nat.le_refl _)).mp hgood
    cases hr0 : s.fld x f with
    | null => trivial
    | ptr a e o => exact Nat.le_of_eq (hall a e o hr0).symm
  | trC x f v _ hsc hcr0 =>
    obtain ⟨hcp, hqx, hmx, hd, hcrk⟩ := S.scan x hsc
    obtain ⟨hf, hnd, hfv, hgv, _⟩ := hcrk f v hcr0
    unfold scC; split
    · rename_i hh
      refine ⟨fun z g hg => ?_, S.vslow, S.vheal, fun y hy => ?_, fun _ => rfl⟩
      · have hgf : g ≠ f := by omega
        show upd s.fld x (upd (s.fld x) f _) z g = _
        rw [upd2_eq, ite_eq_right (fun h => hgf h.2)]; exact S.fnull _ _ hg
      · have hy' : x = y := by rw [hsc] at hy; simpa using hy
        subst hy'
        refine ⟨hcp, .inl hqx, hmx, fun g hg => ?_, fun f' v' hv => by simp at hv⟩
        show EpGe s.ep (upd s.fld x (upd (s.fld x) f _) x g)
        rw [upd2_eq]
        by_cases hgf : g = f
        · rw [ite_eq_left ⟨rfl, hgf⟩]; exact EpGe_healR (Nat.le_refl _) _
        · rw [ite_eq_right (fun h => hgf h.2)]
          exact hd g (by simpa [upd, hgf] using hg)
    · rename_i hh
      refine ⟨S.fnull, S.vslow, S.vheal, fun y hy => ?_, fun _ => rfl⟩
      have hy' : x = y := by rw [hsc] at hy; simpa using hy
      subst hy'
      refine ⟨hcp, hqx, hmx, fun g hg => ?_, fun f' v' hv => by simp at hv⟩
      by_cases hgf : g = f
      · subst hgf
        show EpGe s.ep (s.fld x g)
        rcases hfv with h | h
        · have hgood : v.good s.ep = true := by
            cases hb : v.good s.ep
            · exact absurd ⟨hb, h⟩ hh
            · rfl
          rw [h]; exact hgv hgood
        · exact h
      · exact hd g (by simpa [upd, hgf] using hg)
  | trE _ _ _ _ hcr0 => exact S.noscan S.fnull rfl rfl hcr0
  | rS => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | rX => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | rB5 => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | rQ5 => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | rA5 => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | rE5 _ _ _ _ _ hsc => exact S.noscan S.fnull rfl hsc (S.crn hsc)
  | rA0 => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | rB0 => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => .inl h) rfl rfl
  | rQ0 => exact hfr rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl
  | rE0 _ _ _ _ hsc => exact S.noscan S.fnull rfl hsc (S.crn hsc)
  | ch E' hcp _ _ =>
    have h := hnt hcp (by simp); exact S.noscan S.fnull rfl h (S.crn h)
  | h3 hcp =>
    have h := hnt hcp (by simp); exact S.noscan S.fnull rfl h (S.crn h)
  | h3c hcp =>
    have h := hnt hcp (by simp); exact S.noscan S.fnull rfl h (S.crn h)
  | cpy x b hcp =>
    have h := hnt hcp (by simp)
    refine S.noscan (fun z g hg => ?_) rfl h (S.crn h)
    show (upd s.fld b (s.fld x)) z g = _
    unfold upd; split
    · exact S.fnull _ _ hg
    · exact S.fnull _ _ hg
  | ins x b hco =>
    have hcp := (I.cop x b hco).1
    have h := hnt hcp (by simp)
    split
    · exact S.noscan S.fnull rfl h (S.crn h)
    · exact S.noscan S.fnull rfl h (S.crn h)
  | rd hcp =>
    have h := hnt hcp (by simp); exact S.noscan S.fnull rfl h (S.crn h)

/-- Invariant group 4: the thread space is never evacuated. -/
def TInv (C : Cfg) (s : St) : Prop := ∀ u, ¬ s.ev (C.reg (C.tid u))

theorem TInv.step {s s' : St} {l : Lbl} (T : TInv C s) (hst : Step C D s l s') : TInv C s' := by
  cases hst
  case ch E' _ _ htid => intro u hu; exact htid _ hu u rfl
  all_goals intro u
  all_goals first
    | exact T u
    | (simp only [ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, alSt, trSt, scC, spSt, pkPSt,
        wkSt, ackSt_ev, ckSt_ev]; first | exact T u | (split <;> first | exact T u | (simp only [ackSt_ev, ckSt_ev]; exact T u)))
    | (split <;> first | exact T u | (simp only [ackSt_ev, ckSt_ev]; exact T u))

end Binman
