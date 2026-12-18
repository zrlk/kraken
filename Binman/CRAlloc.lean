import Binman.InvStep

/-! # Inline allocation on a CPU that has not acknowledged the phase change ("white")

With inline allocation a thread allocates by bumping its CPU's block, without
the kernel. A CPU that has not yet acknowledged the current phase change (`cseen c < ep`) cannot
know that a cycle has begun, so its allocations are neither logged (fix F4's grey entry) nor
marked: the object is *white*. Its reference carries the CPU's old colour, which is bad under
the new mask, so every later load, heal or trace of it pushes it.

`alWSt` is that allocation; `StepW` adds it to the base transition relation (guarded by the
unacknowledged CPU); `ReachW` is reachability under `StepW`. The base model is unchanged: its
F4 rule logs every allocation during H1, on every CPU, which inline allocation cannot do.

This file proves that the four invariant groups are preserved by `alW`, so every reachable
state of `StepW` satisfies `Inv`, `ScanInv` and `TInv`. -/

namespace Binman

open Classical

noncomputable section

/-- White allocation: the object is live, its fields null, its region young; no mark bit, no
buffer entry, no push counted. The reference carries the allocating CPU's acknowledged epoch. -/
def alWSt (C : Cfg) (s : St) (t j b : Nat) : St :=
  let c := s.cpu t
  { s with
    live := upd s.live b True
    fld := upd s.fld b (fun _ => .null)
    oid := upd s.oid b s.nid
    nid := s.nid + 1
    young := upd s.young (C.reg b) True
    slot := upd s.slot t (upd (s.slot t) j (.ptr b (s.cseen c) s.nid)) }

/-- The base transition relation plus white allocation on an unacknowledged CPU. -/
inductive StepW (C : Cfg) (D : Design) : St → Lbl → St → Prop
  | base {s s' : St} {l : Lbl} : Step C D s l s' → StepW C D s l s'
  | alW (s : St) (t j b : Nat) :
      s.ctxOK C t false → ¬ s.deep t j → s.avail C b → (∀ u, C.tid u ≠ b) →
      s.cseen (s.cpu t) < s.ep →
      StepW C D s {} (alWSt C s t j b)

/-- Reachability under `StepW`. -/
inductive ReachW (C : Cfg) (D : Design) : St → Prop
  | init : ReachW C D init
  | step {s s' : St} {l : Lbl} : ReachW C D s → StepW C D s l s' → ReachW C D s'

variable {C : Cfg} {D : Design} {s : St}

theorem Reach.toW {s : St} (h : Reach C D s) : ReachW C D s := by
  induction h with
  | init => exact .init
  | step _ hst ih => exact .step ih (.base hst)

theorem EpInv.alW (E : EpInv C s) {t j b : Nat} : EpInv C (alWSt C s t j b) := by
  epcopy E

theorem TInv.alW (T : TInv C s) {t j b : Nat} : TInv C (alWSt C s t j b) := fun u => T u

theorem ScanInv.alW (I : RInv C s) (S : ScanInv C s) {t j b : Nat} (hav : s.avail C b) :
    ScanInv C (alWSt C s t j b) := by
  have hyb : ∀ y, s.sc = some y → y ≠ b := fun y hy h =>
    hav.1 (h ▸ I.live y (Rch.ofEntry (.inl (S.scan y hy).2.1)))
  refine scan_write S (fun z g hg => ?_) S.vslow S.vheal rfl rfl rfl rfl rfl
    (fun a h => by show upd s.live b True a; unfold upd; split; trivial; exact h)
    (fun y hy => ⟨(S.scan y hy).2.1, (S.scan y hy).2.2.1⟩) (fun y g hy => ?_)
  · show (upd s.fld b (fun _ => .null)) z g = _
    unfold upd; split
    · rfl
    · exact S.fnull _ _ hg
  · left; show (upd s.fld b (fun _ => .null)) y g = _
    rw [upd_ne _ _ (hyb y hy)]

namespace RInv

theorem alW (E : EpInv C s) (I : RInv C s) {t j b : Nat}
    (hc : s.ctxOK C t false) (hav : s.avail C b) (hun : s.cseen (s.cpu t) < s.ep) :
    RInv C (alWSt C s t j b) := by
  have hr := hc.1
  have hcn : s.cpu t < C.nc := hr.2.2.1
  have hbl : ¬ s.live b := hav.1
  have hbev : ¬ s.ev (C.reg b) := hav.2
  have hbR : ¬ Rch C s b := fun h => hbl (I.live b h)
  have hrsb : s.rs b = .untouched := I.rsun b hbev
  have hfb : s.fwdA b = b := by unfold St.fwdA fwdR; rw [hrsb]
  have hbnm : ¬ s.moved b := by rintro ⟨c, hc'⟩; rw [hrsb] at hc'; cases hc'
  have hlive : (alWSt C s t j b).live = upd s.live b True := rfl
  have hfld : (alWSt C s t j b).fld = upd s.fld b (fun _ => .null) := rfl
  have hslot : (alWSt C s t j b).slot =
      upd s.slot t (upd (s.slot t) j (.ptr b (s.cseen (s.cpu t)) s.nid)) := rfl
  have hlm : ∀ x, s.live x → (alWSt C s t j b).live x := fun x hx => by
    rw [hlive]; by_cases h : x = b
    · subst h; simp [upd]
    · simpa [upd, h] using hx
  have hlb : (alWSt C s t j b).live b := by rw [hlive]; simp [upd]
  have hfx : ∀ x, x ≠ b → (alWSt C s t j b).fld x = s.fld x := fun x hx => by
    rw [hfld]; funext f'; simp [upd, hx]
  have hfbn : ∀ f', (alWSt C s t j b).fld b f' = .null := fun f' => by rw [hfld]; simp [upd]
  have hroot' : ∀ r, Root C (alWSt C s t j b) r →
      Root C s r ∨ r = .ptr b (s.cseen (s.cpu t)) s.nid := by
    intro r hr'
    rcases hr' with ⟨u, k, hu, h'⟩ | h' | h' | h'
    · rw [hslot, upd2_eq] at h'; split at h'
      · exact .inr h'.symm
      · exact .inl (.inl ⟨u, k, hu, h'⟩)
    · exact .inl (.inr (.inl h'))
    · exact .inl (.inr (.inr (.inl h')))
    · exact .inl (.inr (.inr (.inr h')))
  have hR : ∀ y, Rch C (alWSt C s t j b) y → Rch C s y ∨ y = b := by
    intro y hy
    refine rch_mono (s := s) (fun z => z = b) ?_ ?_ ?_ y hy
    · intro r a' e' o' hr' he
      rcases hroot' r hr' with h' | h'
      · exact .inl (Rch.ofRoot h' he)
      · rw [h'] at he; cases he; exact .inr hfb
    · intro x hx
      exact .inl (Rch.ofEntry hx)
    · intro x f' a' e' o' hx hf
      rcases hx with hx | hx
      · have hxb : x ≠ b := fun h' => hbR (h' ▸ hx)
        rw [hfx x hxb] at hf
        exact .inl (RchG.fld x f' a' e' o' hx hf)
      · subst hx; rw [hfbn] at hf; cases hf
  have hL : ∀ r, LRef C (alWSt C s t j b) r →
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
      AllRefs (alWSt C s t j b) Q := by
    intro Q hA hN h0
    refine ⟨fun x f' => ?_, fun u k => ?_, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
    · by_cases hxb : x = b
      · subst hxb; rw [hfbn]; exact h0
      · rw [hfx x hxb]; exact hA.1 x f'
    · rw [hslot, upd2_eq]; split
      · exact hN
      · exact hA.2.1 u k
  have hmono : ∀ r, RefOK C s r → RefOK C (alWSt C s t j b) r := fun r h' =>
    RefOK.mono (s := s) (s' := alWSt C s t j b) rfl rfl hlm (fun _ _ hm => hm)
      (fun _ z hz => hz) rfl (fun _ hpn => hpn) h'
  have hNok : RefOK C (alWSt C s t j b) (.ptr b (s.cseen (s.cpu t)) s.nid) :=
    ⟨fun he => absurd he (Nat.ne_of_lt hun), fun _ _ => ⟨hlb, hbnm⟩⟩
  have hcs := E.cseen_le (s.cpu t)
  have hcg := E.cseen_ge (s.cpu t) hcn
  have hseen : s.seen t = s.cseen (s.cpu t) := hr.2.2.2
  have hbnR : ∀ a', Rch C s a' → a' ≠ b := fun a' ha h' => hbR (h' ▸ ha)
  exact
  { I with
    markL := fun a ha => (I.markL a ha).elim (fun h => .inl (hlm a h)) .inr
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
      show EpGe (s.seen u) ((alWSt C s t j b).slot u k)
      rw [hslot, upd2_eq]; split
      · rename_i hh; obtain ⟨rfl, rfl⟩ := hh
        show s.seen _ ≤ s.cseen (s.cpu _); omega
      · exact I.fslot u k hd
    black := fun hm x hx hmx f' => by
      rcases hR x hx with hx | hx
      · have hxb := hbnR x hx
        show EpGe s.ep ((alWSt C s t j b).fld x f')
        rw [hfx x hxb]; exact I.black hm x hx hmx f'
      · show EpGe s.ep ((alWSt C s t j b).fld x f'); rw [hx, hfbn]; trivial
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
      refine ⟨c1, c2, hlm x' c3, hlm b'' c4, c5, ?_, c7, c8, fun hu => ?_, c10, c11,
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
    post := fun hpm x hx => by
      rcases hR x hx with hx | hx
      · rcases I.post hpm x hx with h' | h'
        · exact .inl h'
        · right; show upd s.young (C.reg b) True (C.reg x)
          by_cases hh : C.reg x = C.reg b
          · rw [hh]; simp [upd]
          · simpa [upd, hh] using h'
      · subst hx; right; show upd s.young (C.reg x) True (C.reg x); simp [upd]
    live := fun x hx => by
      rcases hR x hx with hx | hx
      · exact hlm x (I.live x hx)
      · subst hx; exact hlb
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

/-- The invariant groups are preserved by every `StepW`. -/
theorem Inv.stepW (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (I : Inv C s) (S : ScanInv C s) (T : TInv C s) (hst : StepW C D s l s') :
    Inv C s' ∧ ScanInv C s' ∧ TInv C s' := by
  cases hst with
  | base h => exact ⟨Inv.step hf4 hf5 I S T h, ScanInv.step I.ep I.r S h, TInv.step T h⟩
  | alW t j b hc _ hav _ hun =>
    exact ⟨⟨EpInv.alW I.ep, RInv.alW I.ep I.r hc hav hun⟩, ScanInv.alW I.r S hav, TInv.alW T⟩

theorem Inv.ofReachWS (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : ReachW C D s) :
    Inv C s ∧ ScanInv C s ∧ TInv C s := by
  induction h with
  | init => exact ⟨Inv.ofInit, ScanInv.ofInit, fun _ h => h⟩
  | step _ hst ih => exact Inv.stepW hf4 hf5 ih.1 ih.2.1 ih.2.2 hst

theorem Inv.ofReachW (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : ReachW C D s) :
    Inv C s := (Inv.ofReachWS hf4 hf5 h).1

theorem ScanInv.ofReachW (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : ReachW C D s) :
    ScanInv C s := (Inv.ofReachWS hf4 hf5 h).2.1

theorem TInv.ofReachW (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : ReachW C D s) :
    TInv C s := (Inv.ofReachWS hf4 hf5 h).2.2

end

end Binman
