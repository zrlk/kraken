import Binman.Theorems
import Binman.DevStep

/-! # The device-buffer invariant is inductive (fixes F4 and F5, the sweep checks the stamp) -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {X : DCfg C}

/-- The heap part of every step is a step of the cycle model, or unchanged. -/
theorem DStep.heap {s s' : DSt} {l : Lbl} (hst : DStep C D X s l s') :
    s'.h = s.h ∨ ∃ l', Step C D s.h l' s'.h := by
  cases hst with
  | base _ h' hs _ => exact .inr ⟨_, hs⟩
  | dnew t j b hc hd hav _ _ htid => exact .inr ⟨_, Step.al s.h t j b hc hd hav htid⟩
  | lend t k i n a e o hc hi => exact .inr ⟨_, Step.rb s.h t k i i hc hi hi⟩
  | take t k i n a e o hc hi => exact .inr ⟨_, Step.rb s.h t k i i hc hi hi⟩
  | dwr => exact .inl rfl
  | dacc => exact .inl rfl
  | dsw => exact .inl rfl

/-- Every reachable heap part is a reachable state of the cycle model. -/
theorem DReach.heap {s : DSt} (h : DReach C D X s) : Reach C D s.h := by
  induction h with
  | init => exact Reach.init
  | step _ hst ih =>
    rcases hst.heap with he | ⟨l', hs⟩
    · rw [he]; exact ih
    · exact Reach.step ih hs

/-- The device-buffer invariant. -/
structure DvInv (C : Cfg) (X : DCfg C) (s : DSt) : Prop where
  /-- no device region is in the evacuation set -/
  ev : ∀ a, X.dev a → ¬ s.h.ev (C.reg a)
  /-- records hold no references -/
  fld : ∀ a, X.dev a → ∀ f, s.h.fld a f = .null
  /-- a live record has its pages -/
  live : ∀ a, X.dev a → s.h.live a → s.dlive a
  /-- after choose, a live record is marked or was created in this cycle -/
  post : inS s.h.cp → ∀ a, X.dev a → s.h.live a → s.h.mark a ∨ s.h.young (C.reg a)
  /-- a record created in this cycle carries this cycle's stamp -/
  young : ∀ a, X.dev a → s.h.young (C.reg a) → s.last a = cyc s.h.ep
  /-- a lent buffer is in the lend-table entry it is lent at -/
  lent : ∀ a c k, s.lent a = some (c, k) → c < C.nc ∧ X.lt k ∧ X.dev a ∧
    ∃ e o, s.h.cl c k = .ptr a e o
  /-- a lend-table entry holds only a buffer lent at it -/
  tab : ∀ c k a e o, c < C.nc → X.lt k → s.h.cl c k = .ptr a e o →
    X.dev a ∧ s.lent a = some (c, k)

theorem DvInv.ofInit : DvInv C X (dinit) := by
  refine ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ h => h.elim, fun _ _ _ h => h.elim,
    fun _ _ h => h.elim, fun _ _ _ h => (by simp [dinit] at h),
    fun _ _ _ _ _ _ _ h => (by simp [dinit, init] at h)⟩

/-- A record never moves: its forwarding is the identity. -/
theorem dev_fwd {s : DSt} (I : Inv C s.h) (J : DvInv C X s) {a : Nat} (ha : X.dev a) :
    s.h.fwdA a = a := by
  have := I.r.rsun a (J.ev a ha)
  simp [St.fwdA, fwdR, this]

theorem not_inS_h1 {cp : CP} (h : inS cp) : cp ≠ .h1wait := by
  intro e; subst e; simp [inS] at h

theorem cyc_odd {e : Nat} (h : isMark e) : cyc (e + 1) = cyc e := by
  simp only [isMark] at h; simp only [cyc]; omega

/-- The heap-only conjuncts across a step of the cycle model that makes no device address
live, keeps device regions out of the evacuation set and writes no record field; the stamps may
be refreshed to the current cycle. -/
theorem DvInv.heapPart {s : DSt} {h' : St} {l : Lbl} {dl : Nat → Prop} {ls : Nat → Nat}
    (I : Inv C s.h) (J : DvInv C X s) (hs : Step C D s.h l h')
    (hl : ∀ a, X.dev a → h'.live a → s.h.live a) (hev : ∀ a, X.dev a → ¬ h'.ev (C.reg a))
    (hf : ∀ a, X.dev a → h'.fld a = s.h.fld a)
    (hdl : ∀ a, X.dev a → s.h.live a → s.dlive a → dl a)
    (hls : ∀ a, ls a = s.last a ∨ ls a = cyc s.h.ep) :
    (∀ a, X.dev a → ¬ h'.ev (C.reg a)) ∧ (∀ a, X.dev a → ∀ f, h'.fld a f = .null) ∧
    (∀ a, X.dev a → h'.live a → dl a) ∧
    (inS h'.cp → ∀ a, X.dev a → h'.live a → h'.mark a ∨ h'.young (C.reg a)) ∧
    (∀ a, X.dev a → h'.young (C.reg a) → ls a = cyc h'.ep) := by
  refine ⟨hev, fun a ha f => by rw [hf a ha]; exact J.fld a ha f,
    fun a ha hl' => hdl a ha (hl a ha hl') (J.live a ha (hl a ha hl')), ?_, ?_⟩
  · intro hin a ha hl'
    by_cases hin0 : inS s.h.cp
    · rcases J.post hin0 a ha (hl a ha hl') with hm | hy
      · exact .inl (hs.mark_mono (not_inS_h1 hin) hm)
      · exact .inr (hs.young_mono (not_inS_h1 hin) hy)
    · rcases hs.enterS hin hin0 a hl' with hy | ⟨a', hr, hm⟩
      · exact .inr hy
      · have := X.alone a a' ha hr.symm
        subst this; exact .inl hm
  · intro a ha hy
    have hep : cyc h'.ep = cyc s.h.ep := by
      rcases hs.ep_step with he | ⟨he, hy0 | hcp⟩
      · rw [he]
      · exact absurd hy (hy0 _)
      · rw [he]; exact cyc_odd (I.ep.parity.mp (.inr (.inr (.inr hcp))))
    rw [hep]
    by_cases hy1 : s.h.young (C.reg a)
    · rcases hls a with h | h
      · rw [h]; exact J.young a ha hy1
      · exact h
    · obtain ⟨b, hb, hlb, hnb⟩ := hs.young_new hy hy1
      have := X.alone a b ha hb.symm
      subst this
      exact absurd (hl a ha hlb) hnb

theorem rbH_cl (s : St) (t k i c' k' : Nat) : (rbH C s t k i).cl c' k' =
    if c' = s.cpu t ∧ k' = k then s.healR (s.slot t i) else s.cl c' k' := by
  unfold rbH
  by_cases h1 : c' = s.cpu t <;> by_cases h2 : k' = k <;> simp [upd, h1, h2]

/-- The invariant is preserved by every step. -/
theorem DvInv.step (hs1 : X.stamp = true) {s s' : DSt} {l : Lbl} (I : Inv C s.h)
    (J : DvInv C X s) (hst : DStep C D X s l s') : DvInv C X s' := by
  cases hst with
  | base _ h' hs F =>
    obtain ⟨j1, j2, j3, j4, j5⟩ := J.heapPart (dl := s.dlive) (ls := s.last) I hs F.live F.ev
      F.fld (fun _ _ _ h => h) (fun _ => .inl rfl)
    refine ⟨j1, j2, j3, j4, j5, ?_, ?_⟩
    · intro a c k hl
      obtain ⟨hc, hk, ha, e, o, hcl⟩ := J.lent a c k hl
      refine ⟨hc, hk, ha, ?_⟩
      rcases F.cl c k hk with h | h
      · exact ⟨e, o, by rw [h, hcl]⟩
      · refine ⟨s.h.ep, o, ?_⟩
        have hf : fwdR s.h.rs a = a := dev_fwd I J ha
        rw [h, hcl]; simp [St.healR, St.fwdA, hf]
    · intro c k a e o hc hk hcl
      rcases F.cl c k hk with h | h
      · rw [h] at hcl; exact J.tab c k a e o hc hk hcl
      · rw [h] at hcl
        cases hq : s.h.cl c k with
        | null => rw [hq] at hcl; simp [St.healR] at hcl
        | ptr a' e' o' =>
          rw [hq] at hcl
          obtain ⟨ha', hl'⟩ := J.tab c k a' e' o' hc hk hq
          have hf : fwdR s.h.rs a' = a' := dev_fwd I J ha'
          simp only [St.healR, St.fwdA, hf, Ref.ptr.injEq] at hcl
          obtain ⟨rfl, -, -⟩ := hcl
          exact ⟨ha', hl'⟩
  | dnew t j b hc hd hav hdev hdl htid =>
    have hs := Step.al (D := D) s.h t j b hc hd hav htid
    refine ⟨fun a ha => J.ev a ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha f
      by_cases h : a = b
      · subst h; simp [alSt]
      · simp [alSt, upd, h]; exact J.fld a ha f
    · intro a ha hl
      show upd s.dlive b True a
      by_cases h : a = b
      · subst h; simp [upd]
      · have : s.h.live a := by simpa [alSt, upd, h] using hl
        simp [upd, h]; exact J.live a ha this
    · intro hin a ha hl
      by_cases h : a = b
      · subst h; right; simp [alSt, upd]
      · have hl0 : s.h.live a := by simpa [alSt, upd, h] using hl
        rcases J.post hin a ha hl0 with hm | hy
        · exact .inl (hs.mark_mono (not_inS_h1 hin) hm)
        · exact .inr (hs.young_mono (not_inS_h1 hin) hy)
    · intro a ha hy
      show upd s.last b (cyc s.h.ep) a = cyc s.h.ep
      by_cases h : a = b
      · subst h; simp [upd]
      · have hr : C.reg a ≠ C.reg b := fun e => h (X.alone a b ha e)
        have : s.h.young (C.reg a) := by simpa [alSt, upd, hr] using hy
        simp [upd, h]; exact J.young a ha this
    · intro a c k hl
      by_cases h : a = b
      · subst h; simp [upd] at hl
      · simp [upd, h] at hl; exact J.lent a c k hl
    · intro c k a e o hc hk hcl
      obtain ⟨ha, hl⟩ := J.tab c k a e o hc hk hcl
      refine ⟨ha, ?_⟩
      have hab : a ≠ b := by
        intro e; subst e; apply hav.1
        have := I.r.live _ (RchG.cl c k a e o hc hcl)
        have hf : fwdR s.h.rs a = a := dev_fwd I J ha
        rwa [hf] at this
      simp [upd, hab]; exact hl
  | lend t k i n a e o hc hi hk hsl hdev hcl hln =>
    have hs : Step C D s.h _ (rbH C s.h t k i) := Step.rb s.h t k i i hc hi hi
    obtain ⟨j1, j2, j3, j4, j5⟩ := J.heapPart (dl := s.dlive) (ls := upd s.last a (cyc s.h.ep))
      I hs (fun _ _ h => h) (fun a ha => J.ev a ha) (fun _ _ => rfl) (fun _ _ _ h => h)
      (fun x => by by_cases h : x = a <;> simp [upd, h])
    have hf : fwdR s.h.rs a = a := dev_fwd I J hdev
    have hnew : s.h.healR (s.h.slot t i) = .ptr a s.h.ep o := by
      simp [hsl, St.healR, St.fwdA, hf]
    refine ⟨j1, j2, j3, j4, j5, ?_, ?_⟩
    · intro x c k' hl
      show c < C.nc ∧ X.lt k' ∧ X.dev x ∧ ∃ e o, (rbH C s.h t k i).cl c k' = .ptr x e o
      by_cases hx : x = a
      · subst hx
        simp [upd] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨hc.1.2.2.1, hk, hdev, s.h.ep, o, by simp [rbH_cl, hnew]⟩
      · simp [upd, hx] at hl
        obtain ⟨hc', hk', hx', e', o', hcl'⟩ := J.lent x c k' hl
        refine ⟨hc', hk', hx', e', o', ?_⟩
        have hne : ¬ (c = s.h.cpu t ∧ k' = k) := by
          rintro ⟨rfl, rfl⟩; rw [hcl] at hcl'; cases hcl'
        simp [rbH_cl, hne, hcl']
    · intro c' k' x e' o' hc' hk' hcl'
      show X.dev x ∧ upd s.lent a (some (s.h.cpu t, k)) x = some (c', k')
      rw [rbH_cl] at hcl'
      by_cases h1 : c' = s.h.cpu t ∧ k' = k
      · rw [ite_eq_left h1, hnew] at hcl'
        simp only [Ref.ptr.injEq] at hcl'
        obtain ⟨rfl, -, -⟩ := hcl'
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨hdev, by simp [upd]⟩
      · rw [ite_eq_right h1] at hcl'
        obtain ⟨hx, hl⟩ := J.tab c' k' x e' o' hc' hk' hcl'
        have hxa : x ≠ a := by rintro rfl; rw [hln] at hl; cases hl
        exact ⟨hx, by simp [upd, hxa, hl]⟩
  | take t k i n a e o hc hi hk hsl htok hcl =>
    have hs : Step C D s.h _ (rbH C s.h t k i) := Step.rb s.h t k i i hc hi hi
    obtain ⟨j1, j2, j3, j4, j5⟩ := J.heapPart (dl := s.dlive) (ls := upd s.last a (cyc s.h.ep))
      I hs (fun _ _ h => h) (fun a ha => J.ev a ha) (fun _ _ => rfl) (fun _ _ _ h => h)
      (fun x => by by_cases h : x = a <;> simp [upd, h])
    have hnull : s.h.healR (s.h.slot t i) = .null := by simp [hsl, St.healR]
    refine ⟨j1, j2, j3, j4, j5, ?_, ?_⟩
    · intro x c k' hl
      show c < C.nc ∧ X.lt k' ∧ X.dev x ∧ ∃ e o, (rbH C s.h t k i).cl c k' = .ptr x e o
      by_cases hx : x = a
      · subst hx; simp [upd] at hl
      · simp [upd, hx] at hl
        obtain ⟨hc', hk', hx', e', o', hcl'⟩ := J.lent x c k' hl
        refine ⟨hc', hk', hx', e', o', ?_⟩
        have hne : ¬ (c = s.h.cpu t ∧ k' = k) := by
          rintro ⟨rfl, rfl⟩; rw [hcl] at hcl'; simp only [Ref.ptr.injEq] at hcl'
          exact hx hcl'.1.symm
        simp [rbH_cl, hne, hcl']
    · intro c' k' x e' o' hc' hk' hcl'
      show X.dev x ∧ upd s.lent a none x = some (c', k')
      rw [rbH_cl] at hcl'
      by_cases h1 : c' = s.h.cpu t ∧ k' = k
      · rw [ite_eq_left h1, hnull] at hcl'; cases hcl'
      · rw [ite_eq_right h1] at hcl'
        obtain ⟨hx, hl⟩ := J.tab c' k' x e' o' hc' hk' hcl'
        have hxa : x ≠ a := by
          rintro rfl
          have := (J.tab _ k _ e o hc.1.2.2.1 hk hcl).2
          rw [this] at hl; simp only [Option.some.injEq, Prod.mk.injEq] at hl
          exact h1 ⟨hl.1.symm, hl.2.symm⟩
        exact ⟨hx, by simp [upd, hxa, hl]⟩
  | dwr => exact ⟨J.ev, J.fld, J.live, J.post, J.young, J.lent, J.tab⟩
  | dacc => exact ⟨J.ev, J.fld, J.live, J.post, J.young, J.lent, J.tab⟩
  | dsw a hin hdev hdl hnm hln hstp =>
    refine ⟨J.ev, J.fld, ?_, J.post, J.young, J.lent, J.tab⟩
    intro x hx hl
    show upd s.dlive a False x
    by_cases h : x = a
    · subst h
      exfalso
      rcases J.post hin x hx hl with hm | hy
      · exact hnm hm
      · have h1 := J.young x hx hy
        have h2 := hstp hs1
        omega
    · simp [upd, h]; exact J.live x hx hl

/-- Every reachable state satisfies the device-buffer invariant (fixes F4 and F5; the sweep
checks the stamp). -/
theorem DvInv.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hs1 : X.stamp = true) {s : DSt}
    (h : DReach C D X s) : DvInv C X s := by
  induction h with
  | init => exact DvInv.ofInit
  | step hR hst ih => exact DvInv.step hs1 (Inv.ofReach hf4 hf5 hR.heap) ih hst

end Binman
