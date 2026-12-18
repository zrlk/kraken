import Binman.RBase

/-! # Group 2: the initial state, and the steps that only touch the round's bookkeeping or
the collector's progress -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

theorem rch_init (y : Nat) : ¬ Rch C Binman.init y := by
  intro h
  cases h <;> simp_all [Binman.init]

theorem RInv.ofInit : RInv C Binman.init := by
  have hR : ∀ y, ¬ Rch C Binman.init y := rch_init
  have hL : ∀ r, LRef C Binman.init r → r = .null := by
    intro r hr
    rcases hr with h | ⟨x, f, hx, _⟩
    · rcases h with ⟨t, i, _, h⟩ | ⟨c, k, _, h⟩ | ⟨t, h', a, f, j, sr, v, _, hp, _⟩ |
        ⟨t, h', a, f, j, sr, v, w, _, hp, _⟩ <;> simp_all [Binman.init]
    · exact absurd hx (hR x)
  constructor
  case win => intro r hr; rw [hL r hr]; exact ⟨trivial, trivial⟩
  case oidref => intro r hr a e o h; rw [hL r hr] at h; cases h
  all_goals simp_all [Binman.init, AllRefs, EpLe, RefOK, EpGe, Entry, postMark,
    St.moved, dirty, noSlow, entMarked]

theorem AllRefs.imp {P Q : Ref → Prop} (h : AllRefs s P) (hPQ : ∀ r, P r → Q r) :
    AllRefs s Q :=
  ⟨fun x f => hPQ _ (h.1 x f), fun t i => hPQ _ (h.2.1 t i), fun c k => hPQ _ (h.2.2.1 c k),
    fun t k a f j sr v hp => ⟨hPQ _ (h.2.2.2.1 t k a f j sr v hp).1,
      hPQ _ (h.2.2.2.1 t k a f j sr v hp).2⟩,
    fun t k a f j sr v w hp => ⟨hPQ _ (h.2.2.2.2 t k a f j sr v w hp).1,
      hPQ _ (h.2.2.2.2 t k a f j sr v w hp).2⟩⟩

/-- Copy all fields when the step changes none of the fields the group reads. -/
macro "rcopy" I:ident : tactic =>
  `(tactic| exact ⟨(RInv.le $I :), (RInv.ok $I :), (RInv.win $I :), (RInv.fslot $I :),
    (RInv.fcl $I :), (RInv.fslow $I :), (RInv.fheal $I :), (RInv.psrc $I :), (RInv.black $I :), (RInv.nomark $I :),
    (RInv.rsun $I :), (RInv.mvd $I :), (RInv.cop $I :), (RInv.copmv $I :), (RInv.markL $I :), (RInv.noent $I :), (RInv.r1 $I :), (RInv.rmono $I :),
    (RInv.r2 $I :), (RInv.fin $I :), (RInv.post $I :), (RInv.live $I :), (RInv.entnm $I :),
    (RInv.oidlt $I :), (RInv.oidref $I :), (RInv.oidinj $I :)⟩)

namespace RInv

theorem pk (I : RInv C s) (t : Nat) : RInv C { s with parked := upd s.parked t True } := by
  rcopy I

theorem mg (I : RInv C s) (t c : Nat) : RInv C { s with cpu := upd s.cpu t c } := by
  rcopy I

theorem rS (I : RInv C s) :
    RInv C { s with rstage := 1, r0 := s.cnt, rc0 := s.ccnt,
                    rack := fun _ => False, rbuf := fun _ => False } :=
  { I with
    r1 := fun _ => ⟨fun _ h => h, fun _ h => absurd h id⟩
    rmono := fun _ => ⟨fun _ => Nat.le_refl _, Nat.le_refl _⟩
    r2 := fun h => by simp at h }

theorem rX (I : RInv C s) : RInv C { s with rstage := 0 } :=
  { I with
    r1 := fun h => by simp at h
    rmono := fun h => absurd rfl h
    r2 := fun h => by simp at h }

theorem rB5 (I : RInv C s) (c : Nat) (h1 : s.rstage = 1) (hb : ∀ x, ¬ s.buf c x) :
    RInv C { s with rbuf := upd s.rbuf c True } :=
  { I with
    r1 := fun _ => by
      have h := I.r1 h1
      refine ⟨h.1, fun c' hc' => ?_⟩
      by_cases hcc : c' = c
      · subst hcc; exact .inl hb
      · exact h.2 c' (by simpa [upd, hcc] using hc') }

theorem rQ5 (I : RInv C s) (h1 : s.rstage = 1) (hrb : ∀ c, c < C.nc → s.rbuf c)
    (hq : ∀ x, ¬ s.q x) : RInv C { s with rstage := 2 } :=
  { I with
    r1 := fun h => by simp at h
    rmono := fun _ => I.rmono (by omega)
    r2 := fun _ => by
      by_cases hd : dirty C s
      · exact .inl hd
      · have r1 := I.r1 h1
        refine .inr ⟨?_, fun t _ _ _ _ _ _ _ => r1.1 t⟩
        intro x hx
        rcases hx with hq' | ⟨c, hc, hb⟩
        · exact absurd hq' (hq x)
        · rcases r1.2 c (hrb c hc) with h | h
          · exact absurd hb (h x)
          · exact absurd (.inl ⟨c, hc, h⟩) hd }

theorem rA5 (E : EpInv C s) (I : RInv C s) (t : Nat) (h2 : s.rstage = 2)
    (hpi : s.parked t ∨ (s.pc t false = .idle ∧ s.pc t true = .idle)) :
    RInv C { s with rack := upd s.rack t True } :=
  { I with
    r1 := fun h => by simp only at h; omega
    r2 := fun _ => by
      rcases I.r2 h2 with hd | ⟨he, hs⟩
      · exact .inl hd
      · refine .inr ⟨he, fun t' k a f j sr v hp => ?_⟩
        by_cases ht : t' = t
        · subst ht
          have hr := E.pend t' k (by simp only at hp; rw [hp]; simp)
          rcases hpi with hp' | ⟨h0, h1⟩
          · exact absurd hp' hr.2.1
          · cases k <;> simp_all
        · simpa [upd, ht] using hs t' k a f j sr v hp }

theorem h1c (I : RInv C s) (hcp : s.cp = .h1wait) : RInv C { s with cp := .trace } :=
  { I with
    ok := (AllRefs.imp (s := s) (Q := RefOK C { s with cp := .trace }) I.ok fun r h => by
      cases r with
      | null => trivial
      | ptr a e o => exact ⟨(h : TgtOK C s a e).1, fun he _ => (h : TgtOK C s a e).2 he (.inl hcp)⟩ :)
    nomark := fun h => by simp at h
    cop := fun x b h => by have := (I.cop x b h).1; rw [hcp] at this; cases this
    fin := fun h => by rcases h with h | h <;> cases h
    post := fun h => by rcases h with h | h | h | h | h <;> cases h }

theorem rE5 (E : EpInv C s) (I : RInv C s) (h2 : s.rstage = 2)
    (hra : ∀ t, t < C.nt → s.rack t) (hc : ∀ c, c < C.nc → s.cnt c = s.r0 c)
    (hcc : s.ccnt = s.rc0) : RInv C { s with cp := .ended, rstage := 0 } := by
  have htr : s.cp = .trace := E.stage (by omega)
  have hm : isMark s.ep := E.parity.1 (.inr (.inl htr))
  have hnd : ¬ dirty C s := by
    rintro (⟨c, hc', h⟩ | h)
    · exact h (hc c hc')
    · exact h hcc
  have hfin : entMarked C s ∧ noSlow s := by
    rcases I.r2 h2 with hd | ⟨he, hs⟩
    · exact absurd hd hnd
    · refine ⟨he, fun t k a f j sr v hp => ?_⟩
      have hr := E.pend t k (by rw [hp]; simp)
      exact hs t k a f j sr v hp (hra t hr.1)
  exact
  { I with
    ok := (AllRefs.imp (s := s) (Q := RefOK C { s with cp := .ended, rstage := 0 }) I.ok fun r h => by
      cases r with
      | null => trivial
      | ptr a e o => exact ⟨(h : TgtOK C s a e).1, fun _ h' => by rcases h' with h' | h' | h' <;> cases h'⟩ :)
    nomark := fun h => by simp at h
    cop := fun x b h => by have := (I.cop x b h).1; rw [htr] at this; cases this
    r1 := fun h => by simp at h
    rmono := fun h => absurd rfl h
    r2 := fun h => by simp at h
    fin := fun _ => hfin
    post := fun _ x hx => .inl (I.rch_marked hm hfin.1 hfin.2 (E.st2 h2)
      (E.hs (.inl htr)).2 x hx) }

end RInv

end Binman
