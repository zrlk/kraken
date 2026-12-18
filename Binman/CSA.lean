import Binman.CS

/-!
# Mutator compare-and-swap with the heal decision of choice (a)

In `Binman/CS.lean` the load that follows a word mismatch is the base load: it takes the slow
path iff the value fails the thread's mask (choice (b)). Choice (a) also takes it when the value
passes the thread's mask but fails the global one (`ldX`: possible only while the thread's mask
is one epoch behind). `StepA` adds that slow-path entry to `StepC`; the base load's fast path
stays enabled as well, so every run of (a) and every run of (b) is a run of `StepA`.

The added step keeps every invariant group (`EpInv.ldX`, `RInv.ldX`, `ScanInv.ldX`, the thread
space is untouched), so `ReachA.inv` holds and EQ-sound and CS-sound carry over
(`eq_sound_a`, `cs_sound_a`).
-/

namespace Binman

open Classical

noncomputable section

/-- The slow-path entry of a load of field `f` of `a` into slot `j` (the same state as the base
load's slow branch). -/
def ldXSt (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) : St :=
  { s with pc := upd s.pc t (upd (s.pc t) h (.slow a f j sr (s.fld a f))) }

variable (C : Cfg) (D : Design)

/-- The steps of choice (a): those of `StepC`, and the slow-path entry of a load whose value
passes the thread's mask but fails the global one. -/
inductive StepA : St → Lbl → St → Prop
  | c {s : St} {l : Lbl} {s' : St} : StepC C D s l s' → StepA s l s'
  | ldX (s : St) (t : Nat) (h : Bool) (i f j a e o : Nat) :
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j → s.slot t i = .ptr a e o →
      (s.fld a f).good s.ep = false →
      StepA s { mu := fun y => y = a } (ldXSt s t h a f j (s.slot t i))

inductive ReachA : St → Prop
  | init : ReachA init
  | step {s s' : St} {l : Lbl} : ReachA s → StepA C D s l s' → ReachA s'

variable {C D}

theorem EpInv.ldX {s : St} (I : EpInv C s) {t : Nat} {h : Bool} {a f j : Nat} {sr : Ref}
    (hc : s.ctxOK C t h) : EpInv C (ldXSt s t h a f j sr) := by
  refine ⟨(I.seen_le :), (I.cseen_le :), (I.seen_ge :), (I.cseen_ge :), (I.parity :), (I.hs :),
    (I.flipped :), (I.st2 :), (I.stage :), ?_⟩
  intro u k hu
  by_cases hut : u = t
  · subst hut; exact hc.1
  · have := I.pend u k (by simpa [ldXSt, upd, hut] using hu)
    simpa [St.runs, ldXSt] using this

theorem ScanInv.ldX {s : St} (S : ScanInv C s) {t : Nat} {h : Bool} {a f j : Nat} {sr : Ref}
    (hng : (s.fld a f).good s.ep = false) : ScanInv C (ldXSt s t h a f j sr) := by
  refine ⟨S.fnull, ?_, ?_, S.scan, S.crn⟩
  · intro u k a' f' j' sr' v' hp
    simp only [ldXSt] at hp; rw [upd2_eq] at hp
    split at hp
    · simp only [Pc.slow.injEq] at hp
      obtain ⟨-, -, -, -, rfl⟩ := hp
      intro hv; rw [hv] at hng; simp [Ref.good] at hng
    · exact S.vslow _ _ _ _ _ _ _ hp
  · intro u k a' f' j' sr' v' w' hp
    simp only [ldXSt] at hp; rw [upd2_eq] at hp
    split at hp
    · cases hp
    · exact S.vheal _ _ _ _ _ _ _ _ hp

theorem RInv.ldX {s : St} (E : EpInv C s) (I : RInv C s) {t : Nat} {h : Bool} {i f j a e o : Nat}
    (hc : s.ctxOK C t h) (hi : ¬ s.deep t i) (hs : s.slot t i = .ptr a e o)
    (hg' : (s.fld a f).good s.ep = false) :
    RInv C (ldXSt s t h a f j (s.slot t i)) := by
  unfold ldXSt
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
  have hgood : isMark s.ep → s.seen t = s.ep → s.mark a → False := fun hm hseen hma => by
    have := ld_good E I hc.1 hi hs hm hseen hma f
    rw [hseen, hg'] at this; cases this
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

/-- Every reachable state of choice (a), with fixes F4 and F5, satisfies all four invariant
groups. -/
theorem ReachA.inv (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : ReachA C D s) :
    Inv C s ∧ ScanInv C s ∧ TInv C s := by
  induction h with
  | init => exact ⟨Inv.ofInit, ScanInv.ofInit, fun _ h => h⟩
  | step _ hst ih =>
    obtain ⟨I, S, T⟩ := ih
    cases hst with
    | c hc =>
      rcases hc.toStep with hs | rfl
      · exact ⟨Inv.step hf4 hf5 I S T hs, ScanInv.step I.ep I.r S hs, TInv.step T hs⟩
      · exact ⟨I, S, T⟩
    | ldX t h i f j a e o hc hi _ hs hg =>
      exact ⟨⟨EpInv.ldX I.ep hc, RInv.ldX I.ep I.r hc hi hs hg⟩, ScanInv.ldX S hg, T⟩

/-- **EQ-sound** under choice (a). -/
theorem eq_sound_a (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (hR : ReachA C D s)
    {t i j : Nat} (hr : s.runs C t) (hi : ¬ s.deep t i) (hj : ¬ s.deep t j) :
    (s.slot t i).sameMod (s.slot t j) = true ↔ (s.slot t i).ident = (s.slot t j).ident :=
  eq_sound (hR.inv hf4 hf5).1 hr hi hj

/-- **CS-sound** under choice (a): both directions. -/
theorem cs_sound_a (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (hR : ReachA C D s)
    {t i k f a e o : Nat} (hr : s.runs C t) (hi : ¬ s.deep t i) (hk : ¬ s.deep t k)
    (hs : s.slot t i = .ptr a e o) :
    ((s.fld a f).word = (s.slot t k).word → (s.fld a f).ident = (s.slot t k).ident) ∧
    (∀ j, ¬ s.deep t j → (s.slot t j).sameMod (s.slot t k) = false →
      (s.slot t j).ident ≠ (s.slot t k).ident) :=
  ⟨cs_sound (hR.inv hf4 hf5).1 hr hi hs,
   fun _ hj hne => cs_fail_sound (hR.inv hf4 hf5).1 hr hj hk hne⟩

end

end Binman
