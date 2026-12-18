import Binman.InvR

/-! # Basic lemmas for invariant group 2 -/

namespace Binman

open Classical

variable {C : Cfg}

theorem fwdR_of_not_moved {rs : Nat → RS} {a : Nat} (h : ∀ b, rs a ≠ .moved b) :
    fwdR rs a = a := by
  unfold fwdR; split
  · rename_i b hb; exact absurd hb (h b)
  · rfl

theorem St.fwdA_of_not_moved {s : St} {a : Nat} (h : ¬ s.moved a) : s.fwdA a = a :=
  fwdR_of_not_moved (fun b hb => h ⟨b, hb⟩)

/-- The colour test inside the window: a reference no older than the mask passes iff it
carries exactly the mask's epoch. -/
theorem col_win {ep m e : Nat} (h1 : lowW ep ≤ e) (h2 : e ≤ ep) (h3 : ep ≤ m + 1)
    (h5 : m ≤ ep) : (colOf e = colOf m ↔ e = m) := by
  constructor
  · intro h
    unfold lowW isMark at h1
    unfold colOf at h
    by_cases ha : e % 2 = 0 <;> by_cases hb : m % 2 = 0 <;> by_cases hc : e % 4 = 1 <;>
      by_cases hd : m % 4 = 1 <;> by_cases he : ep % 2 = 1 <;> simp [ha, hb, hc, hd, he] at h h1 <;>
      omega
  · intro h; rw [h]

theorem good_win {ep m : Nat} {r : Ref} (h1 : EpGe (lowW ep) r) (h2 : EpLe ep r)
    (h3 : ep ≤ m + 1) (h5 : m ≤ ep) :
    (r.good m = true ↔ ∀ a e o, r = .ptr a e o → e = m) := by
  cases r with
  | null => simp [Ref.good]
  | ptr a e o =>
    simp only [EpGe, EpLe] at h1 h2
    simp only [Ref.good, beq_iff_eq, Ref.ptr.injEq]
    rw [col_win h1 h2 h3 h5]
    constructor
    · intro h a' e' o' ⟨_, he, _⟩; subst he; exact h
    · intro h; exact h a e o ⟨rfl, rfl, rfl⟩

/-- A reference of the current epoch, anywhere: its target is live, unmoved, and shaded while
marking. -/
theorem tgt_cur {s : St} {r : Ref} {a e o : Nat} (hok : RefOK C s r)
    (hr : r = .ptr a e o) (he : e = s.ep) :
    s.live a ∧ s.fwdA a = a ∧ (isMark s.ep → shaded C s a) ∧
      (¬ isMark s.ep → s.ev (C.reg a) → s.rs a = .pinned) := by
  subst hr; subst he
  have := hok.1 rfl
  exact ⟨this.1, St.fwdA_of_not_moved this.2.1, this.2.2.1, this.2.2.2⟩

/-- Everything reachable is marked, once the grey set is marked, no load is between its read
and its push, and every context and CPU has the current mask with nothing beyond a frontier. -/
theorem RInv.rch_marked {s : St} (I : RInv C s) (hm : isMark s.ep)
    (hent : entMarked C s) (hns : noSlow s)
    (hth : ∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i)
    (hcl : ∀ c, c < C.nc → s.cseen c = s.ep) : ∀ x, Rch C s x → s.mark x := by
  have key : ∀ r a e o, r = Ref.ptr a e o → EpLe s.ep r → EpGe s.ep r → RefOK C s r →
      s.mark (fwdR s.rs a) := by
    intro r a e o hr hle hge hok
    have he : e = s.ep := by subst hr; simp only [EpLe, EpGe] at hle hge; omega
    have := tgt_cur hok hr he
    have hf : fwdR s.rs a = a := this.2.1
    rw [hf]
    rcases this.2.2.1 hm with h | h
    · exact h
    · exact hent a h
  intro x hx
  induction hx with
  | slot t i a e o ht hs =>
    have h1 := I.le.2.1 t i; have h2 := I.ok.2.1 t i
    have h3 := I.fslot t i ((hth t ht).2 i); rw [(hth t ht).1] at h3
    rw [hs] at h1 h2 h3; exact key _ a e o rfl h1 h3 h2
  | cl c k a e o hc hs =>
    have h1 := I.le.2.2.1 c k; have h2 := I.ok.2.2.1 c k
    have h3 := I.fcl c k; rw [hcl c hc] at h3
    rw [hs] at h1 h2 h3; exact key _ a e o rfl h1 h3 h2
  | pslow t h a f j sr x e o ht hp => exact absurd hp (hns _ _ _ _ _ _ _)
  | pheal t h a f j sr v x e o ht hp =>
    have h1 := (I.le.2.2.2.2 _ _ _ _ _ _ _ _ hp).2
    have h2 := (I.ok.2.2.2.2 _ _ _ _ _ _ _ _ hp).2
    have h3 := (I.fheal _ _ _ _ _ _ _ _ hp).2; rw [(hth t ht).1] at h3
    exact key _ x e o rfl h1 h3 h2
  | src1 t h a f j v x e o ht hp => exact absurd hp (hns _ _ _ _ _ _ _)
  | src2 t h a f j v w x e o ht hp =>
    have h1 := (I.le.2.2.2.2 _ _ _ _ _ _ _ _ hp).1
    have h2 := (I.ok.2.2.2.2 _ _ _ _ _ _ _ _ hp).1
    have h3 := (I.fheal _ _ _ _ _ _ _ _ hp).1; rw [(hth t ht).1] at h3
    exact key _ x e o rfl h1 h3 h2
  | que x hq => exact hent x (.inl hq)
  | bufd c x hc hb => exact hent x (.inr ⟨c, hc, hb⟩)
  | fld x f a e o hx hf ih =>
    have h1 := I.le.1 x f; have h2 := I.ok.1 x f
    have h3 := I.black hm x hx ih f
    rw [hf] at h1 h2 h3; exact key _ a e o rfl h1 h3 h2

end Binman
