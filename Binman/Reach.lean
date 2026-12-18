import Binman.Lemmas

/-! # Roots, live references, and monotonicity of reachability -/

namespace Binman

open Classical

variable {C : Cfg}

/-- Root references: thread slots, closures, and the references held inside a load. -/
def Root (C : Cfg) (s : St) (r : Ref) : Prop :=
  (∃ t i, t < C.nt ∧ s.slot t i = r) ∨ (∃ c k, c < C.nc ∧ s.cl c k = r) ∨
  (∃ t h a f j sr v, t < C.nt ∧ s.pc t h = .slow a f j sr v ∧ (r = sr ∨ r = v)) ∨
  (∃ t h a f j sr v w, t < C.nt ∧ s.pc t h = .heal a f j sr v w ∧ (r = sr ∨ r = w))

/-- Grey objects. -/
def Entry (C : Cfg) (s : St) (x : Nat) : Prop := s.q x ∨ ∃ c, c < C.nc ∧ s.buf c x

/-- References in live places: roots, and fields of reachable objects. -/
def LRef (C : Cfg) (s : St) (r : Ref) : Prop :=
  Root C s r ∨ ∃ x f, Rch C s x ∧ s.fld x f = r

theorem Rch.ofRoot {s : St} {r : Ref} {a e o : Nat} (h : Root C s r) (hr : r = .ptr a e o) :
    Rch C s (s.fwdA a) := by
  subst hr
  rcases h with ⟨t, i, ht, h⟩ | ⟨c, k, hc, h⟩ | ⟨t, h', a', f, j, sr, v, ht, hp, h | h⟩ |
      ⟨t, h', a', f, j, sr, v, w, ht, hp, h | h⟩
  · exact RchG.slot t i a e o ht h
  · exact RchG.cl c k a e o hc h
  · subst h; exact RchG.src1 t h' a' f j v a e o ht hp
  · subst h; exact RchG.pslow t h' a' f j sr a e o ht hp
  · subst h; exact RchG.src2 t h' a' f j v w a e o ht hp
  · subst h; exact RchG.pheal t h' a' f j sr v a e o ht hp

theorem Rch.ofLRef {s : St} {r : Ref} {a e o : Nat} (h : LRef C s r) (hr : r = .ptr a e o) :
    Rch C s (s.fwdA a) := by
  rcases h with h | ⟨x, f, hx, hf⟩
  · exact Rch.ofRoot h hr
  · exact RchG.fld x f a e o hx (hf.trans hr)

theorem Rch.ofEntry {s : St} {x : Nat} (h : Entry C s x) : Rch C s x := by
  rcases h with h | ⟨c, hc, h⟩
  · exact RchG.que x h
  · exact RchG.bufd c x hc h

/-- Case analysis of reachability. -/
theorem Rch.cases' {s : St} {y : Nat} (h : Rch C s y) :
    (∃ r a e o, Root C s r ∧ r = .ptr a e o ∧ y = s.fwdA a) ∨ Entry C s y ∨
    (∃ x f a e o, Rch C s x ∧ s.fld x f = .ptr a e o ∧ y = s.fwdA a) := by
  cases h with
  | slot t i a e o ht hs => exact .inl ⟨_, a, e, o, .inl ⟨t, i, ht, rfl⟩, hs, rfl⟩
  | cl c k a e o hc hs => exact .inl ⟨_, a, e, o, .inr (.inl ⟨c, k, hc, rfl⟩), hs, rfl⟩
  | pslow t h a f j sr x e o ht hp =>
    exact .inl ⟨_, x, e, o, .inr (.inr (.inl ⟨t, h, a, f, j, sr, _, ht, hp, .inr rfl⟩)), rfl, rfl⟩
  | pheal t h a f j sr v x e o ht hp =>
    exact .inl ⟨_, x, e, o, .inr (.inr (.inr ⟨t, h, a, f, j, sr, v, _, ht, hp, .inr rfl⟩)),
      rfl, rfl⟩
  | src1 t h a f j v x e o ht hp =>
    exact .inl ⟨_, x, e, o, .inr (.inr (.inl ⟨t, h, a, f, j, _, v, ht, hp, .inl rfl⟩)), rfl, rfl⟩
  | src2 t h a f j v w x e o ht hp =>
    exact .inl ⟨_, x, e, o, .inr (.inr (.inr ⟨t, h, a, f, j, _, v, w, ht, hp, .inl rfl⟩)),
      rfl, rfl⟩
  | que x hq => exact .inr (.inl (.inl hq))
  | bufd c x hc hb => exact .inr (.inl (.inr ⟨c, hc, hb⟩))
  | fld x f a e o hx hf => exact .inr (.inr ⟨x, f, a, e, o, hx, hf, rfl⟩)

/-- Monotonicity: if every root and every grey object of `s'` denotes something reachable in
`s` or in `F`, and every field edge of `s'` from such an object does too, then everything
reachable in `s'` is reachable in `s` or in `F`. -/
theorem rch_mono {s s' : St} (F : Nat → Prop)
    (hr : ∀ r a e o, Root C s' r → r = .ptr a e o → Rch C s (s'.fwdA a) ∨ F (s'.fwdA a))
    (hq : ∀ x, Entry C s' x → Rch C s x ∨ F x)
    (hf : ∀ x f a e o, (Rch C s x ∨ F x) → s'.fld x f = .ptr a e o →
      Rch C s (s'.fwdA a) ∨ F (s'.fwdA a)) :
    ∀ y, Rch C s' y → Rch C s y ∨ F y := by
  intro y hy
  induction hy with
  | slot t i a e o ht hs => exact hr _ a e o (.inl ⟨t, i, ht, rfl⟩) hs
  | cl c k a e o hc hs => exact hr _ a e o (.inr (.inl ⟨c, k, hc, rfl⟩)) hs
  | pslow t h a f j sr x e o ht hp =>
    exact hr _ x e o (.inr (.inr (.inl ⟨t, h, a, f, j, sr, _, ht, hp, .inr rfl⟩))) rfl
  | pheal t h a f j sr v x e o ht hp =>
    exact hr _ x e o (.inr (.inr (.inr ⟨t, h, a, f, j, sr, v, _, ht, hp, .inr rfl⟩))) rfl
  | src1 t h a f j v x e o ht hp =>
    exact hr _ x e o (.inr (.inr (.inl ⟨t, h, a, f, j, _, v, ht, hp, .inl rfl⟩))) rfl
  | src2 t h a f j v w x e o ht hp =>
    exact hr _ x e o (.inr (.inr (.inr ⟨t, h, a, f, j, _, v, w, ht, hp, .inl rfl⟩))) rfl
  | que x hq' => exact hq x (.inl hq')
  | bufd c x hc hb => exact hq x (.inr ⟨c, hc, hb⟩)
  | fld x f a e o _ hf' ih => exact hf x f a e o ih hf'

end Binman
