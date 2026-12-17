/-
**Alignment side conditions for rule H.** The Lower exec rows
(`Kraken/Promising/Lower/Events*.lean`) take, for an access through a shared
(unmapped) address, the premise `EvTree.naturallyAligned n a = true`. Spike's
callers discharge it with `spike_al`: it unfolds the premise to
`a.toNat % n = 0`, rewrites the address arithmetic to `Nat`, and closes the goal
with `omega` from the base facts in the context (a frame's `sp % 16`, a runtime
word's `% 8`, a heap object's word address). It uses no `decide`.
-/
import Kraken.Promising.Basic
import Scc.Sem.Correct

namespace Spike.Lib.Align

open Kraken.Promising

/-- The premise from its `Nat` form. -/
theorem al_of_toNat {n : Nat} {a : BitVec 64} (h : a.toNat % n = 0) : EvTree.naturallyAligned n a = true := by
  simp [EvTree.naturallyAligned, h]

/-- The `Nat` form of the premise. -/
theorem toNat_of_al {n : Nat} {a : BitVec 64} (h : EvTree.naturallyAligned n a = true) : a.toNat % n = 0 := by
  simpa [EvTree.naturallyAligned] using h

/-- A 16-aligned address is 8-aligned. -/
theorem al8_of_al16 {a : BitVec 64} (h : EvTree.naturallyAligned 16 a = true) : EvTree.naturallyAligned 8 a = true :=
  al_of_toNat (by have := toNat_of_al h; omega)

/-- `a + k` is `n`-aligned when `a` is and `n ∣ k`, `n ∣ 2 ^ 64`. -/
theorem al_add {n : Nat} {a : BitVec 64} {k : Nat} (ha : a.toNat % n = 0) (hk : k % n = 0) (hn : 2 ^ 64 % n = 0) :
    EvTree.naturallyAligned n (a + BitVec.ofNat 64 k) = true := by
  apply al_of_toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : (a.toNat + k % 2 ^ 64) % n = 0 := by
    rw [Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hn), hk, Nat.zero_mod]
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hn), h1]

/-- An 8-aligned word plus a multiple of 8 is 8-aligned (`toNat` form). -/
theorem toNat_add8 {a : BitVec 64} {k : Nat} (ha : a.toNat % 8 = 0) (hk : k % 8 = 0) :
    (a + BitVec.ofNat 64 k).toNat % 8 = 0 :=
  toNat_of_al (al_add ha hk (by decide))

/-- `BitVec.ofNat 64 x` is 8-aligned when `x` is. -/
theorem al_ofNat {x : Nat} (h : x % 8 = 0) : EvTree.naturallyAligned 8 (BitVec.ofNat 64 x) = true := by
  apply al_of_toNat
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), h]

/-- **A reference word is 8-aligned** when every placed label is: `ValRep`
of `loc sa 0` is the label's base plus `8 · offset`. -/
theorem al_of_valRep {lbl : WeakMem.AllocLabel → Option Nat} (hlbl8 : ∀ l a, lbl l = some a → a % 8 = 0)
    {sa : WeakMem.Address} {v : Nat} (h : Scc.Sem.ValRep lbl (.loc sa 0) v) : v % 8 = 0 := by
  obtain ⟨-, x, hx, rfl⟩ := Scc.Sem.RefRep.exact_iff.mp h
  simp only [Scc.Sem.wordAddr, Option.map_eq_some_iff] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  have := hlbl8 _ _ hb
  omega

end Spike.Lib.Align

/-- Discharge `EvTree.naturallyAligned n a = true` (rule H) from the context. -/
macro "spike_al" : tactic => `(tactic| first
  | assumption
  | rfl
  | exact Spike.Lib.Align.al_of_toNat (by assumption)
  | exact Spike.Lib.Align.al8_of_al16 (by assumption)
  | (refine Spike.Lib.Align.al_of_toNat ?_
     try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Int64.toBitVec_ofNat] at *
     omega))

/-- Discharge `n % 8 = 0`-style facts from the context. -/
macro "spike_al_nat" : tactic => `(tactic| first
  | assumption
  | rfl
  | omega)
