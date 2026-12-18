import Binman.AbTraceJ
import Binman.WitTB3
import Binman.CexTBL

/-!
# TB-L with its second clause restricted to the handshakes

`TBLh` is TB-L (`TBL`) with the second clause (`ab`: while a phase lasts for ever, a `validate`
fails after a slow-path verdict only finitely often) required only of the handshake phases H1 and H3
(`h1wait`, `h3wait`). Marking does not need the clause (`mark_endsJ`); the handshake theorems use it
only for a phase that lasts for ever, which is then `h1wait` or `h3wait` (`TBLh.toTBL`). `TBLh` is
weaker than `TBL` (`TBL.toH`).
-/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design}

/-- TB-L with the second clause required only of H1 and H3. -/
structure TBLh (ρ : Nat → SRG) : Prop where
  thr : ∀ u, InfOft (fun n => ∀ t, (ρ n).s.cpu t = (ρ n).s.cpu u → (ρ n).rg t = none)
  ab : ∀ n, ((ρ n).s.cp = .h1wait ∨ (ρ n).s.cp = .h3wait) →
    (∀ m, n ≤ m → (ρ m).s.cp = (ρ n).s.cp) →
    ∃ N, n ≤ N ∧ ∀ m, N ≤ m → ¬ SlowFail (ρ m) (ρ (m + 1))

/-- `TBLh` is weaker than `TBL`. -/
theorem TBL.toH {ρ : Nat → SRG} (L : TBL ρ) : TBLh ρ := ⟨L.thr, fun n _ h => L.ab n h⟩

/-- Along a run that stays in H1 (or H3) from some point on, `TBLh` gives `TBL`: a phase that lasts
for ever from any point is that one. -/
theorem TBLh.toTBL {ρ : Nat → SRG} (L : TBLh ρ) {n : Nat} {c : CP} (hc : c = .h1wait ∨ c = .h3wait)
    (hw : ∀ m, n ≤ m → (ρ m).s.cp = c) : TBL ρ where
  thr := L.thr
  ab n' hn' := by
    have e : (ρ n').s.cp = c := by rw [← hn' (max n n') (by omega)]; exact hw _ (by omega)
    exact L.ab n' (by rw [e]; exact hc) hn'

/-- **Liveness under `TBLh`, marking**: `mark_endsRG` with `TBLh` (`mark_endsJ`). -/
theorem mark_endsRGh (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = false) {ρ : Nat → SRG}
    (hr : RunRG C D ρ) (F : MFairRG C D ρ) (L : TBLh ρ) (hA : Abandon C (fun n => (ρ n).s))
    (hD : DFin (fun n => (ρ n).s)) {n : Nat} (h : (ρ n).s.cp = .trace) :
    ∃ m, n ≤ m ∧ (ρ m).s.cp = .ended :=
  mark_endsJ hf4 hf5 hfs hr F L.thr hA hD h

/-- **Liveness under `TBLh`, the first handshake**: `hs_endsRG` with `TBLh`. -/
theorem hs_endsRGh (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {ρ : Nat → SRG}
    (hr : RunRG C D ρ) (F : HFairRG C ρ) (L : TBLh ρ) (hP : PrioRG C ρ)
    (hD : DFin (fun n => (ρ n).s)) {n : Nat} (h : (ρ n).s.cp = .h1wait) :
    ∃ m, n ≤ m ∧ (ρ m).s.cp = .trace := by
  refine Classical.byContradiction fun hno => ?_
  have hw : ∀ m, n ≤ m → (ρ m).s.cp = .h1wait := by
    intro m hm
    induction m with
    | zero => have : n = 0 := by omega
              subst this; exact h
    | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm; exact h
      · have ihm := ih (by omega)
        rcases img_phase hr m (P := fun s s' => s.cp = .h1wait → s'.cp = .h1wait ∨ s'.cp = .trace)
          (fun s s' l hR hst hh => (h1_cp (Inv.ofReach hf4 hf5 hR).ep hst hh).1)
          (fun _ h => .inl h) with e | e
        · rcases e ihm with e | e
          · exact e
          · exact absurd ⟨m + 1, by omega, e⟩ hno
        · rw [e]; exact ihm
  exact hno (hs_endsRG hf4 hf5 hnc hr F (L.toTBL (.inl rfl) hw) hP hD h)

/-- **Liveness under `TBLh`, the third handshake**: `hs3_endsRG` with `TBLh`. -/
theorem hs3_endsRGh (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {ρ : Nat → SRG}
    (hr : RunRG C D ρ) (F : HFairRG C ρ) (L : TBLh ρ) (hP : PrioRG C ρ)
    (hD : DFin (fun n => (ρ n).s)) {n : Nat} (h : (ρ n).s.cp = .h3wait) :
    ∃ m, n ≤ m ∧ (ρ m).s.cp = .copy := by
  refine Classical.byContradiction fun hno => ?_
  have hw : ∀ m, n ≤ m → (ρ m).s.cp = .h3wait := by
    intro m hm
    induction m with
    | zero => have : n = 0 := by omega
              subst this; exact h
    | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm; exact h
      · have ihm := ih (by omega)
        rcases img_phase hr m (P := fun s s' => s.cp = .h3wait → s'.cp = .h3wait ∨ s'.cp = .copy)
          (fun s s' l hR hst hh => (h3_cp (Inv.ofReach hf4 hf5 hR).ep hst hh).1)
          (fun _ h => .inl h) with e | e
        · rcases e ihm with e | e
          · exact e
          · exact absurd ⟨m + 1, by omega, e⟩ hno
        · rw [e]; exact ihm
  exact hno (hs3_endsRG hf4 hf5 hnc hr F (L.toTBL (.inr rfl) hw) hP hD h)

/-- `TBLh` is not vacuous: the run of `WitTB3.sat` (a torn read in it, marking ends) meets it. -/
theorem WitTB3.satH : TBLh WitTB3.ρ := WitTB3.sat.2.2.2.1.toH

/-- The CPU clause stays needed under `TBLh`: the run of `CexTBL.starved` meets the second clause
of `TBLh` and every hypothesis of `hs_endsRGh` but the first clause, and H1 never ends. -/
theorem CexTBL.thr_neededH : ¬ ∀ (ρ : Nat → SRG), RunRG CexTBL.C CexTBL.D ρ → HFairRG CexTBL.C ρ →
    (∀ n, ((ρ n).s.cp = .h1wait ∨ (ρ n).s.cp = .h3wait) → (∀ m, n ≤ m → (ρ m).s.cp = (ρ n).s.cp) →
      ∃ N, n ≤ N ∧ ∀ m, N ≤ m → ¬ SlowFail (ρ m) (ρ (m + 1))) →
    PrioRG CexTBL.C ρ → DFin (fun n => (ρ n).s) → (ρ 0).s.cp = .h1wait →
    ∃ m, (ρ m).s.cp = .trace := fun H => by
  obtain ⟨hr, hf, hp, hd, hab, _, _, hst⟩ := CexTBL.starved
  obtain ⟨m, hm⟩ := H CexTBL.ρ hr hf (fun n _ _ => hab n) hp hd (hst 0)
  rw [hst m] at hm; cases hm

end

end Binman
