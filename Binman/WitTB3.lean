import Binman.CexTB3

/-!
# Witness (liveness under TB-L): the hypotheses of `mark_endsRG` are jointly satisfiable

A run of the register system that meets every hypothesis of `mark_endsRG` (`RunRG`, `MFairRG`,
`TBL`, `Abandon`, `DFin`, from the start of tracing) and the hypotheses of `hs_endsRG` other than
the phase premise (`HFairRG`, `PrioRG`), and in which marking ends. One thread on one CPU, at the
last stage of a final round (the state `s13` of `CexTB`): the thread loads a field torn and its
`validate` fails, then it acknowledges (`rA5`), the round ends (`rE5`), and the run stays at the
end of marking (`rX` with no round open changes nothing). So the strong fairness and TB-L clauses
are not vacuous: they hold of a run with a torn read in it (`sat`).
-/

namespace Binman
namespace WitTB3

open Classical
open CexTB CexTB3

noncomputable section

theorem q14 : Reach C D s14 := .step q13 (
  (Step.rA5 s13 0 (by cz) (by cz) (by cz) (by cz)))
theorem q15 : Reach C D s15 := .step q14 (
  (Step.rE5 s14 (by cz) (by cz) (lt1 (by cz)) (lt1 (by cz)) (by cz) (by cz)))

def S0 : SRG := ⟨s13, fun _ => none⟩
def S14 : SRG := ⟨s14, fun _ => none⟩
def S15 : SRG := ⟨s15, fun _ => none⟩

/-- The run: a torn read that fails, the acknowledgement, the end of the round, then the end of
marking for ever. -/
def ρ (n : Nat) : SRG :=
  match n with
  | 0 => S0
  | 1 => SB
  | 2 => S0
  | 3 => S14
  | _ => S15

theorem s15_rX : Step C D s15 {} s15 := by
  have h := Step.rX (C := C) (D := D) s15
  have e : ({ s15 with rstage := 0 } : St) = s15 := by
    have h0 : s15.rstage = 0 := by cz
    rw [← h0]
  rw [e] at h; exact h

theorem run : RunRG C D ρ := by
  refine ⟨Reach.toRG q13, fun n => ?_⟩
  match n with
  | 0 => exact ⟨_, stepA⟩
  | 1 => exact ⟨_, stepB⟩
  | 2 => exact ⟨_, .base S0 _ _ (Step.toW_free (Step.rA5 s13 0 (by cz) (by cz) (by cz) (by cz)))⟩
  | 3 => exact ⟨_, .base S14 _ _ (Step.toW_free
            (Step.rE5 s14 (by cz) (by cz) (lt1 (by cz)) (lt1 (by cz)) (by cz) (by cz)))⟩
  | n + 4 => exact ⟨_, .base S15 _ _ (Step.toW_free s15_rX)⟩

theorem tail {n : Nat} (h : 4 ≤ n) : ρ n = S15 := by
  match n, h with
  | n + 4, _ => rfl

theorem tail_s {n : Nat} (h : 4 ≤ n) : (ρ n).s = s15 := by rw [tail h]; rfl

theorem wf_end {en tk : Nat → Prop} (h : ∀ n, 4 ≤ n → ¬ en n) : WFair en tk :=
  fun ⟨K, hK⟩ => absurd (hK (max K 4) (by omega)) (h _ (by omega))

theorem sf_end {en tk : Nat → Prop} (h : ∀ n, 4 ≤ n → ¬ en n) : SFair en tk := fun hi =>
  let ⟨m, hm, e⟩ := hi 4; absurd e (h m hm)

theorem wf_tk {en tk : Nat → Prop} (h : ∀ n, 4 ≤ n → tk n) : WFair en tk := fun _ n =>
  ⟨n + 4, by omega, h _ (by omega)⟩

theorem fair : MFairRG C D ρ where
  sl _ _ _ _ _ _ _ _ _ := sf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  hl _ _ _ _ _ _ _ _ := sf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  frC _ _ _ := wf_end (fun n hn h => by rw [tail_s hn] at h; revert h; cz)
  scP _ _ := wf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  fl c hc := wf_tk (fun n hn => by obtain rfl := c0 hc; rw [tail_s (by omega)]; intro x; cz)
  tr x := wf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  rS := wf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  rB5 _ _ := wf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  rQ5 := wf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  rA5 _ _ := sf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  rE5 := wf_end (fun n hn h => by have h1 := h.2.1; rw [tail_s hn] at h1; revert h1; cz)
  rX := wf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)

theorem hfair : HFairRG C ρ where
  sl _ _ _ _ _ _ _ _ _ := sf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  hl _ _ _ _ _ _ _ _ := sf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  frC _ _ _ := wf_end (fun n hn h => by rw [tail_s hn] at h; revert h; cz)
  ck t ht := sf_end (fun n hn h => by
    obtain rfl := t0 ht
    have h1 := h.1.2.2.2.2.2.1; rw [tail_s hn] at h1; revert h1; cz)
  cAck c hc := wf_end (fun n hn h => by
    obtain rfl := c0 hc
    have h1 := h.2 0 (by simp [C]); rw [tail_s hn] at h1; revert h1; cz)
  h1c := wf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)
  h3c := wf_end (fun n hn h => by have h1 := h.1; rw [tail_s hn] at h1; revert h1; cz)

theorem rg_none_or {n : Nat} : (ρ n).rg = (fun _ => none) ∨ n = 1 := by
  match n with
  | 0 => exact .inl rfl
  | 1 => exact .inr rfl
  | 2 => exact .inl rfl
  | 3 => exact .inl rfl
  | n + 4 => exact .inl rfl

theorem tbl : TBL ρ where
  thr _ := fun B => ⟨B + 4, by omega, fun t _ => by rw [tail (by omega)]; rfl⟩
  ab n _ := ⟨n + 4, by omega, fun m hm ⟨t, r, e, _, _, _⟩ => by rw [tail (by omega)] at e; cases e⟩

theorem prio : PrioRG C ρ := fun n t h ht _ hpend _ => by
  exfalso
  obtain ⟨u, hu, _, _, hlt⟩ := hpend
  have hu0 : u = 0 := by simp [C] at hu; omega
  subst hu0
  match n with
  | 0 => revert hlt; simp only [ρ, S0]; cz
  | 1 => revert hlt; simp only [ρ, SB]; cz
  | 2 => revert hlt; simp only [ρ, S0]; cz
  | 3 => revert hlt; simp only [ρ, S14]; cz
  | n + 4 => revert hlt; simp only [ρ, S15]; cz

theorem abandon : Abandon C (fun n => (ρ n).s) := fun n h0 h1 => by
  match n with
  | 0 => exact absurd h1 (by simp only [ρ, SB]; cz)
  | 1 => exact absurd h1 (by simp only [ρ, S0]; cz)
  | 2 => exact absurd h1 (by simp only [ρ, S14]; cz)
  | 3 => left; simp only [ρ, S15]; cz
  | n + 4 => exact absurd (by simp only [ρ, S15]; cz) h0

theorem dfin : DFin (fun n => (ρ n).s) := fun n t => ⟨0, fun i _ => by
  match n with
  | 0 => simp only [ρ, S0]; cz
  | 1 => simp only [ρ, SB]; cz
  | 2 => simp only [ρ, S0]; cz
  | 3 => simp only [ρ, S14]; cz
  | n + 4 => simp only [ρ, S15]; cz⟩

/-- **The hypotheses of `mark_endsRG` hold of a run with a torn read in it, from the start of
tracing, and marking ends; `HFairRG` and `PrioRG` hold of it too.** -/
theorem sat : RunRG C D ρ ∧ MFairRG C D ρ ∧ HFairRG C ρ ∧ TBL ρ ∧ PrioRG C ρ ∧
    Abandon C (fun n => (ρ n).s) ∧ DFin (fun n => (ρ n).s) ∧ (ρ 0).s.cp = .trace ∧
    (∃ t r, (ρ 1).rg t = some r) ∧ (ρ 4).s.cp = .ended :=
  ⟨run, fair, hfair, tbl, prio, abandon, dfin, by simp only [ρ, S0]; cz,
    ⟨0, rW, by simp [ρ, SB, upd]⟩, by simp only [ρ, S15]; cz⟩

end

end WitTB3
end Binman
