import Binman.TornLive
import Binman.CexTB

/-!
# Counterexample (liveness under TB-L): weak fairness of the wave's safe point does not end marking

One thread on one CPU, at the last stage of a final round, before its acknowledgement. Forever it
loads a field torn (`rl`, fast-path verdict) and its `validate` fails (`rx`, the destination is
dead), so the run alternates between two register states with the same base state. The thread's
acknowledgement `rA5` is enabled only between its windows: weakly fair (it is disabled infinitely
often), never taken, so marking never ends. Every other hypothesis of `mark_endsRG` holds: the run
meets TB-L (`TBL`: no window on the CPU infinitely often, and no failed `validate` after a
slow-path verdict) and every other fairness clause (`MFairRGw`: `MFairRG` with the
acknowledgement only weakly fair). So the strong fairness of the steps a window blocks, in
`MFairRG`, is needed (`weak_fails`).
-/

namespace Binman
namespace CexTB3

open Classical
open CexTB

noncomputable section

theorem q1 : Reach C D s1 := .step .init (
  (Step.al init 0 0 1 (by cz) (by cz) (by cz) (by intro u; simp [C]; omega)))
theorem q2 : Reach C D s2 := .step q1 (
  (Step.al s1 0 1 2 (by cz) (by cz) (by cz) (by intro u; simp [C]; omega)))
theorem q3 : Reach C D s3 := .step q2 (
  (Step.st s2 0 false 0 0 1 1 0 1 (by cz) (by cz) (by cz) (by cz) (by cz)))
theorem q4 : Reach C D s4 := .step q3 ( (Step.nul s3 0 false 1 (by cz) (by cz)))
theorem q5 : Reach C D s5 := .step q4 (
  (Step.h1 s4 (by cz) ⟨lt1 (by cz), lt1 (by cz)⟩ (by cz)))
theorem q6 : Reach C D s6 := .step q5 (
  (Step.ck s5 0 (fun _ => False) (by cz) (by cz) (by cz) (by cz) (by cz) (by cz) (by cz)
    (lt1 (by cz))))
theorem q7 : Reach C D s7 := .step q6 (
  (Step.h1c s6 (by cz) ⟨lt1 (by cz), lt1 (by cz)⟩))
theorem q8 : Reach C D s8 := .step q7 ( (Step.fl s7 0 (by cz)))
theorem q9 : Reach C D s9 := .step q8 (
  (Step.tr s8 1 (by cz) (by cy; exact ⟨0, ⟨1, 0, by simp⟩, by decide⟩) rfl (by cz)))
theorem q10 : Reach C D s10 := .step q9 (
  (Step.tr s9 2 (by cz) (by cz) rfl (by cz)))
theorem q11 : Reach C D s11 := .step q10 ( (Step.rS s10 (by cz) (by cz)))
theorem q12 : Reach C D s12 := .step q11 (
  (Step.rB5 s11 0 (by cz) (by cz) (by cz) (by cz)))
theorem q13 : Reach C D s13 := .step q12 (
  (Step.rQ5 s12 (by cz) (by cz) (lt1 (by cz)) (by cz) (lt1 (by cz))))

/-- `MFairRG` with the thread's acknowledgement only weakly fair. -/
structure MFairRGw (C : Cfg) (D : Design) (ρ : Nat → SRG) : Prop where
  sl : ∀ t h a f j sr x e o, SFair
    (fun n => (ρ n).s.pc t h = .slow a f j sr (.ptr x e o) ∧ (ρ n).rg t = none)
    (fun n => (ρ (n + 1)).s.pc t h ≠ .slow a f j sr (.ptr x e o))
  hl : ∀ t h a f j sr v w, SFair (fun n => (ρ n).s.pc t h = .heal a f j sr v w ∧ (ρ n).rg t = none)
    (fun n => (ρ (n + 1)).s.pc t h ≠ .heal a f j sr v w)
  frC : ∀ t i, t < C.nt → WFair (fun n => (ρ n).s.deep t i) (fun n => ¬ (ρ (n + 1)).s.deep t i)
  scP : ∀ t, t < C.nt → WFair
    (fun n => (ρ n).s.parked t ∧ (ρ n).s.seen t < (ρ n).s.ep ∧ ∀ i, ¬ (ρ n).s.deep t i)
    (fun n => (ρ (n + 1)).s.seen t = (ρ (n + 1)).s.ep)
  fl : ∀ c, c < C.nc → WFair (fun _ => True) (fun n => ∀ x, ¬ (ρ (n + 1)).s.buf c x)
  tr : ∀ x, WFair (fun n => (ρ n).s.cp = .trace ∧ (ρ n).s.q x ∧ (ρ n).s.sc = none)
    (fun n => (ρ (n + 1)).img = trSt (ρ n).img x)
  rS : WFair (fun n => (ρ n).s.cp = .trace ∧ (ρ n).s.rstage = 0)
    (fun n => (ρ (n + 1)).s.rstage = 1)
  rB5 : ∀ c, c < C.nc → WFair (fun n => (ρ n).s.rstage = 1 ∧ ∀ x, ¬ (ρ n).s.buf c x)
    (fun n => (ρ (n + 1)).s.rbuf c)
  rQ5 : WFair (fun n => (ρ n).s.rstage = 1 ∧ (∀ c, c < C.nc → (ρ n).s.rbuf c) ∧
      (∀ x, ¬ (ρ n).s.q x) ∧ ∀ t, t < C.nt → (ρ n).s.seen t = (ρ n).s.ep ∧ ∀ i, ¬ (ρ n).s.deep t i)
    (fun n => (ρ (n + 1)).s.rstage = 2)
  rA5 : ∀ t, t < C.nt → WFair (fun n => (ρ n).s.rstage = 2 ∧
      ((ρ n).s.parked t ∨ ((ρ n).s.pc t false = .idle ∧ (ρ n).s.pc t true = .idle)) ∧
      (ρ n).rg t = none)
    (fun n => (ρ (n + 1)).s.rack t)
  rE5 : WFair (fun n => rE5En C D (ρ n).s) (fun n => (ρ (n + 1)).s.cp = .ended)
  rX : WFair (fun n => RFail C (ρ n).s) (fun n => (ρ (n + 1)).s.rstage = 0)

/-- The torn read: field 0 of object 1 (slot 0) into slot 1, fast-path verdict. -/
def rW : RW := ⟨false, 1, 0, 1, s13.slot 0 0, s13.fld 1 0, (s13.fld 1 0).good (s13.seen 0)⟩

def SA : SRG := ⟨s13, fun _ => none⟩
def SB : SRG := ⟨s13, upd (fun _ => none) 0 (some rW)⟩

/-- The run: the two states in turn. -/
def ρ (n : Nat) : SRG := if n % 2 = 0 then SA else SB

theorem hb : rW.b = true := by simp only [rW]; cz
theorem hslot : s13.slot 0 0 = .ptr 1 1 1 := by cz
theorem hnull : s13.slot 0 1 = .null := by cz

theorem hfail : failR s13 0 rW = s13 := by
  simp only [failR, hb, ite_true, show rW.j = 1 from rfl]
  rw [show upd s13.slot 0 (upd (s13.slot 0) 1 .null) = s13.slot from by
    funext u i; by_cases hu : u = 0
    · subst hu; by_cases hi : i = 1
      · subst hi; simp [upd, hnull]
      · simp [upd, hi]
    · simp [upd, hu]]

theorem hrg : upd (upd (fun _ => (none : Option RW)) 0 (some rW)) 0 none = fun _ => none := by
  funext u; by_cases hu : u = 0 <;> simp [upd, hu]

theorem stepA : StepRG C D SA { mu := fun y => y = 1 } SB :=
  StepRG.rl SA 0 false 0 0 1 1 1 1 rfl (by simp only [SA]; cz) (by simp only [SA]; cz)
    (by simp only [SA]; cz) hslot

theorem stepB : StepRG C D SB {} SA := by
  have := StepRG.rx (C := C) (D := D) SB 0 rW (by simp [SB, upd])
  simp only [SB, hfail, hrg] at this
  exact this

theorem ρ_s (n : Nat) : (ρ n).s = s13 := by unfold ρ; split <;> rfl

theorem run : RunRG C D ρ := by
  refine ⟨by simp only [ρ, Nat.zero_mod, ite_true]; exact Reach.toRG q13, fun n => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h' : (n + 1) % 2 = 1 := by omega
    exact ⟨_, by simp only [ρ, h, h', ite_true]; exact stepA⟩
  · have h' : (n + 1) % 2 = 0 := by omega
    exact ⟨_, by simp only [ρ, h, h', ite_true]; simp; exact stepB⟩

theorem wf_const {E P : Prop} (h : E → P) : WFair (fun _ => E) (fun _ => P) :=
  fun ⟨K, hK⟩ n => ⟨n, Nat.le_refl _, h (hK K (Nat.le_refl _))⟩

theorem sf_const {E P : Prop} (h : E → P) : SFair (fun _ => E) (fun _ => P) :=
  fun he n => let ⟨m, hm, e⟩ := he n; ⟨m, hm, h e⟩

theorem rg_even {n : Nat} (h : n % 2 = 0) (t : Nat) : (ρ n).rg t = none := by simp [ρ, h, SA]

theorem rg_odd {n : Nat} (h : n % 2 = 1) : (ρ n).rg 0 = some rW := by simp [ρ, h, SB, upd]

theorem tbl : TBL ρ where
  thr _ := fun B => ⟨2 * B, by omega, fun t _ => rg_even (by omega) t⟩
  ab n _ := ⟨n, Nat.le_refl _, fun m _ ⟨t, r, e, hrb, _, _⟩ => by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [rg_even h] at e; cases e
    · by_cases ht : t = 0
      · subst ht; rw [rg_odd h] at e; cases e; rw [hb] at hrb; cases hrb
      · simp [ρ, h, SB, upd, ht] at e⟩

theorem c0 {c : Nat} (hc : c < C.nc) : c = 0 := by simp [C] at hc; omega
theorem t0 {t : Nat} (ht : t < C.nt) : t = 0 := by simp [C] at ht; omega

theorem fair : MFairRGw C D ρ where
  sl _ _ _ _ _ _ _ _ _ := fun he => by
    obtain ⟨m, _, hm⟩ := he 0; have h1 := hm.1; rw [ρ_s] at h1; exact absurd h1 (by cz)
  hl _ _ _ _ _ _ _ _ := fun he => by
    obtain ⟨m, _, hm⟩ := he 0; have h1 := hm.1; rw [ρ_s] at h1; exact absurd h1 (by cz)
  frC _ _ _ := by simp only [ρ_s]; exact wf_const (fun h => absurd h (by cz))
  scP _ _ := by simp only [ρ_s]; exact wf_const (fun h => absurd h.1 (by cz))
  fl c hc := by
    simp only [ρ_s]; exact wf_const (fun _ => by obtain rfl := c0 hc; intro x; cz)
  tr x := fun ⟨K, hK⟩ => absurd (by have := hK K (Nat.le_refl _); simp only [ρ_s] at this
                                    exact this.2.1) (by cz : ¬ s13.q x)
  rS := by simp only [ρ_s]; exact wf_const (fun h => absurd h.2 (by cz))
  rB5 _ _ := by simp only [ρ_s]; exact wf_const (fun h => absurd h.1 (by cz))
  rQ5 := by simp only [ρ_s]; exact wf_const (fun h => absurd h.1 (by cz))
  rA5 t ht := by
    obtain rfl := t0 ht
    apply wfair_of_inf_dis
    intro B
    refine ⟨2 * B + 1, by omega, fun h => ?_⟩
    have h3 := h.2.2
    rw [rg_odd (by omega)] at h3; cases h3
  rE5 := by simp only [ρ_s]; exact wf_const (fun h => absurd (h.2.2.1 0 (by simp [C])) (by cz))
  rX := by simp only [ρ_s]; exact wf_const (fun h => absurd (h.2.1 0 (by simp [C])) (by cz))

theorem not_strong : ¬ MFairRG C D ρ := fun F => by
  have hs := F.rA5 0 (by simp [C])
  apply not_sfair (en := fun n => (ρ n).s.rstage = 2 ∧
      ((ρ n).s.parked 0 ∨ ((ρ n).s.pc 0 false = .idle ∧ (ρ n).s.pc 0 true = .idle)) ∧
      (ρ n).rg 0 = none) (tk := fun n => (ρ (n + 1)).s.rack 0) _ _ hs
  · intro B; refine ⟨2 * B, by omega, ?_⟩
    show (ρ (2 * B)).s.rstage = 2 ∧ _ ∧ _
    simp only [ρ_s]; exact ⟨by cz, .inr ⟨by cz, by cz⟩, rg_even (by omega) 0⟩
  · intro n; show ¬ (ρ (n + 1)).s.rack 0; simp only [ρ_s]; cz

theorem never (n : Nat) : (ρ n).s.cp = .trace := by simp only [ρ_s]; cz

/-- **Strong fairness is needed:** `mark_endsRG` with the thread's acknowledgement only weakly
fair is false. -/
theorem weak_fails : ¬ ∀ (ρ : Nat → SRG), RunRG C D ρ → MFairRGw C D ρ → TBL ρ →
    Abandon C (fun n => (ρ n).s) → DFin (fun n => (ρ n).s) → (ρ 0).s.cp = .trace →
    ∃ m, (ρ m).s.cp = .ended := fun H => by
  obtain ⟨m, hm⟩ := H ρ run fair tbl
    (fun n _ h1 => by simp only [ρ_s] at h1; exact absurd h1 (by cz))
    (fun n t => ⟨0, fun i _ => by simp only [ρ_s]; cz⟩) (never 0)
  rw [never m] at hm; cases hm

end

end CexTB3
end Binman
