import Binman.TornLive

/-!
# Counterexample (liveness under TB-L): windows that overlap for ever on one CPU starve H1

Design: F4 and F5 on. Two threads on one CPU, each address its own region. Each thread allocates
an object into its slot 0, then H1 starts. From then on the two threads take turns: each loads
field 0 of its object torn into its slot 1 (`rl`, fast-path verdict) and its `validate` fails
(`rx`, the destination is dead), and each opens its next window before the other closes its
own. So each thread is out of a window infinitely often (`own_free`), but at every step some
window is open on the CPU (`win`). The checkpoint `ck` of either thread needs no window open on
its CPU (rule R-TB): it is never enabled, H1 never completes, and the run stays in `h1wait`.
Every other hypothesis of `hs_endsRG` holds: `HFairRG` (`fair`), `PrioRG` (`prio`, no context
starts an operation on the image: a fast-path window leaves the image's program counters
unchanged), `DFin`, and the second clause of TB-L (`TBL.ab`: no `validate` fails after a
slow-path verdict). Only the first clause (`TBL.thr`) fails (`not_thr`). So the clause is
needed, and a safe point on each thread's own back edge is not enough: no CPU may be busy with
windows for ever (`thr_needed`).
-/

namespace Binman
namespace CexTBL

open Classical

noncomputable section

def C : Cfg := { nt := 2, nc := 1, reg := id, nf := 8, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

theorem lt1 {P : Nat → Prop} (h : P 0) : ∀ u, u < 1 → P u := by
  intro u hu; have : u = 0 := by omega
  subst this; exact h

theorem lt2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ u, u < 2 → P u := by
  intro u hu
  match u, hu with
  | 0, _ => exact h0
  | 1, _ => exact h1

def s1 : St := alSt C D init 0 0 1
def s2 : St := alSt C D s1 1 0 2
def s3 : St := { s2 with ep := s2.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }

macro "cx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, St.hsDone, upd, init, C, D,
  alSt, isMark, colOf, Ref.good, s1, s2, s3])

theorem q1 : Reach C D s1 :=
  .step .init (Step.al init 0 0 1 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
theorem q2 : Reach C D s2 :=
  .step q1 (Step.al s1 1 0 2 (by cx) (by cx) (by cx) (by intro u; simp [C]; omega))
theorem q3 : Reach C D s3 :=
  .step q2 (Step.h1 s2 (by cx) ⟨lt2 (by cx) (by cx), lt1 (by cx)⟩ (by cx))

/-- The torn reads: field 0 of the thread's object (slot 0) into slot 1, fast-path verdict. -/
def r0 : RW := ⟨false, 1, 0, 1, s3.slot 0 0, s3.fld 1 0, (s3.fld 1 0).good (s3.seen 0)⟩
def r1 : RW := ⟨false, 2, 0, 1, s3.slot 1 0, s3.fld 2 0, (s3.fld 2 0).good (s3.seen 1)⟩

def g0 : Nat → Option RW := upd (fun _ => none) 0 (some r0)
def g01 : Nat → Option RW := upd g0 1 (some r1)
def g1 : Nat → Option RW := upd (fun _ => none) 1 (some r1)

/-- Thread 0's window open; both open; thread 1's open. -/
def SA : SRG := ⟨s3, g0⟩
def SB : SRG := ⟨s3, g01⟩
def SC : SRG := ⟨s3, g1⟩

/-- The run: `SA SB SC SB`, repeated. -/
def ρ (n : Nat) : SRG := if n % 2 = 1 then SB else if n % 4 = 0 then SA else SC

theorem hb0 : r0.b = true := by simp only [r0]; cx
theorem hb1 : r1.b = true := by simp only [r1]; cx
theorem hsl0 : s3.slot 0 0 = .ptr 1 0 1 := by cx
theorem hsl1 : s3.slot 1 0 = .ptr 2 0 2 := by cx
theorem hn0 : s3.slot 0 1 = .null := by cx
theorem hn1 : s3.slot 1 1 = .null := by cx
theorem hcpu (u : Nat) : s3.cpu u = 0 := by cx

theorem fail_same {t : Nat} {r : RW} (hb : r.b = true) (hj : r.j = 1) (hn : s3.slot t 1 = .null) :
    failR s3 t r = s3 := by
  simp only [failR, hb, ite_true, hj]
  rw [show upd s3.slot t (upd (s3.slot t) 1 .null) = s3.slot from by
    funext u i; by_cases hu : u = t
    · subst hu; by_cases hi : i = 1
      · subst hi; simp [upd, hn]
      · simp [upd, hi]
    · simp [upd, hu]]

theorem e1 : upd g01 0 none = g1 := by
  funext u; by_cases h0 : u = 0 <;> by_cases h1 : u = 1 <;> simp_all [g01, g0, g1, upd]
theorem e2 : upd g1 0 (some r0) = g01 := by
  funext u; by_cases h0 : u = 0 <;> by_cases h1 : u = 1 <;> simp_all [g01, g0, g1, upd]
theorem e3 : upd g01 1 none = g0 := by
  funext u; by_cases h0 : u = 0 <;> by_cases h1 : u = 1 <;> simp_all [g01, g0, upd]

theorem st0 : StepRG C D ⟨s3, fun _ => none⟩ { mu := fun y => y = 1 } SA :=
  StepRG.rl _ 0 false 0 0 1 1 0 1 rfl (by cx) (by cx) (by cx) hsl0

theorem stAB : StepRG C D SA { mu := fun y => y = 2 } SB :=
  StepRG.rl SA 1 false 0 0 1 2 0 2 (by simp [SA, g0, upd]) (by simp only [SA]; cx)
    (by simp only [SA]; cx) (by simp only [SA]; cx) hsl1

theorem stBC : StepRG C D SB {} SC := by
  have h : StepRG C D SB {} ⟨failR s3 0 r0, upd g01 0 none⟩ :=
    StepRG.rx SB 0 r0 (by simp [SB, g01, g0, upd])
  rw [fail_same hb0 rfl hn0, e1] at h; exact h

theorem stCB : StepRG C D SC { mu := fun y => y = 1 } SB := by
  have h : StepRG C D SC { mu := fun y => y = 1 } ⟨s3, upd g1 0 (some r0)⟩ :=
    StepRG.rl SC 0 false 0 0 1 1 0 1 (by simp [SC, g1, upd]) (by simp only [SC]; cx)
      (by simp only [SC]; cx) (by simp only [SC]; cx) hsl0
  rw [e2] at h; exact h

theorem stBA : StepRG C D SB {} SA := by
  have h : StepRG C D SB {} ⟨failR s3 1 r1, upd g01 1 none⟩ :=
    StepRG.rx SB 1 r1 (by simp [SB, g01, upd])
  rw [fail_same hb1 rfl hn1, e3] at h; exact h

theorem ρA {n : Nat} (h : n % 4 = 0) : ρ n = SA := by
  have : n % 2 = 0 := by omega
  simp [ρ, this, h]
theorem ρB {n : Nat} (h : n % 2 = 1) : ρ n = SB := by simp [ρ, h]
theorem ρC {n : Nat} (h : n % 4 = 2) : ρ n = SC := by
  have : n % 2 = 0 := by omega
  simp [ρ, this, h]

theorem ρ_s (n : Nat) : (ρ n).s = s3 := by unfold ρ; split <;> (try split) <;> rfl

theorem run : RunRG C D ρ := by
  refine ⟨?_, fun n => ?_⟩
  · rw [ρA (by decide : 0 % 4 = 0)]; exact .step (Reach.toRG q3) st0
  · rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
    · rw [ρA h, ρB (by omega)]; exact ⟨_, stAB⟩
    · rw [ρB (by omega), ρC (by omega)]; exact ⟨_, stBC⟩
    · rw [ρC h, ρB (by omega)]; exact ⟨_, stCB⟩
    · rw [ρB (by omega), ρA (by omega)]; exact ⟨_, stBA⟩

theorem rg_cases (n : Nat) : (ρ n).rg = g0 ∨ (ρ n).rg = g01 ∨ (ρ n).rg = g1 := by
  unfold ρ; split
  · exact .inr (.inl rfl)
  · split
    · exact .inl rfl
    · exact .inr (.inr rfl)

/-- Every window of the run holds a fast-path verdict. -/
theorem rg_b {n t : Nat} {r : RW} (e : (ρ n).rg t = some r) : r.b = true := by
  have key : r = r0 ∨ r = r1 := by
    rcases rg_cases n with h | h | h <;> rw [h] at e <;> simp only [g0, g01, g1, upd] at e <;>
      by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> simp_all
  rcases key with rfl | rfl
  · exact hb0
  · exact hb1

/-- At every step a window is open on the CPU (the CPU of both threads). -/
theorem win (n : Nat) : ∃ u, u < C.nt ∧ (ρ n).rg u ≠ none := by
  rcases rg_cases n with h | h | h <;> rw [h]
  · exact ⟨0, by simp [C], by simp [g0, upd]⟩
  · exact ⟨0, by simp [C], by simp [g01, g0, upd]⟩
  · exact ⟨1, by simp [C], by simp [g1, upd]⟩

/-- Each thread is out of a window infinitely often. -/
theorem own_free (t : Nat) (ht : t < C.nt) : InfOft (fun n => (ρ n).rg t = none) := fun B => by
  obtain rfl | rfl := (by simp [C] at ht; omega : t = 0 ∨ t = 1)
  · exact ⟨4 * B + 2, by omega, by show (ρ _).rg 0 = none; rw [ρC (by omega)]; simp [SC, g1, upd]⟩
  · exact ⟨4 * B, by omega, by show (ρ _).rg 1 = none; rw [ρA (by omega)]; simp [SA, g0, upd]⟩

/-- The first clause of TB-L fails. -/
theorem not_thr : ¬ TBL ρ := fun L => by
  obtain ⟨m, _, hm⟩ := L.thr 0 0
  obtain ⟨u, _, hu⟩ := win m
  exact hu (hm u (by simp only [ρ_s, hcpu]))

/-- The second clause of TB-L holds: no `validate` fails after a slow-path verdict. -/
theorem ab (n : Nat) : ∃ N, n ≤ N ∧ ∀ m, N ≤ m → ¬ SlowFail (ρ m) (ρ (m + 1)) :=
  ⟨n, Nat.le_refl _, fun _ _ ⟨_, _, e, hrb, _, _⟩ => by rw [rg_b e] at hrb; cases hrb⟩

theorem img_pc (n : Nat) : (ρ n).img.pc = s3.pc := by
  funext u
  simp only [SRG.img, fillM, fP, ρ_s]
  split
  · rename_i r e; simp only [rg_b e, ite_true]
  · rfl

theorem prio : PrioRG C ρ := fun n t h _ _ _ hi => by
  rw [img_pc] at hi; rw [img_pc, ρ_s, ρ_s]; exact ⟨hi, by cx, rfl⟩

theorem wf_const {E P : Prop} (h : E → P) : WFair (fun _ => E) (fun _ => P) :=
  fun ⟨K, hK⟩ n => ⟨n, Nat.le_refl _, h (hK K (Nat.le_refl _))⟩

theorem fair : HFairRG C ρ where
  sl _ _ _ _ _ _ _ _ _ := fun he => by
    obtain ⟨m, _, hm⟩ := he 0; have h1 := hm.1; rw [ρ_s] at h1; exact absurd h1 (by cx)
  hl _ _ _ _ _ _ _ _ := fun he => by
    obtain ⟨m, _, hm⟩ := he 0; have h1 := hm.1; rw [ρ_s] at h1; exact absurd h1 (by cx)
  frC _ _ _ := by simp only [ρ_s]; exact wf_const (fun h => absurd h (by cx))
  ck _ _ := fun he => by
    obtain ⟨m, _, _, hm⟩ := he 0
    obtain ⟨u, _, hu⟩ := win m
    exact absurd (hm u (by simp only [ρ_s, hcpu])) hu
  cAck c hc := by
    simp only [ρ_s]; refine wf_const (fun h => absurd (h.2 0 (by simp [C]) (by cx)) ?_)
    have : c = 0 := by simp [C] at hc; omega
    subst this; cx
  h1c := by simp only [ρ_s]; exact wf_const (fun h => absurd (h.2.1 0 (by simp [C]) (by cx)) (by cx))
  h3c := by simp only [ρ_s]; exact wf_const (fun h => absurd h.1 (by cx))

theorem dfin : DFin (fun n => (ρ n).s) := fun _ _ => ⟨0, fun _ _ => by simp only [ρ_s]; cx⟩

theorem stays (n : Nat) : (ρ n).s.cp = .h1wait := by rw [ρ_s]; cx

/-- The run: every hypothesis of `hs_endsRG` but the first clause of TB-L, each thread out of a
window infinitely often, and H1 for ever. -/
theorem starved : RunRG C D ρ ∧ HFairRG C ρ ∧ PrioRG C ρ ∧ DFin (fun n => (ρ n).s) ∧
    (∀ n, ∃ N, n ≤ N ∧ ∀ m, N ≤ m → ¬ SlowFail (ρ m) (ρ (m + 1))) ∧
    (∀ t, t < C.nt → InfOft (fun n => (ρ n).rg t = none)) ∧ ¬ TBL ρ ∧
    ∀ n, (ρ n).s.cp = .h1wait :=
  ⟨run, fair, prio, dfin, ab, own_free, not_thr, stays⟩

/-- **The CPU clause of TB-L is needed:** `hs_endsRG` with `TBL.thr` dropped (only `TBL.ab`
kept) is false. -/
theorem thr_needed : ¬ ∀ (ρ : Nat → SRG), RunRG C D ρ → HFairRG C ρ →
    (∀ n, (∀ m, n ≤ m → (ρ m).s.cp = (ρ n).s.cp) →
      ∃ N, n ≤ N ∧ ∀ m, N ≤ m → ¬ SlowFail (ρ m) (ρ (m + 1))) →
    PrioRG C ρ → DFin (fun n => (ρ n).s) → (ρ 0).s.cp = .h1wait →
    ∃ m, (ρ m).s.cp = .trace := fun H => by
  obtain ⟨m, hm⟩ := H ρ run fair (fun n _ => ab n) prio dfin (stays 0)
  rw [stays m] at hm; cases hm

end

end CexTBL
end Binman
