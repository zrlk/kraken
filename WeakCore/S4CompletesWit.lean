import WeakCore.S4Wit
import WeakCore.S4Completes
/-! Non-vacuity of `handler_completes`: `S4Wit.pW` (a restricted `h` of fuel 1, and a `main` that calls it) from the
wrapper start, on a FINISHED run: thread 0 calls `main`, calls `h`, `h` returns, `main` returns, the wrapper exits
(five moves), and then the run stands still with no move enabled. Every premise holds: the obligations, `InitOK`,
`RestrictedCoreProg`, `StartCallsOK`, no promise step of thread 0 (`hpi`), weak and strong fairness (`FairS`, nobody
crashes), `LiveS` of thread 0, and the invocation of `h` at move 1. Every move is kernel-checked. -/
set_option maxRecDepth 20000
namespace HandlerCompletesWit
open CoreLang CoreTerm TermRun TermLiveMach TermLiveL3 TermLiveCert TermSpawnStep TermExtStep TermProgress HandlerS4
open S4Wit (pW hD s0 cfgs k0 arch0)

/-- Thread `i` is at neither a spawn nor an extern site (copy of `TermLiveRelWit.noSiteB`, which does not ship). -/
def noSiteB (c : Cfg) (i : Nat) : Bool :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ _ (.tcall ..) _ => false
    | .let_ _ (.ext ..) _ => false
    | _ => true
  | none => true

/-- The `exitEv` move of thread `i`, if it stands at one. -/
def extStep (c : Cfg) (i : Nat) : Option Cfg :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ x (.ext .exitEv a) e =>
      match evalAt th.env a with
      | some (_rt, ws) => some (wake (extCfg c i th x .exitEv e ws []) i (relView th.vs) .exitEv ws)
      | none => none
    | _ => none
  | none => none

theorem promises_nil {c : Cfg} {i : Nat} {th : TTh} (hth : c.ths[i]? = some th) (hnp : noPromises c i = true) :
    th.promises = [] := by
  simp only [noPromises, hth, Option.map_some, Option.getD_some, List.isEmpty_iff] at hnp
  exact hnp

/-- A computed `exitEv` move is a `machineE` thread move (`ExtBy`). -/
theorem ext_of {c c' : Cfg} {i : Nat} (h : extStep c i = some c') (hnp : noPromises c i = true)
    (hnp' : noPromises c' i = true) : mstepE pW k0 arch0 c (i, .thr) c' := by
  unfold extStep at h
  split at h
  · rename_i th hth
    split at h
    · rename_i x a e hterm
      split at h
      · rename_i rt ws hev
        cases h
        exact Or.inr (Or.inr ⟨x, .exitEv, a, e, th, rt, ws, [], hth, hterm, fun _ => promises_nil hth hnp,
          Or.inl (by decide), hev, rfl, ⟨_, Solo.refl _, hnp'⟩, rfl⟩)
      · cases h
    · cases h
  · cases h

/-- No thread step and no spawn/extern site: `i` has no `machineE` thread move. -/
theorem no_move {c c' : Cfg} {i : Nat} (h : (threadSteps pW k0 arch0 c i).length = 0)
    (hns : noSiteB c i = true) (hS : mstepE pW k0 arch0 c (i, .thr) c') : False := by
  rcases hS with ⟨h1, -⟩ | (⟨x, f, a, T, ts, e, th, rt, ws, h1, h2, -⟩ | ⟨x, f, is, a, T, ts, e, th, d, rt, ws, h1, h2, -⟩) |
      ⟨x, n, a, e, th, rt, ws, rs, h1, h2, -⟩
  · rw [List.length_eq_zero_iff.mp h] at h1; cases h1
  · simp [noSiteB, h1, h2] at hns
  · simp [noSiteB, h1, h2] at hns
  · simp [noSiteB, h1, h2] at hns

/-- The configuration after the exit: the wrapper thread is done. -/
def cEnd : Cfg := (extStep (cfgs 4) 0).getD (cfgs 4)
def fc (n : Nat) : Cfg := if n ≤ 4 then cfgs n else cEnd
/-- Five own moves of thread 0, then the run stands still. -/
def rF : LRun (machineH pW k0 arch0).L where
  cfg := fc
  lbl n := if n ≤ 4 then some (0, .thr) else none
/-- Nobody crashes. -/
def D0 : Nat → Option Nat := fun _ => none

theorem moves_ok : ∀ n, n < 4 → (threadSteps pW k0 arch0 (cfgs n) 0).length = 1 ∧
    noPromises (cfgs (n + 1)) 0 = true := by decide +kernel
theorem exit_some : (extStep (cfgs 4) 0).isSome = true ∧ noPromises (cfgs 4) 0 = true ∧ noPromises cEnd 0 = true := by
  decide +kernel
theorem exit_ok : extStep (cfgs 4) 0 = some cEnd ∧ noPromises (cfgs 4) 0 = true ∧ noPromises cEnd 0 = true := by
  refine ⟨?_, exit_some.2⟩
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp exit_some.1
  simp [cEnd, hc']
theorem end_ok : (threadSteps pW k0 arch0 cEnd 0).length = 0 ∧ noSiteB cEnd 0 = true ∧ cEnd.ths.size = 1 := by
  decide +kernel
theorem size_ok : ∀ n, n ≤ 4 → (cfgs n).ths.size = 1 := by decide +kernel

theorem fc_ge {n : Nat} (hn : 5 ≤ n) : fc n = cEnd := by simp [fc, show ¬ n ≤ 4 by omega]

theorem rF_run : (machineE pW k0 arch0).Run rF := by
  intro n
  show (machineE pW k0 arch0).Move (fc n) (if n ≤ 4 then some (0, .thr) else none) (fc (n + 1))
  rcases Nat.lt_or_ge n 4 with hn | hn
  · simp only [show n ≤ 4 by omega, ↓reduceIte]
    rw [show fc n = cfgs n by simp [fc, show n ≤ 4 by omega],
      show fc (n + 1) = cfgs (n + 1) by simp [fc, show n + 1 ≤ 4 by omega]]
    obtain ⟨hl, hnp⟩ := moves_ok n hn
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
    have hc : cfgs (n + 1) = x := by simp [cfgs, S4Wit.succOf, hx]
    exact Or.inl ⟨by rw [hc, hx]; exact List.mem_singleton_self x, _, Solo.refl _, hnp⟩
  · rcases Nat.lt_or_ge n 5 with h5 | h5
    · obtain rfl : n = 4 := by omega
      simp only [show 4 ≤ 4 by omega, ↓reduceIte]
      rw [show fc 4 = cfgs 4 from rfl, fc_ge (by omega)]
      exact ext_of exit_ok.1 exit_ok.2.1 exit_ok.2.2
    · simp only [show ¬ n ≤ 4 by omega, ↓reduceIte]
      rw [fc_ge h5, fc_ge (by omega)]
      exact rfl

theorem fc_size (n : Nat) : (fc n).ths.size = 1 := by
  unfold fc; split
  · exact size_ok n (by omega)
  · exact end_ok.2.2

theorem live_zero {i : Nat} (hi : LiveS rF D0 i) : i = 0 := by
  obtain ⟨⟨n, hn⟩, -⟩ := hi
  have := fc_size n
  change i < (fc n).ths.size at hn
  omega

theorem end_stuck {m : Nat} (hm : 5 ≤ m) {c' : Cfg} (hS : mstepE pW k0 arch0 (rF.cfg m) (0, .thr) c') : False := by
  change mstepE pW k0 arch0 (fc m) (0, .thr) c' at hS
  rw [fc_ge hm] at hS
  exact no_move end_ok.1 end_ok.2.1 hS

theorem end_stuckH {m : Nat} (hm : 5 ≤ m) {c' : Cfg} (hS : mstepH pW k0 arch0 (rF.cfg m) (0, .thr) c') : False := by
  rcases mstepH_cases hS with hS | ⟨-, hh, -⟩
  · exact end_stuck hm hS
  · have hh' : HavocStep k0 arch0 (fc m) 0 c' := hh
    rw [fc_ge hm] at hh'
    have e : (cEnd.ths[0]?).map (fun th => match th.term with | .ret _ => true | _ => false) = some true := by
      decide +kernel
    obtain ⟨th, hth, hb⟩ := Option.map_eq_some_iff.mp e
    have hx := hh'.havocT hth
    generalize th.term = tm at hb hx
    cases tm <;> simp_all [HavocT, AllocT]

theorem rF_fair : FairS (machineE pW k0 arch0) rF D0 := by
  constructor
  · intro i hi hev
    obtain rfl := live_zero hi
    obtain ⟨n0, hn0⟩ := hev
    obtain ⟨c', hc'⟩ := hn0 (max n0 5) (Nat.le_max_left _ _)
    exact (end_stuck (Nat.le_max_right _ _) hc').elim
  · intro i hi ho
    obtain rfl := live_zero hi
    obtain ⟨m, hm, c', hS, -⟩ := ho 5
    exact (end_stuck hm hS).elim

/-- `rF_fair` for `machineH` (no havoc move at the end: thread 0 is at a `ret`). -/
theorem rF_fairH : FairS (machineH pW k0 arch0) rF D0 := by
  constructor
  · intro i hi hev
    obtain rfl := live_zero hi
    obtain ⟨n0, hn0⟩ := hev
    obtain ⟨c', hc'⟩ := hn0 (max n0 5) (Nat.le_max_left _ _)
    exact (end_stuckH (Nat.le_max_right _ _) hc').elim
  · intro i hi ho
    obtain rfl := live_zero hi
    obtain ⟨m, hm, c', hS, -⟩ := ho 5
    exact (end_stuckH hm hS).elim

theorem rF_noProm : ∀ t, rF.lbl t ≠ some (0, .prom) := by
  intro t h
  change (if t ≤ 4 then some (0, Lbl.thr) else none) = some (0, Lbl.prom) at h
  split at h <;> cases h

theorem rF_invokes : InvokesH pW rF 0 hD 1 := by
  have e : ((cfgs 1).ths[0]?).map (·.term) = some (.let_ "x" (.call "h" [] (.lit 0)) (.ret .unit)) := by
    decide +kernel
  obtain ⟨th, hth, hterm⟩ := Option.map_eq_some_iff.mp e
  exact ⟨rfl, Or.inl ⟨⟨th, hth, Or.inl ⟨"x", [], .lit 0, [], .ret .unit, hterm⟩⟩, by decide +kernel⟩⟩

theorem rF_live : LiveS rF D0 0 := ⟨⟨0, by change 0 < (fc 0).ths.size; rw [fc_size]; decide⟩, rfl⟩

/-- **Every premise of `handler_completes` holds together** on the finished run `rF` of `pW` from its wrapper start,
for thread 0 invoking `hD` (fuel 1) at move 1 and the crash schedule `D0` (nobody crashes). -/
theorem premises (Init : TermSound.Res) :
    TermMain.ObligationsFX pW k0 arch0
      (fun c c' => TrustedStep pW k0 arch0 c c' ∨ TermExtStep.Ext pW k0 arch0 c c') Init (fun _ => True) s0 ∧
    k0.storeDepRts = true ∧ TermMain.InitOK pW k0 arch0 Init (fun _ => True) s0 ∧ RestrictedCoreProg pW ∧
    TermSound.StartCallsOK pW s0 ∧ hD ∈ pW ∧ hD.kind = .restricted 1 2 false none ∧
    (machineE pW k0 arch0).Run rF ∧ rF.cfg 0 = s0 ∧ (∀ t, rF.lbl t ≠ some (0, .prom)) ∧
    FairS (machineE pW k0 arch0) rF D0 ∧ LiveS rF D0 0 ∧ InvokesH pW rF 0 hD 1 := by
  obtain ⟨O, hk, h0, hR, hS, hh, hkd, -⟩ := S4Wit.witness Init
  exact ⟨O, hk, h0, hR, hS, hh, hkd, rF_run, rfl, rF_noProm, rF_fair, rF_live, rF_invokes⟩

/-- **`handler_completes` applies non-vacuously**: fed `premises`, it yields a return point of the invocation within
fuel 1. -/
theorem completes_applies (Init : TermSound.Res) :
    ∃ m, ReturnsAt rF 0 1 m ∧ TermLiveRel.ownStepsH rF 0 2 m ≤ 1 := by
  obtain ⟨O, hk, h0, hR, hS, hh, hkd, hr, hs, hpi, -, hl, he⟩ := premises Init
  exact HandlerS4.handler_completes_H O hk h0 hR hS hh hkd rF D0 (machineH_run_of_E hr) hs hpi (fairS_E_of_H rF_fairH) hl he

end HandlerCompletesWit
#print axioms HandlerCompletesWit.premises
#print axioms HandlerCompletesWit.completes_applies
