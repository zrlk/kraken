import WeakCore.S4Handler
import WeakCore.TermStartW
import WeakCore.TermLiveCertScen
/-! Non-vacuity of `handler_fuel`: a checked program with a restricted `h` (fuel 1) and a `main`
that calls it; from the wrapper start, a run on which thread 0 invokes `h` at move 1 and takes one own move inside the
window `[2, 3)`. Every premise of `handler_fuel` holds; every move is kernel-checked (`decide +kernel`). -/
set_option maxRecDepth 20000
namespace S4Wit
open CoreLang CoreTerm CoreTyping TermRun TermLiveMach TermLiveL3 TermLiveCert TermSpawnStep TermMain TermSound
open TermScope TermStartW HandlerS4
open WeakMem (Arch)

/-- The knobs and architecture of the witness run (all knobs on; the default architecture). -/
def k0 : Promises.Knobs := Promises.Knobs.all
def arch0 : Arch := default

/-- The restricted function: fuel 1, returns its argument. -/
def hD : Decl :=
  { name := "h", idx := [], arg := "k", argTy := .int, retTy := .int, body := .ret (.var "k"),
    kind := .restricted 1 2 false none }
/-- `main` calls `h` once. -/
def mD : Decl :=
  { name := "main", idx := [], arg := "a", argTy := .unit, retTy := .unit,
    body := .let_ "x" (.call "h" [] (.lit 0)) (.ret .unit) }
def pW : Prog := [hD, mD]
def s0 : Cfg := startW pW

theorem checkProg_ok : checkProg pW = .ok () := ok_of_accepts (by decide +kernel)
theorem check_wrap : check pW wcx (wrapTerm (mainRet pW)) = .ok () := ok_of_accepts (by decide +kernel)
theorem checkW_wrap : checkW pW wcx (wrapTerm (mainRet pW)) = .ok () := ok_of_accepts (by decide +kernel)

def succOf (c : Cfg) : Cfg := ((threadSteps pW k0 arch0 c 0).head?).getD c
def cfgs : Nat → Cfg
  | 0 => s0
  | n + 1 => succOf (cfgs n)

theorem moves_ok : ∀ n, n < 3 → (threadSteps pW k0 arch0 (cfgs n) 0).length = 1 ∧
    noPromises (cfgs (n + 1)) 0 = true := by decide +kernel

theorem cfgs_step (n : Nat) (hn : n < 3) : mstepE pW k0 arch0 (cfgs n) (0, .thr) (cfgs (n + 1)) := by
  obtain ⟨hl, hnp⟩ := moves_ok n hn
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
  have hc : cfgs (n + 1) = x := by simp [cfgs, succOf, hx]
  exact Or.inl ⟨by rw [hc, hx]; exact List.mem_singleton_self x, _, Solo.refl _, hnp⟩

/-- Three own moves of thread 0 (call `main`, call `h`, `h` returns), then the run stands still. -/
def rW : LRun (TermLiveCert.machineH pW k0 arch0).L where
  cfg n := cfgs (min n 3)
  lbl n := if n < 3 then some (0, .thr) else none

theorem rW_run : (machineE pW k0 arch0).Run rW := by
  intro n
  show (machineE pW k0 arch0).Move (cfgs (min n 3)) (if n < 3 then some (0, .thr) else none) (cfgs (min (n + 1) 3))
  split
  next hn =>
    rw [Nat.min_eq_left (by omega : n ≤ 3), Nat.min_eq_left (by omega : n + 1 ≤ 3)]
    exact cfgs_step n hn
  next hn =>
    rw [Nat.min_eq_right (by omega : 3 ≤ n), Nat.min_eq_right (by omega : 3 ≤ n + 1)]
    exact rfl

/-- **The witness.** Every premise of `handler_fuel` (with `c0 := s0`, `h := hD`, fuel `1`), an invocation of `hD` by
thread 0 at move 1, a window `[2, 3)` of length one (`m = n + 2`), and one own move of thread 0 inside it. -/
theorem witness (Init : TermSound.Res) :
    TermMain.ObligationsFX pW k0 arch0
      (fun c c' => TermSpawnStep.TrustedStep pW k0 arch0 c c' ∨ TermExtStep.Ext pW k0 arch0 c c') Init
      (fun _ => True) s0 ∧ k0.storeDepRts = true ∧ TermMain.InitOK pW k0 arch0 Init (fun _ => True) s0 ∧
    RestrictedCoreProg pW ∧ StartCallsOK pW s0 ∧ hD ∈ pW ∧ hD.kind = .restricted 1 2 false none ∧
    (machineE pW k0 arch0).Run rW ∧ rW.cfg 0 = s0 ∧ InvokesH pW rW 0 hD 1 ∧ InsideUntil rW 0 1 3 ∧
    1 ≤ TermLiveRel.ownStepsH rW 0 2 3 := by
  have hcall : CallsDecl pW (rW.cfg 1) 0 hD := by
    have e : ((cfgs 1).ths[0]?).map (·.term) = some (.let_ "x" (.call "h" [] (.lit 0)) (.ret .unit)) := by
      decide +kernel
    obtain ⟨th, hth, hterm⟩ := Option.map_eq_some_iff.mp e
    exact ⟨th, hth, Or.inl ⟨"x", [], .lit 0, [], .ret .unit, hterm⟩⟩
  have hin : InsideUntil rW 0 1 3 := by
    intro u h1 h2 hO
    obtain rfl : u = 2 := by omega
    rcases hO with hlt | ⟨th, hth, hd⟩
    · exact Nat.lt_irrefl _ hlt
    · have e : ((cfgs 2).ths[0]?).map isDone = some false := by decide +kernel
      rw [show rW.cfg 2 = cfgs 2 from rfl] at hth
      rw [hth, Option.map_some, hd] at e
      cases e
  refine ⟨⟨(typed_dy_of_checked checkProg_ok).1, (typed_dy_of_checked checkProg_ok).2, by decide +kernel,
    runScope_startW _⟩, by decide +kernel, initOK_of (initShape_startW check_wrap checkW_wrap) trivial,
    by unfold RestrictedCoreProg; decide +kernel,
    by unfold StartCallsOK; decide +kernel, by simp [pW],
    rfl, rW_run, rfl, ⟨rfl, Or.inl ⟨hcall, by decide +kernel⟩⟩, hin, by decide +kernel⟩

/-- The witness feeds `handler_fuel` as stated (the premises' types match): here the bound is `1 ≤ 1`, attained. -/
theorem fuel_applies (Init : TermSound.Res) : TermLiveRel.ownStepsH rW 0 2 3 = 1 := by
  obtain ⟨O, hk, h0, hR, hS, hh, hkd, hr, hs, he, hin, hge⟩ := witness Init
  exact Nat.le_antisymm (handler_fuel_H O hk h0 hR hS hh hkd rW (TermLiveCert.machineH_run_of_E hr) hs he 3 hin) hge

end S4Wit


namespace S4WitR
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermLiveMach TermLiveL3 HandlerS4
open TermSound (StartCallsOK)
open WeakMem (Arch)

/-- Non-vacuity: for some knobs, architecture, start `c0` and run `r` of `p`, these premises of `handler_fuel` hold:
the obligations, `storeDepRts`, `InitOK`, `StartCallsOK`, `r` is a run from `c0`, and on `r` a thread invokes `h`.
Left out: `hR` (restricted program), `hh` (`h ∈ p`), `hkd` (the kind of `h`) and the window premise `hin`. -/
def RunNonVacuous (p : Prog) (h : Decl) : Prop :=
  ∃ (k : Promises.Knobs) (arch : Arch) (Init : TermSound.Res) (c0 : Cfg) (r : LRun (TermLiveCert.machineH p k arch).L) (i n : Nat),
    TermMain.ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0 ∧ k.storeDepRts = true ∧ TermMain.InitOK p k arch Init (fun _ => True) c0 ∧
    StartCallsOK p c0 ∧ (machineE p k arch).Run r ∧ r.cfg 0 = c0 ∧ InvokesH p r i h n

theorem runNonVacuous_pW : RunNonVacuous S4Wit.pW S4Wit.hD := by
  obtain ⟨O, hk, h0, -, hS, -, -, hr, hs, he, -⟩ := S4Wit.witness TermSound.Res.zero
  exact ⟨_, _, _, _, _, _, _, O, hk, h0, hS, hr, hs, he⟩

end S4WitR

#print axioms S4WitR.runNonVacuous_pW
#print axioms S4Wit.witness
#print axioms S4Wit.fuel_applies
