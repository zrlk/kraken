import WeakCore.WinStartBoard
import WeakCore.WinShareOwn
import WeakCore.DevOwnWit
/-! # WinShareBoard — (Win) non-vacuity witnesses for the shared-read and shared-register finals


This follows the run pattern of DevOwnWit :240–290: `nx` for thread steps, `nxE` plus `ext_nxE`
for extern steps.

**(f).** The window start of WinStartBoard (`winBoard`, `.prod .unit (pkgTy 1)`), with a `setup` that shares piece 0
(`winShare`) and reads the shared window at offset 8 (`winReadS`). Instances: `winReadS_own_deviceP` and
`winReadS_own52P`. The start conditions `hA`/`hR` and `z_arg` are WinStartBoard's program-generic forms.

**(g).** Non-PCI part `DevBoard.A` (`∃d. Dev[d] × Reg[d, 32, ro]`, register 8192 of device 3; `noWin` admits `regD`)
beside an all-zero `pkgTy 1`. `setup` shares the register (`regShare`) and reads it (`mmioRS`). Instance:
`mmioS_own_deviceP`. It needs no T-W3/T-W2.

**Proofs.** `z_argG`'s VRR and Lay clauses are closed as WinStartBoard's `z_argP` (local combinators, no new
lemma); `runF`/`runG` are explicit step chains (`runG`'s step lemmas are local copies of `stepF`/`extF`).
-/
namespace WinShareBoard
open CoreLang CoreTerm TermRun TermSound TermCut TermScope TermStartW TermStartD TermStartDI TermStartP WinAlign
  WinStartBoard

def K : Promises.Knobs := Promises.Knobs.all

/-! ## (f) share a window, then read it -/

def setupF : Expr :=
  .split (.var "a") "l" "p" <|
  .unpack (.var "p") "i" "x" <|
  .split (.var "x") "h" "rest" <|
  .split (.var "rest") "pcs" "cfg" <|
  .split (.var "pcs") "p0" "pr" <|
  .unpack (.var "p0") "n" "y" <|
  .split (.var "y") "wl" "off" <|
  .let_ "s" (.ext (.winShare (.var 1) (.var 0) 3 true .w64) (.var "wl")) <|
  .split (.var "s") "sw" "len" <|
  .let_ "q1" (.pair (.var "sw") (.var "len")) <|
  .let_ "o8" (.cvt false .w64 (.lit 8)) <|   -- the offset is a U64 (winReadS sig), not Int[8]
  .let_ "q2" (.pair (.var "q1") (.var "o8")) <|
  .let_ "r" (.ext (.winReadS (.var 1) (.var 0) 3 true .w64 .w32 .ro .plain) (.var "q2")) readTail

def progF : Prog := [
  { name := "setup", idx := [], arg := "a", argTy := A_W, retTy := .prod .unit .unit, body := setupF },
  { name := "devMain", idx := [], arg := "u", argTy := .unit, retTy := .unit, body := .ret .unit, kind := .device },
  { name := "main", idx := [], arg := "m", argTy := .prod .unit .tid, retTy := .unit,
    body := .split (.var "m") "a" "d" (.ret .unit) } ]

/-- Thread 0's first thread step, or `c` unchanged if there is none. -/
def nxF (c : Cfg) : Cfg := (threadSteps progF K .arm c 0).headD c
/-- Thread 0's first extern step, or `c` unchanged if there is none. -/
def nxEF (c : Cfg) : Cfg := (extSteps c 0).headD c

theorem stepF {c : Cfg} (h : (threadSteps progF K .arm c 0).length ≠ 0) (hp : noPromises (nxF c) 0 = true) :
    Step progF K .arm c (nxF c) := by
  refine .thread 0 ?_ ⟨_, .refl _, hp⟩
  unfold nxF
  cases e : threadSteps progF K .arm c 0 with
  | nil => rw [e] at h; exact absurd rfl h
  | cons a l => exact List.mem_cons_self

/-- The extern step of thread 0. Copy of `DevOwnWit.ext_nxE` at `progF`. -/
theorem extF {c : Cfg} (h : (extSteps c 0).length ≠ 0) (hnp : noPromises (nxEF c) 0 = true)
    (hu : c.ths[0]?.map DevOwnWit.notUnpark = some true) : TermExtStep.Ext progF K .arm c (nxEF c) := by
  have hm : nxEF c ∈ extSteps c 0 := by
    unfold nxEF
    cases e : extSteps c 0 with
    | nil => rw [e] at h; exact absurd rfl h
    | cons a l => exact List.mem_cons_self
  obtain ⟨th, x, n, a, e, rt, ws, rs, hth, hterm, hnn, hev, hrs, heq⟩ := extSteps_elim hm
  have hX := TermExtStep.Ext.mk (p := progF) (k := K) (arch := .arm) 0 x n a e th rt ws rs hth hterm
    (fun hh => absurd hh hnn) hev ((mem_resultsL _ _ _ _ _).1 hrs) ⟨_, .refl _, heq ▸ hnp⟩
  rw [hth] at hu
  simp only [Option.map_some, Option.some.injEq, DevOwnWit.notUnpark, hterm] at hu
  rw [heq]
  cases n <;> first | exact hX | simp at hu

/-- Steps from `startDP` to the read:
- 8 thread steps (the wrapper's call of setup, then split a, unpack p, split x, split rest, split pcs, unpack p0,
  split y);
- the `winShare` extern step;
- 4 thread steps (split s, q1, o8, q2).
The counts come from reading `setupF`. A wrong count fails a `decide` at build time, so it cannot pass silently. -/
def cF : Cfg := nxF (nxF (nxF (nxF (nxEF (nxF (nxF (nxF (nxF (nxF (nxF (nxF (nxF (startDP progF winBP)))))))))))))

theorem runF : TermExtStep.StepsE progF K .arm (startDP progF winBP) cF := by
  -- 8 `.step (.inl (stepF _ _))`, then `.step (.inr (.inr (extF _ _ _)))`, then 4 `.step (.inl (stepF _ _))`.
  -- Each side condition is `by decide +kernel`, as in DevOwnWit.run8.
  exact
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inr (.inr (extF (by decide +kernel) (by decide +kernel) (by decide +kernel)))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepF (by decide +kernel) (by decide +kernel))) <|
    .refl _

/-! ## (g) share a register, then read it -/

/-- The start argument: the non-PCI part `DevBoard.A` beside one PCI function's package. -/
def A_G : Ty := .prod DevBoard.A (pkgTy 1)
/-- Device 3's handle and register 8192; then the package: device 3's handle and 56 zero words (every window empty). -/
def argsG : List Word := [cst (.loc ⟨3, 0⟩ 0), cst (.num 8192), cst (.loc ⟨3, 0⟩ 0)] ++ List.replicate 56 z

def gBoard : Board :=
  { dev := "devMain", devTy := .unit, argTy := A_G, args := argsG, devLo := 3, nDev := 1, regs := [(8192, 3)] }
def gBP : BoardP := { b := gBoard, nFn := 1 }

#guard argsG.length == 2 + 57
#guard pkgArgOK 1 A_G
#guard noWin DevBoard.A

def setupG : Expr :=
  .split (.var "a") "l" "p" <|
  .unpack (.var "l") "i" "x" <|
  .split (.var "x") "h" "rg" <|
  .let_ "s" (.ext (.regShare (.var 0) .w32 .ro) (.var "rg")) <|
  .let_ "v" (.ext (.mmioRS (.var 0) .w32 .ro .plain) (.var "s")) readTail

def progG : Prog := [
  { name := "setup", idx := [], arg := "a", argTy := A_G, retTy := .prod .unit .unit, body := setupG },
  { name := "devMain", idx := [], arg := "u", argTy := .unit, retTy := .unit, body := .ret .unit, kind := .device },
  { name := "main", idx := [], arg := "m", argTy := .prod .unit .tid, retTy := .unit,
    body := .split (.var "m") "a" "d" (.ret .unit) } ]

/-- As `WinStartBoard.z_argP`, with DevBoard.z_arg's register clause for the non-PCI part. -/
theorem z_argG : BoardArgOK progG gBoard := by
  unfold BoardArgOK
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [gBoard, argsG, z, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl) | ⟨-, rfl⟩
    · exact .inr (.inr ⟨3, by decide, by decide, rfl⟩)
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inr ⟨3, by decide, by decide, rfl⟩)
    · exact .inl ⟨_, rfl⟩
  · intro i
    have hz : Res.zero + Res.zero = Res.zero := Res.add_zero _
    have hunit : ∀ {ρ : Nat → Nat} {η : TEnv}, VRR ρ η .unit (shp .unit) [] Res.zero := by
      intro ρ η; rw [VRR]
    have hprod : ∀ {ρ : Nat → Nat} {η : TEnv} {a b : Ty} {ra rb : Shp} {wa wb : List Word},
        VRR ρ η a ra wa Res.zero → VRR ρ η b rb wb Res.zero → ra.wc = some wa.length →
        VRR ρ η (.prod a b) (.prod ra rb) (wa ++ wb) Res.zero := by
      intro ρ η a b ra rb wa wb ha hb hw
      rw [VRR]
      refine ⟨ra, rb, rfl, Res.zero, Res.zero, hz.symm, fun _ => rfl, fun n hn => ?_⟩
      obtain rfl := Option.some.inj (hw.symm.trans hn)
      exact ⟨by simp, by rw [List.take_left]; exact ha, by rw [List.drop_left]; exact hb⟩
    have hiex : ∀ {ρ : Nat → Nat} {η : TEnv} {b : Ty} {rb : Shp} {ws : List Word} (w : Nat),
        VRR (vcons w ρ) η b rb ws Res.zero → VRR ρ η (.iex b) (.iex (wc (.iex b)) rb) ws Res.zero := by
      intro ρ η b rb ws w h
      rw [VRR]
      exact ⟨_, _, w, rfl, h⟩
    have hintS : ∀ {ρ : Nat → Nat} {η : TEnv} {i : Idx},
        VRR ρ η (.intS i) (shp (.intS i)) [cst (.num (CoreTyping.ev ρ i))] Res.zero := by
      intro ρ η i
      rw [VRR]
      exact ⟨rfl, rfl⟩
    have hfix : ∀ {ρ : Nat → Nat} {η : TEnv} {sg : Bool} {w : Wd} {n : Nat}, n < pw2 w →
        VRR ρ η (.fix sg w) (shp (.fix sg w)) [cst (.num n)] Res.zero := by
      intro ρ η sg w n h
      rw [VRR]
      exact ⟨⟨rfl, n, rfl, h⟩, rfl⟩
    have hdev : ∀ {ρ : Nat → Nat} {η : TEnv} {d : Idx}, η.DevL (CoreTyping.ev ρ d) →
        VRR ρ η (.opq (.dev d)) (shp (.opq (.dev d))) [cst (.loc ⟨CoreTyping.ev ρ d, 0⟩ 0)] Res.zero := by
      intro ρ η d hD
      rw [VRR, VR, OpqR]
      exact ⟨⟨hD, rfl⟩, rfl⟩
    have hwinD : ∀ {ρ : Nat → Nat} {η : TEnv} {d l : Idx} {al : Nat} {wr : Bool} {mw : Wd} (b : Nat),
        (∀ k < CoreTyping.ev ρ l, η.devOf (b + k) = some (CoreTyping.ev ρ d)) → η.wal = none →
        VRR ρ η (.opq (.winD d l al wr mw)) (shp (.opq (.winD d l al wr mw))) [cst (.num b)] Res.zero := by
      intro ρ η d l al wr mw b hd hw
      rw [VRR, VR, OpqR]
      exact ⟨⟨b, rfl, hd, fun W hW => by rw [hw] at hW; cases hW⟩, rfl⟩
    have hregD : ∀ {ρ : Nat → Nat} {η : TEnv} {d : Idx} {w : Wd} {acc : RegAcc} (r : Nat),
        η.devOf r = some (CoreTyping.ev ρ d) → η.wal = none →
        VRR ρ η (.opq (.regD d w acc)) (shp (.opq (.regD d w acc))) [cst (.num r)] Res.zero := by
      intro ρ η d w acc r hr hw
      rw [VRR, VR, OpqR]
      exact ⟨⟨r, rfl, hr, fun W hW => by rw [hw] at hW; cases hW⟩, rfl⟩
    have hw : (Cut (TermInit.Eg0 progG gBoard.devLo gBoard.nDev gBoard.devOf) i TermInit.S0).wal = none := rfl
    have hD : (Cut (TermInit.Eg0 progG gBoard.devLo gBoard.nDev gBoard.devOf) i TermInit.S0).DevL 3 := (by decide : gBoard.devLo ≤ 3 ∧ 3 < gBoard.devLo + gBoard.nDev)
    have hpiece : ∀ (b len off : Nat), (∀ k < len, (Cut (TermInit.Eg0 progG gBoard.devLo gBoard.nDev gBoard.devOf) i TermInit.S0).devOf (b + k) = some 3) → off < pw2 .w64 →
        VRR (vcons 3 (fun _ => 0)) (Cut (TermInit.Eg0 progG gBoard.devLo gBoard.nDev gBoard.devOf) i TermInit.S0) pieceTy (shp pieceTy) [cst (.num b), cst (.num len), cst (.num off)] Res.zero := by
      intro b len off hd ho
      exact hiex len (hprod (hprod (hwinD (ρ := vcons len (vcons 3 (fun _ => 0))) (d := .var 1) (l := .var 0) (al := 3) (wr := true)
        (mw := .w64) b hd hw) (hintS (ρ := vcons len (vcons 3 (fun _ => 0))) (i := .var 0)) (by rfl)) (hfix (sg := false) ho) (by rfl))
    have hzp : VRR (vcons 3 (fun _ => 0)) (Cut (TermInit.Eg0 progG gBoard.devLo gBoard.nDev gBoard.devOf) i TermInit.S0) pieceTy (shp pieceTy) [z, z, z] Res.zero :=
      hpiece 0 0 0 (fun k hk => absurd hk (Nat.not_lt_zero _)) (by decide)
    have hcfg : VRR (vcons 3 (fun _ => 0)) (Cut (TermInit.Eg0 progG gBoard.devLo gBoard.nDev gBoard.devOf) i TermInit.S0) cfgTy (shp cfgTy) [z, z] Res.zero :=
      hiex 0 (hprod (hwinD (ρ := vcons 0 (vcons 3 (fun _ => 0))) (d := .var 1) (l := .var 0) (al := 12) (wr := false) (mw := .w32) 0
        (fun k hk => absurd hk (Nat.not_lt_zero _)) hw) (hintS (ρ := vcons 0 (vcons 3 (fun _ => 0))) (i := .var 0)) (by rfl))
    have hpcs := hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hzp) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)
    have hbody := hprod (hdev (ρ := (vcons 3 (fun _ => 0))) (d := .var 0) hD) (hprod hpcs hcfg (by rfl)) (by rfl)
    have hpkg := hiex (ρ := (fun _ => 0)) 3 hbody
    have hr : (Cut (TermInit.Eg0 progG gBoard.devLo gBoard.nDev gBoard.devOf) i TermInit.S0).devOf 8192 = some 3 := (by decide : gBoard.devOf 8192 = some 3)
    have hA := hiex (ρ := (fun _ => 0)) 3 (hprod (hdev (ρ := vcons 3 (fun _ => 0)) (d := .var 0) hD)
      (hregD (ρ := vcons 3 (fun _ => 0)) (d := .var 0) (w := .w32) (acc := .ro) 8192 hr hw) (by rfl))
    have hfin := hprod hA hpkg (by rfl)
    exact hfin
  · simp only [gBoard, Lay]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro us h
      have hb : (accs A_G).all (fun us => argsG.length == nWords us) = true := by decide
      rw [h] at hb
      simpa using hb
    · rfl
    · decide
    · simp [Valid, A_G, DevBoard.A, pkgTy, prodN, fnPkgTy, pieceTy, cfgTy]
    · rfl

def nxG (c : Cfg) : Cfg := (threadSteps progG K .arm c 0).headD c
def nxEG (c : Cfg) : Cfg := (extSteps c 0).headD c

/-- Steps from `startDP` to the read:
- 4 thread steps (call setup, split a, unpack l, split x);
- the `regShare` extern step.
After these, thread 0 is at the `mmioRS`. -/
def cG : Cfg := nxEG (nxG (nxG (nxG (nxG (startDP progG gBP)))))

theorem runG : TermExtStep.StepsE progG K .arm (startDP progG gBP) cG := by
  have stepG : ∀ {c : Cfg}, (threadSteps progG K .arm c 0).length ≠ 0 → noPromises (nxG c) 0 = true →
      Step progG K .arm c (nxG c) := by
    intro c h hp
    refine .thread 0 ?_ ⟨_, .refl _, hp⟩
    unfold nxG
    cases e : threadSteps progG K .arm c 0 with
    | nil => rw [e] at h; exact absurd rfl h
    | cons a l => exact List.mem_cons_self
  have extG : ∀ {c : Cfg}, (extSteps c 0).length ≠ 0 → noPromises (nxEG c) 0 = true →
      c.ths[0]?.map DevOwnWit.notUnpark = some true → TermExtStep.Ext progG K .arm c (nxEG c) := by
    intro c h hnp hu
    have hm : nxEG c ∈ extSteps c 0 := by
      unfold nxEG
      cases e : extSteps c 0 with
      | nil => rw [e] at h; exact absurd rfl h
      | cons a l => exact List.mem_cons_self
    obtain ⟨th, x, n, a, e, rt, ws, rs, hth, hterm, hnn, hev, hrs, heq⟩ := extSteps_elim hm
    have hX := TermExtStep.Ext.mk (p := progG) (k := K) (arch := .arm) 0 x n a e th rt ws rs hth hterm
      (fun hh => absurd hh hnn) hev ((mem_resultsL _ _ _ _ _).1 hrs) ⟨_, .refl _, heq ▸ hnp⟩
    rw [hth] at hu
    simp only [Option.map_some, Option.some.injEq, DevOwnWit.notUnpark, hterm] at hu
    rw [heq]
    cases n <;> first | exact hX | simp at hu
  exact
    .step (.inl (stepG (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepG (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepG (by decide +kernel) (by decide +kernel))) <|
    .step (.inl (stepG (by decide +kernel) (by decide +kernel))) <|
    .step (.inr (.inr (extG (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (.refl _)

end WinShareBoard
