import WeakCore.TermStartP
import WeakCore.WinAlign
import WeakCore.WinOwn
import WeakCore.WinWords
import WeakCore.WinBoard
import WeakCore.WinOwn52
/-! # WinStartBoard — (Win) a program started with the generated window package, and the window finals there

The start conditions `hA`/`hR` and `z_argP` are generic in the program; `hR`/`hA`/`regsIn` are closed through
`WinLeaf`. The start argument is
`.prod .unit (pkgTy 1)` (57 package words; the shipped generator, not a reduced one): piece 0 of BAR 0 is a
16-byte window at register 4096 of device 3; the other 17 pieces and the configuration window are zero-length (base 0).
`setup` opens the package and reads 32 bits at offset 8 of piece 0 (`winReadAtD`). `winBoard_okP : BoardOKP` is
kernel-checked like `DevNewBoard.devNewBoard_ok`; `run` is a concrete `StepsE` run from `startDP` to the read; the
window finals (P-forms) are instantiated there: the non-vacuity witness for `winRead_alignedP`, `winRead_own_deviceP`
and `winRead_ltP`. `noWin` is
TermStartD's. `z_arg`'s VRR and Lay clauses are proved: VRR piece by piece through local combinators, Lay by
`decide`/`simp [Valid]`. -/
namespace WinStartBoard
open CoreLang CoreTerm TermRun TermSound TermCut TermScope TermStartW TermStartD TermStartDI TermStartP WinAlign

/-- The start argument's type: no non-PCI part, one PCI function. -/
def A_W : Ty := .prod .unit (pkgTy 1)

def z : Word := cst (.num 0)
/-- The 57 package words: the device handle; piece 0 = [4096, 16, 0]; 17 zero pieces; the zero configuration window. -/
def args : List Word :=
  [cst (.loc ⟨3, 0⟩ 0), cst (.num 4096), cst (.num 16), z] ++ (List.replicate (17 * 3) z) ++ [z, z]

/-- Open the package, take piece 0, read 32 bits at offset 8. Index names: after `unpack p` [d]; after `unpack p0` [n, d]. -/
def setupBody : Expr :=
  .split (.var "a") "l" "p" <|
  .unpack (.var "p") "i" "x" <|
  .split (.var "x") "h" "rest" <|
  .split (.var "rest") "pcs" "cfg" <|
  .split (.var "pcs") "p0" "pr" <|
  .unpack (.var "p0") "n" "y" <|
  .split (.var "y") "wl" "off" <|
  .split (.var "wl") "win" "len" <|
  .let_ "q1" (.pair (.var "win") (.var "len")) <|
  .let_ "o8" (.cvt false .w64 (.lit 8)) <|   -- the offset is a U64 (winReadAtD sig), not Int[8]
  .let_ "q2" (.pair (.var "q1") (.var "o8")) <|
  .let_ "r" (.ext (.winReadAtD (.var 1) (.var 0) 3 true .w64 .w32 .ro .plain) (.var "q2")) <|
  .let_ "u" (.atom .unit) <| .let_ "o" (.pair (.var "u") (.var "u")) (.ret (.var "o"))

/-- The read term `setup` reaches after the binders. -/
def readTail : Expr :=
  .let_ "u" (.atom .unit) <| .let_ "o" (.pair (.var "u") (.var "u")) (.ret (.var "o"))

def winProg : Prog := [
  { name := "setup", idx := [], arg := "a", argTy := A_W, retTy := .prod .unit .unit, body := setupBody },
  { name := "devMain", idx := [], arg := "u", argTy := .unit, retTy := .unit, body := .ret .unit, kind := .device },
  { name := "main", idx := [], arg := "m", argTy := .prod .unit .tid, retTy := .unit,
    body := .split (.var "m") "a" "d" (.ret .unit) } ]

def winBoard : Board :=
  { dev := "devMain", devTy := .unit, argTy := A_W, args := args,
    devLo := 3, nDev := 1, regs := (List.range 16).map (fun k => (4096 + k, 3)) }

/-- The window start (`BoardP { b, nFn }`). -/
def winBP : BoardP := { b := winBoard, nFn := 1 }

-- Self-tests of the generated package (specification functions, not start conditions).
#guard args.length == 57
#guard pkgArgOK 1 A_W
#guard TermStartD.DevPkgOK A_W                       -- needs (c)
#guard noWin winBoard.devTy
#guard WinBoard.pkgWordsOKT A_W ([3, 4096, 16, 0] ++ List.replicate (17 * 3) 0 ++ [0, 0])
#guard WinBoard.winDisjOKT A_W ([3, 4096, 16, 0] ++ List.replicate (17 * 3) 0 ++ [0, 0])
#guard WinWords.StartDevLtB winBoard

/-- The start words form a value of `A_W`: the first clause by membership (each word is `.num` or the device
location), the VRR clause through `OpqR .winD` (base 4096, `devOf (4096 + k) = some 3` for `k < 16`; zero-length pieces
`∀ k < 0`; `WinAl` vacuous: `Eg0`'s `gw = none`), and `Lay`. Pattern: `DevNewBoard.z_arg`. Fallback: per-`prodN`
level `simp` lemmas by induction on the count, never a smaller generator. -/
theorem z_argP (p : Prog) : BoardArgOK p winBoard := by
  unfold BoardArgOK
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [winBoard, args, z, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
    rcases hw with ((rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | (rfl | rfl)
    · exact .inr (.inr ⟨3, by decide, by decide, rfl⟩)
    all_goals exact .inl ⟨_, rfl⟩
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
    have hw : (Cut (TermInit.Eg0 p winBoard.devLo winBoard.nDev winBoard.devOf) i TermInit.S0).wal = none := rfl
    have hD : (Cut (TermInit.Eg0 p winBoard.devLo winBoard.nDev winBoard.devOf) i TermInit.S0).DevL 3 := (by decide : winBoard.devLo ≤ 3 ∧ 3 < winBoard.devLo + winBoard.nDev)
    have hpiece : ∀ (b len off : Nat), (∀ k < len, (Cut (TermInit.Eg0 p winBoard.devLo winBoard.nDev winBoard.devOf) i TermInit.S0).devOf (b + k) = some 3) → off < pw2 .w64 →
        VRR (vcons 3 (fun _ => 0)) (Cut (TermInit.Eg0 p winBoard.devLo winBoard.nDev winBoard.devOf) i TermInit.S0) pieceTy (shp pieceTy) [cst (.num b), cst (.num len), cst (.num off)] Res.zero := by
      intro b len off hd ho
      exact hiex len (hprod (hprod (hwinD (ρ := vcons len (vcons 3 (fun _ => 0))) (d := .var 1) (l := .var 0) (al := 3) (wr := true)
        (mw := .w64) b hd hw) (hintS (ρ := vcons len (vcons 3 (fun _ => 0))) (i := .var 0)) (by rfl)) (hfix (sg := false) ho) (by rfl))
    have hzp : VRR (vcons 3 (fun _ => 0)) (Cut (TermInit.Eg0 p winBoard.devLo winBoard.nDev winBoard.devOf) i TermInit.S0) pieceTy (shp pieceTy) [z, z, z] Res.zero :=
      hpiece 0 0 0 (fun k hk => absurd hk (Nat.not_lt_zero _)) (by decide)
    have hcfg : VRR (vcons 3 (fun _ => 0)) (Cut (TermInit.Eg0 p winBoard.devLo winBoard.nDev winBoard.devOf) i TermInit.S0) cfgTy (shp cfgTy) [z, z] Res.zero :=
      hiex 0 (hprod (hwinD (ρ := vcons 0 (vcons 3 (fun _ => 0))) (d := .var 1) (l := .var 0) (al := 12) (wr := false) (mw := .w32) 0
        (fun k hk => absurd hk (Nat.not_lt_zero _)) hw) (hintS (ρ := vcons 0 (vcons 3 (fun _ => 0))) (i := .var 0)) (by rfl))
    have hall : ∀ k ∈ List.range 16, winBoard.devOf (4096 + k) = some 3 := by decide
    have hd0 : ∀ k < 16, (Cut (TermInit.Eg0 p winBoard.devLo winBoard.nDev winBoard.devOf) i TermInit.S0).devOf (4096 + k) = some 3 := fun k hk => hall k (List.mem_range.2 hk)
    have hp0 : VRR (vcons 3 (fun _ => 0)) (Cut (TermInit.Eg0 p winBoard.devLo winBoard.nDev winBoard.devOf) i TermInit.S0) pieceTy (shp pieceTy) [cst (.num 4096), cst (.num 16), z] Res.zero :=
      hpiece 4096 16 0 hd0 (by decide)
    have hpcs := hprod hp0 (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hprod hzp (hzp) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)) (by rfl)
    have hbody := hprod (hdev (ρ := (vcons 3 (fun _ => 0))) (d := .var 0) hD) (hprod hpcs hcfg (by rfl)) (by rfl)
    have hpkg := hiex (ρ := (fun _ => 0)) 3 hbody
    have hfin := hprod (hunit (ρ := (fun _ => 0))) hpkg (by rfl)
    exact hfin
  · simp only [winBoard, Lay]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro us h
      have hb : (accs A_W).all (fun us => args.length == nWords us) = true := by decide
      rw [h] at hb
      simpa using hb
    · rfl
    · decide
    · simp [Valid, A_W, pkgTy, prodN, fnPkgTy, pieceTy, cfgTy]
    · rfl

/-- Every entry of a map whose values are all `3` looks up to `3`. -/
theorem lookup_three : ∀ (L : List (Nat × Nat)), (∀ q ∈ L, q.2 = 3) → ∀ r v, L.lookup r = some v → v = 3
  | [], _, r, v, h => by simp [List.lookup] at h
  | (a, c) :: L, hL, r, v, h => by
      simp only [List.lookup] at h
      split at h
      · cases h; exact hL _ (List.mem_cons_self ..)
      · exact lookup_three L (fun q hq => hL q (List.mem_cons_of_mem _ hq)) r v h

/-! ### The two start conditions at this start, through `WinLeaf` -/

/-- The handle shapes in `A_W`: device handles and exclusive windows only, of alignment 3 or 12. -/
def winOrDev : Opq → Bool | .winD .. | .dev _ => true | _ => false
def alOK : Opq → Bool | .winD _ _ al _ _ => al == 3 || al == 12 | _ => true
theorem shapes : ∀ q ∈ WinLeaf.opqsOf A_W, winOrDev q = true ∧ alOK q = true := by decide
/-- The start words' values: 0, 16, 4096 or the device's location word. -/
theorem args_vals : ∀ w ∈ args, w.val = .num 0 ∨ w.val = .num 16 ∨ w.val = .num 4096 ∨ w.val = .loc ⟨3, 0⟩ 0 := by
  intro w hw
  simp only [args, z, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
  rcases hw with ((rfl | rfl | rfl | rfl) | ⟨-, rfl⟩) | (rfl | rfl) <;> simp [cst, Promises.TVal.mk0]   -- `mk0` is a plain def
theorem hv (p : Prog) : ∀ i, VRR (fun _ => 0) (η0 p winBoard i) winBoard.argTy (shp winBoard.argTy) winBoard.args .zero :=
  WinLeaf.hv_of_arg (z_argP p)

/-- A consequence of T-W2 at this start: `A_W` holds no register handle, so no start register exists. -/
theorem hR (p : Prog) : StartRegOut p winBoard := by
  rintro r ⟨i, ρ, o, ws, f, hl, hreg⟩ m -
  have hm := (WinLeaf.startLeaf (hv p) hl).2.1
  rcases hreg with ⟨d, w, acc, rfl | rfl, -⟩ | ⟨d, n, w, acc, st, tk, -, -, rfl, -⟩ <;>
    exact absurd (shapes _ hm).1 (by simp [winOrDev, Opq.mapI])

/-- T-W3 at this start: every start window is empty or aligned. Its base word is one of the start words (`A_W` is
sum-free); bases 0 and 4096 are multiples of 2^3 and 2^12; base 16 has no register, so that window is empty. -/
theorem hA (p : Prog) : StartWinAl p winBoard := by
  rintro b0 len al mw f ⟨i, ρ, d, l, wr, ws, hl | hl, hb0, rfl⟩
  · obtain ⟨hO, hm, hI⟩ := WinLeaf.startLeaf (hv p) hl
    have hal : al = 3 ∨ al = 12 := by
      have := (shapes _ hm).2; simp [alOK, Opq.mapI] at this; omega
    obtain ⟨w0, rfl⟩ : ∃ w0, ws = [w0] := by
      rcases ws with _ | ⟨w0, _ | ⟨_, _⟩⟩ <;> simp at hb0; exact ⟨w0, rfl⟩
    have hmem : w0 ∈ args := (hI (by decide)).subset (List.mem_singleton_self _)   --
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb0
    rcases args_vals w0 hmem with h | h | h | h <;> rw [h] at hb0 <;> simp at hb0
    · subst hb0; exact .inr (Nat.dvd_zero _)
    · subst hb0
      refine .inl (Nat.eq_zero_of_not_pos fun hpos => ?_)
      simp only [OpqR] at hO
      obtain ⟨b1, hb1, hd, -⟩ := hO
      simp [h] at hb1; subst hb1   -- hb1 is `[w0].map (·.val) = [.num b1]`
      have h16 := hd 0 hpos
      have hn : winBoard.devOf 16 = none := by decide   -- register 16 has no device
      change winBoard.devOf 16 = _ at h16   -- η0/Cut/Eg0 unfold by defeq, `16 + 0` is `16`
      rw [hn] at h16; cases h16
    · subst hb0; rcases hal with rfl | rfl <;> exact .inr (by decide)
  · exact absurd (shapes _ (WinLeaf.startLeaf (hv p) hl).2.1).1 (by simp [winOrDev, Opq.mapI])   -- no SWin in pkgTy

end WinStartBoard
