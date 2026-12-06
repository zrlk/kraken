import WeakCore.WinStartBoard
/-! # WinStartBoardK — the kernel-checked start facts, the run and the witnesses of `WinStartBoard`

Moved here unchanged from WinStartBoard (same namespace, same names).
-/
namespace WinStartBoard
open CoreLang CoreTerm TermRun TermSound TermCut TermScope TermStartW TermStartD TermStartDI TermStartP WinAlign

theorem z_checked : accepts (checkProg winProg) = true := by decide +kernel
theorem z_scope : ProgScopeOKW winProg = true := by decide +kernel
theorem z_devKind : ((winProg.find? (·.name == winBoard.dev)).map (·.kind == .device)).getD false = true := by
  decide +kernel
theorem z_wrap : accepts (check winProg (bcx winBoard) (boardTermI winBoard.dev winBoard.devTy (mainRet winProg))) = true := by
  decide +kernel
theorem z_wrapW : accepts (checkW winProg (bcx winBoard) (boardTermI winBoard.dev winBoard.devTy (mainRet winProg))) = true := by
  decide +kernel
theorem z_wrapScope : allOK (boardTermI winBoard.dev winBoard.devTy (mainRet winProg)) = true := by decide +kernel
theorem z_argDrf : drf winBoard.argTy = true := by decide +kernel
theorem z_argTv : (TermClose.tb 0 winBoard.argTy && TermTv.mg winBoard.argTy && wrapOK winBoard.argTy) = true := by
  decide +kernel
theorem z_pkg : pkgArgOK winBP.nFn winBP.b.argTy = true := by decide +kernel
theorem z_pkgDev : noWin winBP.b.devTy = true := by decide

theorem z_arg : BoardArgOK winProg winBoard := z_argP winProg

/-- The window start over `winProg` meets `BoardOKP` (BoardOKI's fields except `noWinArg`, plus `pkg`/`pkgDev`). -/
theorem winBoard_okP : BoardOKP winProg winBP where
  checked := CoreTyping.ok_of_accepts z_checked
  scope := z_scope
  devKind := z_devKind
  wrap := CoreTyping.ok_of_accepts z_wrap
  wrapW := CoreTyping.ok_of_accepts z_wrapW
  wrapScope := z_wrapScope
  argDrf := z_argDrf
  argTv := z_argTv
  arg := z_arg
  regsIn := fun r v h => by
    have := lookup_three _ (by decide) r v h   -- `decide` on the ball `∀ q ∈ winBP.b.regs, q.2 = 3`
    subst this; decide
  regsNodup := by decide
  devCode := .inr (by decide)
  pkg := z_pkg
  pkgDev := z_pkgDev

/-! ## The run (thread steps only, to the read term; the read itself is an Ext move) -/

def K : Promises.Knobs := Promises.Knobs.all
def c0 : Cfg := startDP winProg winBP

theorem len0 : (threadSteps winProg K .arm c0 0).length = 1 := by decide +kernel
/-- After: call setup. -/
def c1 : Cfg := (threadSteps winProg K .arm c0 0)[0]'(by rw [len0]; decide)
theorem len1 : (threadSteps winProg K .arm c1 0).length = 1 := by decide +kernel
/-- After: split a. -/
def c2 : Cfg := (threadSteps winProg K .arm c1 0)[0]'(by rw [len1]; decide)
theorem len2 : (threadSteps winProg K .arm c2 0).length = 1 := by decide +kernel
/-- After: unpack p. -/
def c3 : Cfg := (threadSteps winProg K .arm c2 0)[0]'(by rw [len2]; decide)
theorem len3 : (threadSteps winProg K .arm c3 0).length = 1 := by decide +kernel
/-- After: split x. -/
def c4 : Cfg := (threadSteps winProg K .arm c3 0)[0]'(by rw [len3]; decide)
theorem len4 : (threadSteps winProg K .arm c4 0).length = 1 := by decide +kernel
/-- After: split rest. -/
def c5 : Cfg := (threadSteps winProg K .arm c4 0)[0]'(by rw [len4]; decide)
theorem len5 : (threadSteps winProg K .arm c5 0).length = 1 := by decide +kernel
/-- After: split pcs. -/
def c6 : Cfg := (threadSteps winProg K .arm c5 0)[0]'(by rw [len5]; decide)
theorem len6 : (threadSteps winProg K .arm c6 0).length = 1 := by decide +kernel
/-- After: unpack p0. -/
def c7 : Cfg := (threadSteps winProg K .arm c6 0)[0]'(by rw [len6]; decide)
theorem len7 : (threadSteps winProg K .arm c7 0).length = 1 := by decide +kernel
/-- After: split y. -/
def c8 : Cfg := (threadSteps winProg K .arm c7 0)[0]'(by rw [len7]; decide)
theorem len8 : (threadSteps winProg K .arm c8 0).length = 1 := by decide +kernel
/-- After: split wl. -/
def c9 : Cfg := (threadSteps winProg K .arm c8 0)[0]'(by rw [len8]; decide)
theorem len9 : (threadSteps winProg K .arm c9 0).length = 1 := by decide +kernel
/-- After: let q1 (pair). -/
def c10 : Cfg := (threadSteps winProg K .arm c9 0)[0]'(by rw [len9]; decide)
theorem len10 : (threadSteps winProg K .arm c10 0).length = 1 := by decide +kernel
/-- After: let o8 (cvt to U64), then let q2 (pair). The o8 state is inline (its bound by `decide +kernel`), so the
decl names are unchanged. -/
def c11 : Cfg :=
  (threadSteps winProg K .arm ((threadSteps winProg K .arm c10 0)[0]'(by rw [len10]; decide)) 0)[0]'(by decide +kernel)

theorem sizeR : c11.ths.size = 1 := by decide +kernel
def thR : TTh := c11.ths[0]'(by rw [sizeR]; decide)
theorem getR : c11.ths[0]? = some thR := Array.getElem?_eq_getElem _
/-- The step count (12) is by reading `setupBody`; a wrong count fails a `len` lemma at build (no silent pass). -/
theorem termR : thR.term = .let_ "r" (.ext (.winReadAtD (.var 1) (.var 0) 3 true .w64 .w32 .ro .plain) (.var "q2")) readTail := by
  decide +kernel
/-- The read's argument: `[base 4096, length 16, offset 8]`. -/
theorem evR : ∃ rt, evalAt thR.env (.var "q2") = some (rt, [cst (.num 4096), cst (.num 16), cst (.num 8)]) := by
  -- decide the `.map (·.2)` form (no witness metavariable), then recover `rt`.
  have h : (evalAt thR.env (.var "q2")).map (·.2) = some [cst (.num 4096), cst (.num 16), cst (.num 8)] := by decide +kernel
  revert h
  cases evalAt thR.env (.var "q2") with
  | none => intro h; cases h
  | some p =>
    intro h
    obtain ⟨rt, ws⟩ := p
    exact ⟨rt, congrArg (fun w => some (rt, w)) (Option.some.inj h)⟩

/-- **The run**: 12 thread steps from the window start to the window read. -/
theorem run : TermExtStep.StepsE winProg K .arm c0 c11 :=
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  (.refl _)

theorem hk : K.storeDepRts = true := rfl

/-! ## The witnesses (non-vacuity of the P-forms at a started program) -/

/-- **Aligned, in a start window**, at the concrete read: 4 ∣ 4104 and byte 4104 is in a start window of width ≥ 32. -/
theorem witness_aligned : 32 / 8 ∣ 4096 + 8 ∧ ∃ m f, startWal winProg winBoard (4096 + 8) m f ∧ 32 ≤ m := by
  obtain ⟨rt, hev⟩ := evR
  obtain ⟨b0, A, ow, hws, h⟩ := winRead_alignedP winBoard_okP (hA winProg) (hR winProg) hk run getR termR hev
  simp [cst, Promises.TVal.mk0] at hws; obtain ⟨rfl, rfl, rfl⟩ := hws   -- shape of the equation after `map (·.val)`
  exact h 8 rfl (by decide)

/-- **One device**: every byte of the window and of the read is a register of device 3. -/
theorem witness_own : ∃ l, (∀ j < 16, winBoard.devOf (4096 + j) = some l) ∧ ∀ j < 32 / 8, winBoard.devOf (4096 + 8 + j) = some l := by
  obtain ⟨rt, hev⟩ := evR
  obtain ⟨l, bw, Aw, ow, hws, hw, h⟩ := winRead_own_deviceP (Init := Res.zero) winBoard_okP hk run getR termR hev
  simp [cst, Promises.TVal.mk0] at hws; obtain ⟨rfl, rfl, rfl⟩ := hws
  exact ⟨l, hw, h 8 rfl (by decide)⟩

/-- **Below 2^64**: the read's bytes are below 2^64 (`StartDevLtB` by `decide`). -/
theorem witness_lt : 4096 + 8 + 32 / 8 < 2 ^ 64 := by
  obtain ⟨rt, hev⟩ := evR
  obtain ⟨bw, Aw, ow, hws, -, h⟩ := winRead_ltP (Init := Res.zero) winBoard_okP hk (by decide) run getR termR hev
  simp [cst, Promises.TVal.mk0] at hws; obtain ⟨rfl, rfl, rfl⟩ := hws
  exact h 8 rfl (by decide)

/-- **Per-byte ownership**, at the concrete read: each of the 4 bytes 4104..4107 lies in a start window of width
≥ 32, and that window and the byte are assigned to the same device. -/
theorem witness_own52 : ∀ j < 32 / 8, ∃ l, winBoard.devOf (4096 + 8 + j) = some l ∧ ∃ b0 len al' mw' f,
    StartWin winProg winBoard b0 len al' mw' f ∧ b0 ≤ 4096 + 8 + j ∧ 4096 + 8 + j < b0 + len ∧ 32 ≤ Wd.bits mw' ∧
    ∀ k' < len, winBoard.devOf (b0 + k') = some l := by
  intro j hj
  obtain ⟨rt, hev⟩ := evR
  have h0 := WinOwn52.winRead_own52P winBoard_okP (hA winProg) (hR winProg) hk run getR termR hev
  simp only [WinOwn52.Own52] at h0
  obtain ⟨l, bw, Aw, ow, hws, -, h⟩ := h0
  simp [cst, Promises.TVal.mk0] at hws; obtain ⟨rfl, rfl, rfl⟩ := hws
  obtain ⟨h1, b0, len, al', mw', f, hw, h2, h3, h4, h5⟩ := h 8 rfl (by decide) j hj
  exact ⟨l, h1, b0, len, al', mw', f, hw, h2, h3, h4, h5⟩

end WinStartBoard
#print axioms WinStartBoard.witness_own52
#print axioms WinStartBoard.winBoard_okP
#print axioms WinStartBoard.witness_aligned
#print axioms WinStartBoard.witness_own
#print axioms WinStartBoard.witness_lt
