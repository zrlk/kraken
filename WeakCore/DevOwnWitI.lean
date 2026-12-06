import WeakCore.DevOwnWit
/-! # DevOwnWitI (`spawnI` form): `mmioD_own_deviceI` applies at a concrete run

`progRW` and `bdRW` of `DevOwnWit` at the `spawnI` device start `startDI`: `BoardOKI` holds, and four machine steps reach
thread 0's `mmioRD` in `setup` (which runs before the device thread is spawned), where `mmioD_own_deviceI` gives label 3
and register 4096, the board's.
-/
namespace DevOwnWitI
open CoreLang CoreTerm TermRun TermSound TermCut TermScope TermStartW TermStartD TermStartDI DevOwnWit
open CoreTyping (ok_of_accepts)

theorem rw_okI : BoardOKI progRW bdRW where
  checked := ok_of_accepts rw_checked
  scope := by decide +kernel
  devKind := by decide +kernel
  wrap := ok_of_accepts (by decide +kernel)
  wrapW := ok_of_accepts (by decide +kernel)
  wrapScope := by decide +kernel
  argDrf := by decide +kernel
  argTv := by decide +kernel
  arg := rw_arg
  regsIn := fun r v h => by
    simp only [Board.devOf, bdRW, List.lookup] at h
    split at h <;> simp_all [bdRW]
  regsNodup := by decide
  devCode := .inr (by decide)
  noWinArg := by decide

/-- `startDI`, then `call setup`, `unpack`, `split`, `let q = pair`: thread 0 is at the `mmioRD`. -/
def c4I : Cfg := nx (nx (nx (nx (startDI progRW bdRW))))

/-- **The run** at the `spawnI` start: four machine steps. -/
theorem run4I : TermExtStep.StepsE progRW K .arm (startDI progRW bdRW) c4I :=
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) <|
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) <|
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) <|
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) (.refl _)

theorem probe_c4I : (c4I.ths[0]?.map probe) = some true := by decide +kernel

/-- **Non-vacuity of `mmioD_own_deviceI`**: at the reachable `c4I`, thread 0 is at `let x := mmioRD … a; e`, and the
device label and register the theorem yields are the board's: label 3, register 4096. -/
theorem own_at_c4I : ∃ th x d w acc mo a e rt ws, c4I.ths[0]? = some th ∧
    th.term = .let_ x (.ext (.mmioRD d w acc mo) a) e ∧ evalAt th.env a = some (rt, ws) ∧
    ws.map (·.val) = [.loc ⟨3, 0⟩ 0, .num 4096] ∧
    ∃ l r rest, (ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧ bdRW.devOf r = some l) ∧ l = 3 ∧ r = 4096 := by
  have h := probe_c4I
  cases hth : c4I.ths[0]? with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    simp only [Option.map_some, Option.some.injEq] at h
    unfold probe at h
    split at h
    next x d w acc mo a e hterm =>
      cases hev : evalAt th.env a with
      | none => rw [hev] at h; cases h
      | some p =>
        obtain ⟨rt, ws⟩ := p
        rw [hev] at h
        have hws : ws.map (·.val) = [.loc ⟨3, 0⟩ 0, .num 4096] := by simpa using h
        obtain ⟨l, r, rest, h1, h2⟩ :=
          DevOwn.mmioD_own_deviceI (Init := .zero) rw_okI rfl run4I hth hterm rfl hev
        have h1' := h1
        rw [hws] at h1'
        simp only [List.cons.injEq, WeakMem.Val.loc.injEq, WeakMem.Val.num.injEq] at h1'
        obtain ⟨⟨hl, -⟩, hr, -⟩ := h1'
        exact ⟨th, x, d, w, acc, mo, a, e, rt, ws, rfl, hterm, hev, hws, l, r, rest, ⟨h1, h2⟩,
          (congrArg WeakMem.Address.label hl).symm, hr.symm⟩
    next => cases h

end DevOwnWitI
#print axioms DevOwnWitI.rw_okI
#print axioms DevOwnWitI.run4I
#print axioms DevOwnWitI.own_at_c4I
