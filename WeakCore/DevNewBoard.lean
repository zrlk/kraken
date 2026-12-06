import WeakCore.DevBoard
/-! # DevNewBoard — (Dev, R2) device memory created at a proved device start, and the typed board finals there

`DevBoard`'s start (one device present, thread 0's start argument holding `Dev[3]` and `Reg[3, 32, ro]`), with a
`setup` that creates device memory: `devNew[U32] h`, then `ifnull`'s non-null branch and a load of the cell.
`devNewBoard_ok : BoardOK` is kernel-checked like `DevBoard.devBoard_ok`. `run` is a concrete `StepsE` run from
`startD`: the call of `setup`, `unpack`, `split`, `devNew` taking the fresh-label choice, `ifnull`, and a havoc load
of the new `.dev` cell (`Step.havoc`). At its end the frozen board finals hold (`typed_at_havoc`,
`tokens_at_havoc`): the configuration that has created device memory and read it through the device's havoc
choice is reached from a proved start constructor, and is well typed with the token invariants. -/
namespace DevNewBoard
open CoreLang CoreTerm TermRun TermSound TermCut TermScope TermStartW TermStartD DmaRingLit

/-- The device package (`DevBoard.A`). -/
def A : Ty := DevBoard.A

/-- The device cell's type, `U32`. -/
def τ : Ty := .fix false .w32

/-- `setup`'s result, as in `DevBoard`. -/
def ret0 : Expr := .let_ "u" (.atom .unit) (.let_ "r" (.pair (.var "a") (.var "u")) (.ret (.var "r")))

/-- `DevBoard.devProg` with a `setup` that creates device memory and loads it. -/
def devNewProg : Prog := [
  { name := "setup", idx := [], arg := "a", argTy := A, retTy := .prod A .unit,
    body := .unpack (.var "a") "i" "x" (.split (.var "x") "h" "g"
      (.let_ "p" (.devNew (.var "h") none τ)
        (.ifnull (.var "p") ret0 "q" (.let_ "v" (.load false (.var "q")) ret0)))) },
  { name := "devMain", idx := [], arg := "u", argTy := .unit, retTy := .unit, body := .ret .unit, kind := .device },
  { name := "main", idx := [], arg := "m", argTy := .prod A .tid, retTy := .unit,
    body := .split (.var "m") "a" "d" (.ret .unit) } ]

/-- `DevBoard`'s board. -/
def devNewBoard : Board := DevBoard.devBoard

theorem z_checked : accepts (checkProg devNewProg) = true := by decide +kernel
theorem z_scope : ProgScopeOKW devNewProg = true := by decide +kernel
theorem z_devKind : ((devNewProg.find? (·.name == devNewBoard.dev)).map (·.kind == .device)).getD false = true := by
  decide +kernel
theorem z_wrap : accepts (check devNewProg (bcx devNewBoard)
    (boardTerm devNewBoard.dev devNewBoard.devTy (mainRet devNewProg))) = true := by
  decide +kernel
theorem z_wrapW : accepts (checkW devNewProg (bcx devNewBoard)
    (boardTerm devNewBoard.dev devNewBoard.devTy (mainRet devNewProg))) = true := by
  decide +kernel
theorem z_wrapScope : allOK (boardTerm devNewBoard.dev devNewBoard.devTy (mainRet devNewProg)) = true := by
  decide +kernel

theorem z_arg : BoardArgOK devNewProg devNewBoard := by
  unfold BoardArgOK
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [devNewBoard, DevBoard.devBoard, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .inr (.inr ⟨3, by decide, by decide, rfl⟩)
    · exact .inl ⟨4096, rfl⟩
  · intro i
    refine ⟨_, _, 3, rfl, ?_⟩
    simp [devNewBoard, DevBoard.devBoard, DevBoard.A, VRR, VR, OpqR, RegAl, WinAl, cst, Promises.TVal.mk0, TEnv.DevL, Cut,
      TermInit.Eg0, Board.devOf, shp]
    refine ⟨Res.zero, Res.zero, (Res.add_zero _).symm, fun n hn => ?_⟩
    have e : n = 1 := by
      have h2 : some n = some 1 := by rw [← hn]; rfl
      exact Option.some.inj h2
    subst e
    exact ⟨by decide, ⟨⟨⟨by decide, by decide⟩, rfl⟩, rfl⟩, ⟨4096, rfl, rfl, rfl⟩, rfl⟩
  · simp only [devNewBoard, DevBoard.devBoard, DevBoard.A, Lay]
    refine ⟨?_, rfl, ?_, ?_, rfl⟩
    · intro us h
      have : us = [Acc.two] := by
        have h' : accs (Ty.iex (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .ro)))) = some [Acc.two] := by
          decide
        rw [h'] at h; exact (Option.some.inj h).symm
      subst this; rfl
    · decide
    · simp [Valid]

/-- The device start over `devNewProg` meets `BoardOK`. -/
theorem devNewBoard_ok : BoardOK devNewProg devNewBoard where
  checked := ok_of_accepts z_checked
  scope := z_scope
  devKind := z_devKind
  wrap := ok_of_accepts z_wrap
  wrapW := ok_of_accepts z_wrapW
  wrapScope := z_wrapScope
  argDrf := DevBoard.z_argDrf
  argTv := DevBoard.z_argTv
  arg := z_arg
  regsIn := DevBoard.devBoard_ok.regsIn
  regsNodup := DevBoard.devBoard_ok.regsNodup
  devCode := .inr (by decide)
  noWinArg := by decide

/-! ## The run -/

/-- The knobs. -/
def K : Promises.Knobs := Promises.Knobs.all

/-- The device start. -/
def c0 : Cfg := startD devNewProg devNewBoard

theorem len0 : (threadSteps devNewProg K .arm c0 0).length = 1 := by decide +kernel
/-- After the call of `setup`. -/
def c1 : Cfg := (threadSteps devNewProg K .arm c0 0)[0]'(by rw [len0]; decide)
theorem len1 : (threadSteps devNewProg K .arm c1 0).length = 1 := by decide +kernel
/-- After `unpack`. -/
def c2 : Cfg := (threadSteps devNewProg K .arm c1 0)[0]'(by rw [len1]; decide)
theorem len2 : (threadSteps devNewProg K .arm c2 0).length = 1 := by decide +kernel
/-- After `split`: at `devNew`. -/
def c3 : Cfg := (threadSteps devNewProg K .arm c2 0)[0]'(by rw [len2]; decide)
theorem len3 : (threadSteps devNewProg K .arm c3 0).length = 2 := by decide +kernel
/-- `devNew` took the fresh-label choice (the second result; the first is `null`). -/
def c4 : Cfg := (threadSteps devNewProg K .arm c3 0)[1]'(by rw [len3]; decide)
theorem len4 : (threadSteps devNewProg K .arm c4 0).length = 1 := by decide +kernel
/-- `ifnull`'s non-null branch: at the load of `q`. -/
def c5 : Cfg := (threadSteps devNewProg K .arm c4 0)[0]'(by rw [len4]; decide)

theorem size5 : c5.ths.size = 1 := by decide +kernel
/-- The thread at the load. -/
def th5 : TTh := c5.ths[0]'(by rw [size5]; decide)
theorem get5 : c5.ths[0]? = some th5 := Array.getElem?_eq_getElem _

/-- The havoc read: the device answers `7`. -/
def c6 : Cfg := { c5 with ths := c5.ths.set! 0 { th5 with term := ret0, env := ("v", τ, [⟨.num 7, 0, 0⟩]) :: th5.env } }

/-- The load of the new device cell `⟨4, 0⟩` is a havoc move. -/
theorem havoc5 : HavocStep K .arm c5 0 c6 :=
  .load (th := th5) (x := "v") (acq := false) (a := .var "q") (e := ret0) (t := .ptr .dev τ) (u := τ)
    (pw := cst (.loc ⟨4, 0⟩ 0)) (b := ⟨4, 0⟩) (ws := [⟨.num 7, 0, 0⟩]) get5 (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) rfl rfl rfl ⟨7, by decide, rfl⟩

-- At `c6` memory holds the device cell at the fresh label 4 (its two messages) and `q : Ptr dev U32` points to it.
#guard c6.mem.size == 2 && c6.mem.all (fun m => m.loc.label == 4) &&
  (match c6.ths[0]? with
   | some th => th.env.any fun e => e.1 == "q" && e.2.1 == .ptr .dev τ
   | none => false)

/-- **The run**: five machine thread steps (`setup`'s call, `unpack`, `split`, `devNew` at a fresh label, `ifnull`)
and a havoc load of the new device cell, from the proved device start. -/
theorem run : TermExtStep.StepsE devNewProg K .arm c0 c6 :=
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.thread 0 (List.getElem_mem _) ⟨_, .refl _, by decide +kernel⟩)) <|
  .step (.inl (.havoc 0 (by decide +kernel) havoc5 ⟨_, .refl _, by decide +kernel⟩)) (.refl _)

/-- **Every thread is well typed** at the configuration that has created device memory and read it through a havoc
move (the frozen `reachable_typed_board`). -/
theorem typed_at_havoc {Init : Res} : ∃ (Eg : GEnv) (Tot : Nat → Res), TermMain.FrameTie devNewProg K .arm c6 Eg Tot :=
  reachable_typed_board (Init := Init) devNewBoard_ok rfl run

/-- **Token race freedom** there (the frozen `token_unique_net_board`). -/
theorem tokens_at_havoc {Init : Res} :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → WeakMem.Ts → Res),
      TermMain.FrameTie devNewProg K .arm c6 Eg Tot ∧ TermMain.SysInvN devNewProg K .arm Init (fun _ => True) c6 Eg Tot HP HS cr db ∧
      ∀ n, TermMain.Debt c6 db (.rg n) = 0 →
      ∀ i j, i < c6.ths.size → j < c6.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  token_unique_net_board devNewBoard_ok rfl run

end DevNewBoard
#print axioms DevNewBoard.devNewBoard_ok
#print axioms DevNewBoard.run
#print axioms DevNewBoard.typed_at_havoc
#print axioms DevNewBoard.tokens_at_havoc
