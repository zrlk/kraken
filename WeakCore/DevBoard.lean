import WeakCore.DmaRingLit
/-! # DevBoard: a concrete device start with one device present.
`nDev = 1` at `devLo = 3` (the program's length, code-base compatible); thread 0's start argument holds the device
handle `Dev[3]` (the location word of label 3) and a read-only register `Reg[3, 32, ro]` of that device (register 4096,
`regs = [(4096, 3)]`). -/
namespace DevBoard
open CoreLang CoreTerm TermRun TermSound TermCut TermScope TermStartW TermStartD DmaRingLit

/-- (Dev) A device package: `∃d. Dev[d] × Reg[d, 32, ro]` (the start-condition shape part, `DevPkgOK`). -/
def A : Ty := .iex (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .ro)))

def devProg : Prog := [
  { name := "setup", idx := [], arg := "a", argTy := A, retTy := .prod A .unit,
    body := .let_ "u" (.atom .unit) (.let_ "r" (.pair (.var "a") (.var "u")) (.ret (.var "r"))) },
  { name := "devMain", idx := [], arg := "u", argTy := .unit, retTy := .unit, body := .ret .unit, kind := .device },
  { name := "main", idx := [], arg := "m", argTy := .prod A .tid, retTy := .unit,
    body := .split (.var "m") "a" "d" (.ret .unit) } ]

def devBoard : Board :=
  { dev := "devMain", devTy := .unit, argTy := A, args := [cst (.loc ⟨3, 0⟩ 0), cst (.num 4096)],
    devLo := 3, nDev := 1, regs := [(4096, 3)] }

theorem z_checked : accepts (checkProg devProg) = true := by decide +kernel
theorem z_scope : ProgScopeOKW devProg = true := by decide +kernel
theorem z_devKind : ((devProg.find? (·.name == devBoard.dev)).map (·.kind == .device)).getD false = true := by
  decide +kernel
theorem z_wrap : accepts (check devProg (bcx devBoard) (boardTerm devBoard.dev devBoard.devTy (mainRet devProg))) = true := by
  decide +kernel
theorem z_wrapW : accepts (checkW devProg (bcx devBoard) (boardTerm devBoard.dev devBoard.devTy (mainRet devProg))) = true := by
  decide +kernel
theorem z_wrapScope : allOK (boardTerm devBoard.dev devBoard.devTy (mainRet devProg)) = true := by decide +kernel
theorem z_argDrf : drf devBoard.argTy = true := by decide +kernel
theorem z_argTv : (TermClose.tb 0 devBoard.argTy && TermTv.mg devBoard.argTy && wrapOK devBoard.argTy) = true := by
  decide +kernel

theorem z_arg : BoardArgOK devProg devBoard := by
  unfold BoardArgOK
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [devBoard, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .inr (.inr ⟨3, by decide, by decide, rfl⟩)
    · exact .inl ⟨4096, rfl⟩
  · intro i
    refine ⟨_, _, 3, rfl, ?_⟩
    simp [devBoard, A, VRR, VR, OpqR, RegAl, WinAl, cst, Promises.TVal.mk0, TEnv.DevL, Cut, TermInit.Eg0, Board.devOf, shp]
    refine ⟨Res.zero, Res.zero, (Res.add_zero _).symm, fun n hn => ?_⟩
    have e : n = 1 := by
      have h2 : some n = some 1 := by rw [← hn]; rfl
      exact Option.some.inj h2
    subst e
    exact ⟨by decide, ⟨⟨⟨by decide, by decide⟩, rfl⟩, rfl⟩, ⟨4096, rfl, rfl, rfl⟩, rfl⟩
  · simp only [devBoard, A, Lay]
    refine ⟨?_, rfl, ?_, ?_, rfl⟩
    · intro us h
      have : us = [Acc.two] := by
        have h' : accs (Ty.iex (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .ro)))) = some [Acc.two] := by decide
        rw [h'] at h; exact (Option.some.inj h).symm
      subst this; rfl
    · decide
    · simp [Valid]

theorem devBoard_ok : BoardOK devProg devBoard where
  checked := ok_of_accepts z_checked
  scope := z_scope
  devKind := z_devKind
  wrap := ok_of_accepts z_wrap
  wrapW := ok_of_accepts z_wrapW
  wrapScope := z_wrapScope
  argDrf := z_argDrf
  argTv := z_argTv
  arg := z_arg
  regsIn := fun r v h => by
    simp only [Board.devOf, devBoard, List.lookup] at h
    split at h <;> simp_all [devBoard]
  regsNodup := by decide
  devCode := .inr (by decide)
  noWinArg := by decide

/-- `InitShapeD` at the device start (one device, a `Dev` and a `Reg` handle in the start words). -/
theorem devBoard_initShape : TermInit.InitShapeD devProg (startD devProg devBoard) devBoard.devOf :=
  initShape_startD devBoard_ok

/-- The start configuration really carries a device. -/
example : (startD devProg devBoard).nDev = 1 ∧ (startD devProg devBoard).devLo = 3 ∧
    (startD devProg devBoard).lbase = 4 := ⟨rfl, rfl, rfl⟩

/-- **Token race freedom at a start with one device present** (`token_unique_net_board` at `devBoard`). -/
theorem dev_tokens_unique_net {k : Promises.Knobs} {arch : WeakMem.Arch} {Init : Res}
    (hk : k.storeDepRts = true) {c : Cfg} (hr : TermExtStep.StepsE devProg k arch (startD devProg devBoard) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → WeakMem.Ts → Res),
      TermMain.FrameTie devProg k arch c Eg Tot ∧ TermMain.SysInvN devProg k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      ∀ n, TermMain.Debt c db (.rg n) = 0 →
      ∀ i j, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  token_unique_net_board devBoard_ok hk hr

end DevBoard
#print axioms DevBoard.devBoard_ok
#print axioms DevBoard.devBoard_initShape
#print axioms DevBoard.dev_tokens_unique_net
