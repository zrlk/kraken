import WeakCore.TermStartD
/-! # TermStartDI: the device start by `spawnI`

The twin of `TermStartD` with the device thread started by `spawnI dev [] da T` instead of `spawn dev da T`: the
device argument's affine parts (tokens, device handles) MOVE to the device thread, and the second-class capabilities
in `T` end in the wrapper (`Cx.handOffR`).  `Board`, `bcx`, `BoardArgOK`, `slotP` and `SpD` are `TermStartD`'s.
New module; `TermStartD` is unchanged.
-/

namespace TermStartDI
open CoreLang CoreTerm CoreTyping TermRun TermSound TermCut TermScope TermInit TermStartW TermMain TermExtStep
open TermSys TermMem TermStep TermSpawn TermStartD
open WeakMem (Arch Ts)

/-- **The wrapper's body of the `spawnI` device start.** As `TermStartD.boardTerm`, with the device thread started by
`spawnI dev [] da T` (at no index arguments). -/
def boardTermI (dev : String) (T : Ty) (rt : Option Ty) : Expr :=
  .let_ "s" (.call "setup" [] (.var "a")) <|
  .split (.var "s") "ca" "da" <|
  .let_ "d" (.tcall .spawnI dev [] (.var "da") T) <|
  .let_ "m" (.pair (.var "ca") (.var "d")) <|
  .let_ "r" (.call "main" [] (.var "m")) (exitTail rt)

/-- The wrapper thread of the `spawnI` device start. -/
def boardThI (p : Prog) (b : Board) : TTh :=
  { term := boardTermI b.dev b.devTy (mainRet p), env := [("a", b.argTy, b.args)] }

/-- **The `spawnI` device start**: its wrapper thread alone, empty memory, empty trace. -/
def startDI (p : Prog) (b : Board) : Cfg :=
  -- lbase = max p.length (devLo + nDev); with `devCode` the device range sits above the code labels.
  { mem := #[], ths := #[boardThI p b], devLo := b.devLo, nDev := b.nDev, lbase := max p.length (b.devLo + b.nDev) }

/-- **The program-side facts of a `spawnI` device start** (`TermStartD.BoardOK` with `wrap`/`wrapW`/`wrapScope` over
`boardTermI`), each decidable for a concrete program except `arg`. The
spawned function must be a `device` decl (`devKind`); `setup` and `main` may be of any kind. -/
structure BoardOKI (p : Prog) (b : Board) : Prop where
  checked : checkProg p = .ok ()
  scope : ProgScopeOKW p = true
  devKind : ((p.find? (·.name == b.dev)).map (·.kind == .device)).getD false = true
  wrap : check p (bcx b) (boardTermI b.dev b.devTy (mainRet p)) = .ok ()
  wrapW : checkW p (bcx b) (boardTermI b.dev b.devTy (mainRet p)) = .ok ()
  wrapScope : allOK (boardTermI b.dev b.devTy (mainRet p)) = true
  argDrf : drf b.argTy = true
  argTv : (TermClose.tb 0 b.argTy && TermTv.mg b.argTy && wrapOK b.argTy) = true
  arg : BoardArgOK p b
  /-- (Dev) every register names a device label of the start's range. -/
  regsIn : ∀ r v, b.devOf r = some v → b.devLo ≤ v ∧ v < b.devLo + b.nDev
  /-- (Dev) no register is listed twice. -/
  regsNodup : (b.regs.map Prod.fst).Nodup
  /-- (Dev) the device labels lie above the code labels: no code value is also a device reference. -/
  devCode : b.nDev = 0 ∨ p.length ≤ b.devLo
  /-- no window type in the argument type; a `tex` witness stays opaque (unpack
  gives a tvar). Window programs start at the window start (`TermStartP`). -/
  noWinArg : noWin b.argTy = true

theorem startDI_get {p : Prog} {b : Board} {i : Nat} {th : TTh} (h : (startDI p b).ths[i]? = some th) :
    i = 0 ∧ th = boardThI p b := by
  simp only [startDI] at h
  rcases i with _ | i
  · simp at h; exact ⟨rfl, h.symm⟩
  · simp at h

/-- The wrapper term, at no hidden positions: no refused allocation, and no tainted call. -/
theorem scan_boardI_clean (ann : Op → Option Ty) (tg : List Ty) (dev : String) (T : Ty) (rt : Option Ty) :
    (scan ann tg [] (boardTermI dev T rt)).1 = [] ∧ ∀ c ∈ (scan ann tg [] (boardTermI dev T rt)).2, c.2 = [] := by
  obtain ⟨h1, h2⟩ := scan_exitTail_clean ann tg rt
  simp only [boardTermI, scan, both, opCalls]
  refine ⟨?_, ?_⟩
  · rw [h1]; (repeat' split) <;> simp_all [hits]
  · intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, taintOf_nil] at hc
    repeat' (rcases hc with hc | hc)
    all_goals first | rfl | exact h2 _ hc | (subst hc; rfl)

/-- The wrapper term has the entry frame's opened-type-package clause, at no type arguments. -/
theorem dyFr_boardI (ann : Op → Option Ty) (tg : List Ty) (p : Prog) (η : TEnv) (b : Board) :
    DyFr p ann tg η [] (boardTermI b.dev b.devTy (mainRet p)) := by
  obtain ⟨h1, h2⟩ := scan_boardI_clean ann tg b.dev b.devTy (mainRet p)
  exact dyFr_init p ann tg η _ [] (fun _ _ h => by simp at h) ⟨h1, fun c hc hne => absurd (h2 c hc) hne⟩

/-- (G′) The entry frame at any start-window ghost under which the start value is a value. -/
theorem entryOK_boardIG {p : Prog} {b : Board} {i : Nat} {gw : Option (Nat → Nat → Bool → Prop)} (B : BoardOKI p b)
    (hv : ∀ i, VRR (fun _ => 0) (Cut (Eg0 p b.devLo b.nDev b.devOf gw) i S0) b.argTy (shp b.argTy) b.args .zero) :
    EntryOK p i (boardThI p b) b.devLo b.nDev b.devOf gw := by
  have hv := hv i
  exact ⟨fun _ => 0, bcx b, ⟨check_sound p _ _ B.wrap, B.wrapW, fun v hm => by
      simp only [bcx, List.mem_singleton] at hm; subst hm; have h3 := B.argTv; simp only [Bool.and_eq_true] at h3; exact h3.2,
      fun k hk _ => absurd hk (Nat.not_lt_zero _)⟩, bcx_tvOK B.argTv,
    ⟨TermSpawn.finv_entry (fun _ _ => trivial) rfl rfl hv B.arg.2.2, fun _ _ _ _ _ _ => rfl,
    heldOK_entry rfl hv⟩, dyFr_boardI annNew (progTgts p) p _ b⟩

/-- **The wrapper's entry frame** at a device start. -/
theorem entryOK_boardI {p : Prog} {b : Board} {i : Nat} (B : BoardOKI p b) :
    EntryOK p i (boardThI p b) b.devLo b.nDev b.devOf :=
  entryOK_boardIG B B.arg.2.1

/-- (G′) `InitShape` at a device start, at any start-window ghost under which the start value is a value. -/
theorem initShape_startDIG {p : Prog} {b : Board} {gw : Option (Nat → Nat → Bool → Prop)} (B : BoardOKI p b)
    (hv : ∀ i, VRR (fun _ => 0) (Cut (Eg0 p b.devLo b.nDev b.devOf gw) i S0) b.argTy (shp b.argTy) b.args .zero) :
    InitShapeD p (startDI p b) b.devOf gw where
  mem := rfl
  pairs := rfl
  bf := rfl
  thr := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDI_get hth
    exact ⟨rfl, rfl, rfl, entryOK_boardIG B hv⟩
  vs0 := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDI_get hth
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun e he w hw => ?_⟩
    simp only [boardThI, List.mem_singleton] at he
    subst he
    rcases B.arg.1 w hw with ⟨m, rfl⟩ | ⟨j, -, rfl⟩ | ⟨l, -, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
  envNoLoc := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDI_get hth
    intro e he w hw a g
    simp only [boardThI, List.mem_singleton] at he
    subst he
    intro hv
    rcases B.arg.1 w hw with ⟨m, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, h1, h2, rfl⟩
    · simp [cst, Promises.TVal.mk0] at hv
    · simp only [cst, Promises.TVal.mk0, WeakMem.Val.loc.injEq] at hv
      obtain ⟨rfl, -⟩ := hv; exact .inl hj
    · simp only [cst, Promises.TVal.mk0, WeakMem.Val.loc.injEq] at hv
      obtain ⟨rfl, -⟩ := hv; exact .inr ⟨h1, h2⟩
  tid0 := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDI_get hth
    rfl
  tys0 := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDI_get hth
    rfl
  codeBase := Nat.le_max_left _ _
  devIn := B.regsIn
  devBase := B.devCode.imp id fun h => ⟨h, Nat.le_max_right _ _⟩

/-- **`InitShape` at a device start.** -/
theorem initShape_startDI {p : Prog} {b : Board} (B : BoardOKI p b) :
    InitShapeD p (startDI p b) b.devOf :=
  initShape_startDIG B B.arg.2.1

/-- **`RunScope` at a device start.** -/
theorem runScope_startDI {p : Prog} {b : Board} (B : BoardOKI p b) : RunScope (startDI p b) :=
  runDRF_init fun i th hth => by
    obtain ⟨-, rfl⟩ := startDI_get hth
    have hσ : AllDrf (boardThI p b).σs := fun σ (hσ : σ ∈ ([] : List Ty)) => by cases hσ
    refine ⟨B.wrapScope, hσ, fun e he => ?_, rfl⟩
    simp only [boardThI, List.mem_singleton] at he
    subst he
    exact B.argDrf

/-- A device start is an `InitOK` start. -/
theorem initOK_startDI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOKI p b) : InitOK p k arch Init (fun _ => True) (startDI p b) :=
  initOK_of (initShape_startDI B) trivial

/-- **The obligations at a device start**. -/
theorem oblX_boardI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOKI p b) :
    ObligationsFX p k arch (SpD p k arch) Init (fun _ => True) (startDI p b) :=
  ⟨(TermSound.typed_dy_of_checked B.checked).1, (TermSound.typed_dy_of_checked B.checked).2, B.scope,
    runScope_startDI B⟩

/-- **Slot-ownership (token) race freedom at a device start** (`token_unique_net_em0` at `startDI`): along every
run of a checked device program from its device start, at every reachable configuration, no region token is held by
two threads' frames unless a promise owes it; in particular no slot word's region is held by the device thread and a
CPU thread at once. This is race freedom of the slot OWNERSHIP protocol, not of memory: the DMA data cells are public
cells, unprotected by this theorem, and data-level DRF is deferred. Trusted device assumption (outside the theorem): the
real device touches only what the code of the device's threads touches (the device thread and every thread
descended from it by spawns). -/
theorem token_unique_net_boardI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOKI p b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDI p b) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      FrameTie p k arch c Eg Tot ∧ SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      ∀ n, Debt c db (.rg n) = 0 →
      ∀ i j, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  ExtArmZ.token_unique_net_em0 (oblX_boardI (Init := Init) B) hk (initOK_startDI (Init := Init) B) hr

/-- **Slot-ownership (token) race freedom at a device start, gross form** at promise-free configurations: no
region token is held by two threads' frames. Not data-level: the DMA data cells are public cells, unprotected by this
theorem; data-level DRF is deferred. The trusted device assumption is as in `token_unique_net_boardI`. -/
theorem token_unique_final_boardI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOKI p b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDI p b) c) (hn : AllNoProm c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), FrameTie p k arch c Eg Tot ∧ ∀ i j n, i < c.ths.size → j < c.ths.size →
      1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  ExtArmZ.token_unique_final_em0 (oblX_boardI (Init := Init) B) hk (initOK_startDI (Init := Init) B) hr hn

/-- **`machine_tokens_main_em0` at a device start**: the system invariant, the net key bounds, the gross bounds
and region-token uniqueness at promise-free configurations, and every thread typed at its cut with `MemInv`. The token
bounds are slot-ownership (token) race freedom; the DMA data cells are public cells, unprotected; data-level DRF is
deferred. The trusted device assumption is as in `token_unique_net_boardI`. -/
theorem machine_tokens_main_boardI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOKI p b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDI p b) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      (∀ key, ExclKey key → KeyNet c Tot HP HS cr db key) ∧
      (AllNoProm c → SysInvW p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
        ∀ i j n, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j) ∧
      ∀ i th, c.ths[i]? = some th → ∃ S ρ η cx Rf Rs, CE η = Cut Eg i S ∧ EnvOK p η ∧ Typed p cx th.term ∧
        FInvR ρ η th.σs (ResumeR p th.stack Rs) cx th.env Rf ∧ Rf + Rs = Tot i ∧
        MemInv (gOf p k arch c i) (CE η) (stOf c.mem c.pairs th) :=
  ExtArmZ.machine_tokens_main_em0 (oblX_boardI (Init := Init) B) hk (initOK_startDI (Init := Init) B) hr

/-- **Every thread of a device start is well typed** along every run, at ONE global environment
(`FrameTie`); the device thread included. This makes no race-freedom claim: the DMA data cells are public cells,
unprotected; data-level DRF is deferred. -/
theorem reachable_typed_boardI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOKI p b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDI p b) c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), FrameTie p k arch c Eg Tot :=
  ExtArmZ.reachable_typed_em0 (oblX_boardI (Init := Init) B) hk (initOK_startDI (Init := Init) B) hr

end TermStartDI
#print axioms TermStartDI.initShape_startDI
#print axioms TermStartDI.runScope_startDI
#print axioms TermStartDI.initOK_startDI
#print axioms TermStartDI.oblX_boardI
#print axioms TermStartDI.token_unique_net_boardI
#print axioms TermStartDI.token_unique_final_boardI
#print axioms TermStartDI.machine_tokens_main_boardI
#print axioms TermStartDI.reachable_typed_boardI
#print axioms TermStartDI.entryOK_boardI
#print axioms TermStartDI.scan_boardI_clean
