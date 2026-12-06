import WeakCore.TermStartL
import WeakCore.TermStartLEntry
/-! # TermStartLThm: the theorems at the binding start

Twins of `TermStartDI` :53–195 at `startDL`, over the program `p′ = p ++ BindDecls.bindDecls F S`. The wrapper
thread starts with two variables, `a` (the start argument) and `ln` (the line component); the line threads,
the device thread and `main` are spawned by the wrapper's term and covered by the general spawn machinery.
Fields used: the BoardOKI fields over p′ / `bcxL` / `boardTermL`, and
`lines`, `lineDrf`, `lineTv`, `lineArg`, `wrapScan`.
No statement here concerns slot privacy; none needs the handler environment copyable.
-/

namespace TermStartLThm
open CoreLang CoreTerm CoreTyping TermRun TermSound TermCut TermScope TermInit TermStartW TermMain TermExtStep
open TermSys TermMem TermStep TermSpawn TermStartD TermStartL TermStartLEntry
open WeakMem (Arch Ts)


theorem startDL_get {p : Prog} {bl : BoardL} {F S i : Nat} {th : TTh} (h : (startDL p bl F S).ths[i]? = some th) :
    i = 0 ∧ th = boardThL (progL p F S) bl F S := by
  simp only [startDL] at h
  rcases i with _ | i
  · simp at h; exact ⟨rfl, h.symm⟩
  · simp at h

/-- `bcxL`'s type variables are well formed (`TermStartD.bcx_tvOK` with two variables). -/
theorem bcxL_tvOK {bl : BoardL}
    (h : (TermClose.tb 0 bl.b.argTy && TermTv.mg bl.b.argTy && wrapOK bl.b.argTy) = true)
    (h' : (TermClose.tb 0 (lineTy bl.nLines) && TermTv.mg (lineTy bl.nLines) && wrapOK (lineTy bl.nLines)) = true) :
    TermTv.TvOK (bcxL bl) := by
  simp only [Bool.and_eq_true] at h h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [bcxL, h.1.1, h.1.2, h'.1.1, h'.1.2, Cx.opaqueOK] <;> decide

/-- The wrapper term has the entry frame's opened-type-package clause. `wrapScan` is the scan-clean pair at
`annNew`/`progTgts p′`, as `scan_boardI_clean` gives for `boardTermI`. -/
theorem dyFr_boardL {p : Prog} {bl : BoardL} {F S : Nat} (B : BoardOKL p bl F S) (η : TEnv) :
    DyFr (progL p F S) annNew (progTgts (progL p F S)) η [] (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S) :=
  dyFr_init (progL p F S) annNew (progTgts (progL p F S)) η _ [] (fun _ _ h => by simp at h)
    ⟨B.wrapScan.1, fun c hc hne => absurd (B.wrapScan.2 c hc) hne⟩

/-- **The wrapper's entry frame** at the binding start. -/
theorem entryOK_boardL {p : Prog} {bl : BoardL} {F S i : Nat} (B : BoardOKL p bl F S) :
    EntryOK (progL p F S) i (boardThL (progL p F S) bl F S) bl.b.devLo bl.b.nDev bl.b.devOf := by
  have hv := B.arg.2.1 i
  have hv' := B.lineArg.1 i   -- lineArg = (∀ i, VRR … (lineTy L) (shp (lineTy L)) lineArgs .zero) ∧ Lay … (as BoardArgOK clauses 2–3)
  exact ⟨fun _ => 0, bcxL bl, ⟨check_sound (progL p F S) _ _ B.wrap, B.wrapW, fun v hm => by
      simp only [bcxL, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · have h3 := B.argTv; simp only [Bool.and_eq_true] at h3; exact h3.2
      · have h3 := B.lineTv; simp only [Bool.and_eq_true] at h3; exact h3.2,
    fun k hk _ => absurd hk (Nat.not_lt_zero _)⟩, bcxL_tvOK B.argTv B.lineTv,
    ⟨finv_entry2 (fun _ _ => trivial) rfl rfl hv B.arg.2.2 hv' B.lineArg.2, fun _ _ _ _ _ _ => rfl,
      heldOK_entry2 rfl hv hv'⟩, dyFr_boardL B _⟩

/-- A line word is a number word with zero view and read timestamp (`lineArgOK`). -/
theorem lineWord {p : Prog} {bl : BoardL} {F S : Nat} (B : BoardOKL p bl F S) {w : Word} (hw : w ∈ bl.lineArgs) :
    w.view = 0 ∧ w.rts = 0 ∧ ∃ m, w.val = .num m := by
  -- lines = `ws.length = 2*L ∧ ws.all (fun w => w.view == 0 && w.rts == 0 && isNumW w)`
  have h := List.all_eq_true.1 B.lines.2 w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  revert h3; unfold isNumW; split <;> simp_all

/-- **`InitShape` at the binding start.** -/
theorem initShape_startDL {p : Prog} {bl : BoardL} {F S : Nat} (B : BoardOKL p bl F S) :
    InitShapeD (progL p F S) (startDL p bl F S) bl.b.devOf where
  mem := rfl
  pairs := rfl
  bf := rfl
  thr := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDL_get hth
    exact ⟨rfl, rfl, rfl, entryOK_boardL B⟩
  vs0 := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDL_get hth
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun e he w hw => ?_⟩
    simp only [boardThL, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rcases B.arg.1 w hw with ⟨m, rfl⟩ | ⟨j, -, rfl⟩ | ⟨l, -, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2, -⟩ := lineWord B hw; exact ⟨h1, h2⟩
  envNoLoc := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDL_get hth
    intro e he w hw a g hv
    simp only [boardThL, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rcases B.arg.1 w hw with ⟨m, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, h1, h2, rfl⟩
      · simp [cst, Promises.TVal.mk0] at hv
      · simp only [cst, Promises.TVal.mk0, WeakMem.Val.loc.injEq] at hv
        obtain ⟨rfl, -⟩ := hv; exact .inl hj
      · simp only [cst, Promises.TVal.mk0, WeakMem.Val.loc.injEq] at hv
        obtain ⟨rfl, -⟩ := hv; exact .inr ⟨h1, h2⟩
    · obtain ⟨-, -, m, hm⟩ := lineWord B hw
      rw [hm] at hv; cases hv
  tid0 := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDL_get hth
    rfl
  tys0 := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDL_get hth
    rfl
  codeBase := Nat.le_max_left _ _
  devIn := B.regsIn
  devBase := B.devCode.imp id fun h => ⟨h, Nat.le_max_right _ _⟩

/-- **`RunScope` at the binding start.** -/
theorem runScope_startDL {p : Prog} {bl : BoardL} {F S : Nat} (B : BoardOKL p bl F S) :
    RunScope (startDL p bl F S) :=
  runDRF_init fun i th hth => by
    obtain ⟨-, rfl⟩ := startDL_get hth
    have hσ : AllDrf (boardThL (progL p F S) bl F S).σs := fun σ (hσ : σ ∈ ([] : List Ty)) => by cases hσ
    refine ⟨B.wrapScope, hσ, fun e he => ?_, rfl⟩
    simp only [boardThL, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact B.argDrf
    · exact B.lineDrf

/-- The binding start is an `InitOK` start. -/
theorem initOK_startDL {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bl : BoardL} {F S : Nat}
    (B : BoardOKL p bl F S) : InitOK (progL p F S) k arch Init (fun _ => True) (startDL p bl F S) :=
  initOK_of (initShape_startDL B) trivial

/-- **The obligations at the binding start.** -/
theorem oblX_boardL {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bl : BoardL} {F S : Nat}
    (B : BoardOKL p bl F S) :
    ObligationsFX (progL p F S) k arch (SpD (progL p F S) k arch) Init (fun _ => True) (startDL p bl F S) :=
  ⟨(TermSound.typed_dy_of_checked B.checked).1, (TermSound.typed_dy_of_checked B.checked).2, B.scope,
    runScope_startDL B⟩

/-- **Region-token race freedom at the binding start** (`.rg n`) (`token_unique_net_em0` at `startDL`), as
`TermStartDI.token_unique_net_boardI`. A token/ownership fact over all runs; it makes no statement about a
line's slot being private. -/
theorem token_unique_net_boardL {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bl : BoardL} {F S : Nat}
    (B : BoardOKL p bl F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      FrameTie (progL p F S) k arch c Eg Tot ∧ SysInvN (progL p F S) k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      ∀ n, Debt c db (.rg n) = 0 →
      ∀ i j, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  ExtArmZ.token_unique_net_em0 (oblX_boardL (Init := Init) B) hk (initOK_startDL (Init := Init) B) hr

/-- **Gross form** at promise-free configurations, as `token_unique_final_boardI`. -/
theorem token_unique_final_boardL {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bl : BoardL}
    {F S : Nat} (B : BoardOKL p bl F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c) (hn : AllNoProm c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), FrameTie (progL p F S) k arch c Eg Tot ∧ ∀ i j n, i < c.ths.size → j < c.ths.size →
      1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  ExtArmZ.token_unique_final_em0 (oblX_boardL (Init := Init) B) hk (initOK_startDL (Init := Init) B) hr hn

/-- **`machine_tokens_main_em0` at the binding start**, as `machine_tokens_main_boardI`. -/
theorem machine_tokens_main_boardL {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bl : BoardL}
    {F S : Nat} (B : BoardOKL p bl F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvN (progL p F S) k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      (∀ key, ExclKey key → KeyNet c Tot HP HS cr db key) ∧
      (AllNoProm c → SysInvW (progL p F S) k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
        ∀ i j n, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j) ∧
      ∀ i th, c.ths[i]? = some th → ∃ S' ρ η cx Rf Rs, CE η = Cut Eg i S' ∧ EnvOK (progL p F S) η ∧ Typed (progL p F S) cx th.term ∧
        FInvR ρ η th.σs (ResumeR (progL p F S) th.stack Rs) cx th.env Rf ∧ Rf + Rs = Tot i ∧
        MemInv (gOf (progL p F S) k arch c i) (CE η) (stOf c.mem c.pairs th) :=
  ExtArmZ.machine_tokens_main_em0 (oblX_boardL (Init := Init) B) hk (initOK_startDL (Init := Init) B) hr

/-- **Every thread of the binding start is well typed** along every run, as `reachable_typed_boardI`. -/
theorem reachable_typed_boardL {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bl : BoardL} {F S : Nat}
    (B : BoardOKL p bl F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), FrameTie (progL p F S) k arch c Eg Tot :=
  ExtArmZ.reachable_typed_em0 (oblX_boardL (Init := Init) B) hk (initOK_startDL (Init := Init) B) hr

end TermStartLThm
#print axioms TermStartLThm.entryOK_boardL
#print axioms TermStartLThm.initShape_startDL
#print axioms TermStartLThm.runScope_startDL
#print axioms TermStartLThm.oblX_boardL
#print axioms TermStartLThm.token_unique_net_boardL
#print axioms TermStartLThm.token_unique_final_boardL
#print axioms TermStartLThm.machine_tokens_main_boardL
#print axioms TermStartLThm.reachable_typed_boardL
