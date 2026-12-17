import WeakCore.TermStartLThm
import WeakCore.TermStartP
import WeakCore.DevOwn
import WeakCore.WinOwn
import WeakCore.WinWords
import WeakCore.WinShareOwn
import WeakCore.WinAlign
import WeakCore.WinOwn52
/-! # TermStartLP: the binding start with a window package

The device start for a program that holds BOTH windows and handler-bound lines. It is the binding start
(`TermStartL`/`TermStartLThm`: configuration `startDL`, program `progL p F S`, wrapper `boardTermL`) with the
window start's argument rule (`TermStartP`): `BoardOKLP` lists `BoardOKL`'s fields EXCEPT `noWinArg` (written out,
NOT `extends`), plus `pkg` and `pkgDev`, exactly as `BoardOKP` was cut from `BoardOKI`.

The start lemmas are those of `TermStartLThm`, with the window ghost `gw` threaded as in `TermStartP`. The line words'
value relation under any window ghost follows from `lineArg` (`lineVRR_wal`): every leaf of `lineTy L` is a `Line[_]`
handle, whose handle relation does not read the ghost.

The finals restate, over `BoardOKLP`/`startDL`, every window-start final (`TermStartP`, `WinOwn52`, `WinShareOwn`,
`WinTokensP`) and the four binding-start token/typing finals, each by the proof of its window-start form. The
alignment, configuration-window and per-byte forms take the window start's own conditions `StartWinAl` (T-W3),
`StartRegOut` and, for the configuration window, `StartWinDisj`, as hypotheses, as at the window start.

New module; no existing statement changes. No statement here concerns slot privacy (as `TermStartLThm`). -/
namespace TermStartLP
open CoreLang CoreTerm CoreTyping TermRun TermSound TermCut TermScope TermInit TermStartW TermMain TermExtStep
open TermSys TermMem TermStep TermSpawn TermStartD TermStartL TermStartLEntry TermStartLThm TermStartP
open TermSpawnStep TermClose TermTv DevOwn
open WeakMem (Arch Ts)

/-- **The program-side facts of a binding start with a window package**: `BoardOKL`'s fields over `bl`, WITHOUT
`noWinArg`, plus the window start's `pkg` and `pkgDev`. -/
structure BoardOKLP (p : Prog) (bl : BoardL) (nFn F S : Nat) : Prop where
  checked : checkProg (progL p F S) = .ok ()
  scope : ProgScopeOKW (progL p F S) = true
  devKind : (((progL p F S).find? (·.name == bl.b.dev)).map (·.kind == .device)).getD false = true
  wrap : check (progL p F S) (bcxL bl) (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S) = .ok ()
  wrapW : checkW (progL p F S) (bcxL bl) (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S) = .ok ()
  wrapScope : allOK (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S) = true
  wrapScan : (scan annNew (progTgts (progL p F S)) [] (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S)).1 = [] ∧
    ∀ c ∈ (scan annNew (progTgts (progL p F S)) [] (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S)).2, c.2 = []
  argDrf : drf bl.b.argTy = true
  argTv : (TermClose.tb 0 bl.b.argTy && TermTv.mg bl.b.argTy && wrapOK bl.b.argTy) = true
  arg : BoardArgOK (progL p F S) bl.b
  regsIn : ∀ r v, bl.b.devOf r = some v → bl.b.devLo ≤ v ∧ v < bl.b.devLo + bl.b.nDev
  regsNodup : (bl.b.regs.map Prod.fst).Nodup
  devCode : bl.b.nDev = 0 ∨ (progL p F S).length ≤ bl.b.devLo
  reserved : BindRules.bindReservedOK p = true
  lines : bl.lineArgs.length = 2 * bl.nLines ∧ bl.lineArgs.all (fun w => w.view == 0 && w.rts == 0 && isNumW w) = true
  noLineArg : (BindRules.noLine bl.b.argTy && BindRules.noLine bl.b.devTy) = true
  devCells : (CoreTerm.devCells bl.b.devTy).all devCellOK = true
  lineDrf : drf (lineTy bl.nLines) = true
  lineTv : (TermClose.tb 0 (lineTy bl.nLines) && TermTv.mg (lineTy bl.nLines) && wrapOK (lineTy bl.nLines)) = true
  lineArg : (∀ i, VRR (fun _ => 0) (Cut (Eg0 (progL p F S) bl.b.devLo bl.b.nDev bl.b.devOf) i S0) (lineTy bl.nLines)
      (shp (lineTy bl.nLines)) bl.lineArgs .zero) ∧ Lay [] (lineTy bl.nLines) (lineTy bl.nLines) bl.lineArgs
  /-- (window start) the argument is a non-PCI part beside exactly `pkgTy nFn`. -/
  pkg : pkgArgOK nFn bl.b.argTy = true
  /-- (window start, design restriction) no window in the device-model type. -/
  pkgDev : noWin bl.b.devTy = true

variable {p : Prog} {bl : BoardL} {nFn F S : Nat}

theorem dyFr_boardLP (B : BoardOKLP p bl nFn F S) (η : TEnv) :
    DyFr (progL p F S) annNew (progTgts (progL p F S)) η [] (boardTermL bl.b.dev bl.b.devTy (mainRet (progL p F S)) bl.nLines F S) :=
  dyFr_init (progL p F S) annNew (progTgts (progL p F S)) η _ [] (fun _ _ h => by simp at h)
    ⟨B.wrapScan.1, fun c hc hne => absurd (B.wrapScan.2 c hc) hne⟩

theorem lineWordP (B : BoardOKLP p bl nFn F S) {w : Word} (hw : w ∈ bl.lineArgs) :
    w.view = 0 ∧ w.rts = 0 ∧ ∃ m, w.val = .num m := by
  have h := List.all_eq_true.1 B.lines.2 w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  revert h3; unfold isNumW; split <;> simp_all

/-- (2) The wrapper's entry frame, with the window ghost `gw`. -/
theorem entryOK_boardLPG {i : Nat} {gw : Option (Nat → Nat → Bool → Prop)} (B : BoardOKLP p bl nFn F S)
    (hv : ∀ i, VRR (fun _ => 0) (Cut (Eg0 (progL p F S) bl.b.devLo bl.b.nDev bl.b.devOf gw) i S0) bl.b.argTy
      (shp bl.b.argTy) bl.b.args .zero)
    (hv' : ∀ i, VRR (fun _ => 0) (Cut (Eg0 (progL p F S) bl.b.devLo bl.b.nDev bl.b.devOf gw) i S0) (lineTy bl.nLines)
      (shp (lineTy bl.nLines)) bl.lineArgs .zero) :
    EntryOK (progL p F S) i (boardThL (progL p F S) bl F S) bl.b.devLo bl.b.nDev bl.b.devOf gw := by
  have hv := hv i
  have hv' := hv' i
  exact ⟨fun _ => 0, bcxL bl, ⟨check_sound (progL p F S) _ _ B.wrap, B.wrapW, fun v hm => by
      simp only [bcxL, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · have h3 := B.argTv; simp only [Bool.and_eq_true] at h3; exact h3.2
      · have h3 := B.lineTv; simp only [Bool.and_eq_true] at h3; exact h3.2,
    fun k hk _ => absurd hk (Nat.not_lt_zero _)⟩, bcxL_tvOK B.argTv B.lineTv,
    ⟨finv_entry2 (fun _ _ => trivial) rfl rfl hv B.arg.2.2 hv' B.lineArg.2, fun _ _ _ _ _ _ => rfl,
      heldOK_entry2 rfl hv hv'⟩, dyFr_boardLP B _⟩

/-- (2) The initial shape, with the window ghost `gw`. -/
theorem initShape_startDLPG {gw : Option (Nat → Nat → Bool → Prop)} (B : BoardOKLP p bl nFn F S)
    (hv : ∀ i, VRR (fun _ => 0) (Cut (Eg0 (progL p F S) bl.b.devLo bl.b.nDev bl.b.devOf gw) i S0) bl.b.argTy
      (shp bl.b.argTy) bl.b.args .zero)
    (hv' : ∀ i, VRR (fun _ => 0) (Cut (Eg0 (progL p F S) bl.b.devLo bl.b.nDev bl.b.devOf gw) i S0) (lineTy bl.nLines)
      (shp (lineTy bl.nLines)) bl.lineArgs .zero) :
    InitShapeD (progL p F S) (startDL p bl F S) bl.b.devOf gw where
  mem := rfl
  pairs := rfl
  bf := rfl
  thr := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDL_get hth
    exact ⟨rfl, rfl, rfl, entryOK_boardLPG B hv hv'⟩
  vs0 := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDL_get hth
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun e he w hw => ?_⟩
    simp only [boardThL, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rcases B.arg.1 w hw with ⟨m, rfl⟩ | ⟨j, -, rfl⟩ | ⟨l, -, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2, -⟩ := lineWordP B hw; exact ⟨h1, h2⟩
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
    · obtain ⟨-, -, m, hm⟩ := lineWordP B hw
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

/-- The initial shape without the ghost, from `BoardArgOK` and `lineArg`. -/
theorem initShape_startDLP (B : BoardOKLP p bl nFn F S) :
    InitShapeD (progL p F S) (startDL p bl F S) bl.b.devOf :=
  initShape_startDLPG B B.arg.2.1 B.lineArg.1

theorem runScope_startDLP (B : BoardOKLP p bl nFn F S) : RunScope (startDL p bl F S) :=
  runDRF_init fun i th hth => by
    obtain ⟨-, rfl⟩ := startDL_get hth
    have hσ : AllDrf (boardThL (progL p F S) bl F S).σs := fun σ (hσ : σ ∈ ([] : List Ty)) => by cases hσ
    refine ⟨B.wrapScope, hσ, fun e he => ?_, rfl⟩
    simp only [boardThL, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact B.argDrf
    · exact B.lineDrf

theorem oblX_boardLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S) :
    ObligationsFX (progL p F S) k arch (SpD (progL p F S) k arch) Init (fun _ => True) (startDL p bl F S) :=
  ⟨(TermSound.typed_dy_of_checked B.checked).1, (TermSound.typed_dy_of_checked B.checked).2, B.scope,
    runScope_startDLP B⟩

/-! (4) Ownership one-liners at this start. -/

theorem mmioD_own_deviceLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {n : ExtName} {a : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th) (hterm : th.term = .let_ x (.ext n a) e) (hn : n.devIndexed = true)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧ bl.b.devOf r = some l :=
  DevOwn.mmioD_own_device_of_init (Init := Init) (oblX_boardLP B) hk (initShape_startDLP B) hr hth hterm hn hev

theorem mmioS_own_deviceLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc} {mo : Mo} {a : At} {e : Expr} {rt : Ty}
    {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .num r :: rest ∧ bl.b.devOf r = some l :=
  WinShareOwn.mmioS_own_device_of_init (Init := Init) (oblX_boardLP B) hk (initShape_startDLP B) hr hth hterm hev

theorem winRead_own_deviceLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At}
    {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, bl.b.devOf (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8, bl.b.devOf (bw + o + j) = some l :=
  WinOwn.winRead_own_device_of_init (Init := Init) (oblX_boardLP B) hk (initShape_startDLP B) hr hth hterm hev

theorem winReadS_own_deviceLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At}
    {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, bl.b.devOf (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8, bl.b.devOf (bw + o + j) = some l :=
  WinShareOwn.winReadS_own_device_of_init (Init := Init) (oblX_boardLP B) hk (initShape_startDLP B) hr hth hterm hev

theorem winWordsLtLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hk : k.storeDepRts = true) (hL : WinWords.StartDevLtB bl.b = true) {c : Cfg}
    (hr : StepsE (progL p F S) k arch (startDL p bl F S) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvN (progL p F S) k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧ Eg.devOf = bl.b.devOf ∧
      ∀ (i : Nat) (S' : WeakMem.AllocLabel → Prop) (ρ : Nat → Nat) (d l : Idx) (al : Nat) (wr : Bool) (mw : Wd) (ws : List Word),
        (OpqR ρ (Cut Eg i S') (.winD d l al wr mw) ws ∨ OpqR ρ (Cut Eg i S') (.swin d l al wr mw) ws) →
        ∃ x, ws.map (·.val) = [.num x] ∧ (ev ρ l = 0 ∨ x + ev ρ l < 2 ^ 64) :=
  WinWords.winWordsLt_of_init (Init := Init) (oblX_boardLP B) hk (initShape_startDLP B) hL hr

/-! (i) The line words under any window ghost. -/

/-- Every leaf of the line package `∃l. Line[l] × Line[l]` is a `Line[_]` handle. -/
theorem leaf_lineP {ρ : Nat → Nat} {η : TEnv} {rt : Shp} {ws : List Word} {R : Res} {ρ' : Nat → Nat} {o : Opq}
    {ws' : List Word} {f : Bool} (h : WinAlign.LeafOf ρ η lineP rt ws R ρ' o ws' f) : ∃ l, o = .line l := by
  simp only [lineP, WinAlign.LeafOf] at h
  obtain ⟨_, _, _, _, _, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  rcases h with h | h | h
  · exact ⟨_, h.2.1⟩
  · exact ⟨_, h.2.2.2.1⟩
  · exact ⟨_, h.2.1⟩

/-- Every leaf of the line component `lineTy n` is a `Line[_]` handle. -/
theorem leaf_lineTy : (n : Nat) → ∀ {ρ : Nat → Nat} {η : TEnv} {rt : Shp} {ws : List Word} {R : Res}
    {ρ' : Nat → Nat} {o : Opq} {ws' : List Word} {f : Bool},
    WinAlign.LeafOf ρ η (lineTy n) rt ws R ρ' o ws' f → ∃ l, o = .line l
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [lineTy, WinAlign.LeafOf] at h
  | 1, _, _, _, _, _, _, _, _, _, h => leaf_lineP h
  | n + 2, _, _, _, _, _, _, _, _, _, h => by
      simp only [lineTy, WinAlign.LeafOf] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := h
      rcases h with h | ⟨_, _, h⟩ | h
      · exact leaf_lineP h
      · exact leaf_lineP h
      · exact leaf_lineTy (n + 1) h

/-- (i) The line words are a value under any window ghost `W` (from `lineArg`, at the ghost-free environment). -/
theorem lineVRR_wal (B : BoardOKLP p bl nFn F S) (W : Option (Nat → Nat → Bool → Prop)) (i : Nat) :
    VRR (fun _ => 0) (Cut (Eg0 (progL p F S) bl.b.devLo bl.b.nDev bl.b.devOf W) i S0) (lineTy bl.nLines)
      (shp (lineTy bl.nLines)) bl.lineArgs .zero :=
  WinAlign.VRR_walSet W (lineTy bl.nLines) (fun _ => 0) (Cut (Eg0 (progL p F S) bl.b.devLo bl.b.nDev bl.b.devOf) i S0)
    _ _ _ (fun _ => rfl) (B.lineArg.1 i) (fun ρ' o ws' f hl hO => by
      obtain ⟨l, rfl⟩ := leaf_lineTy bl.nLines hl
      first | exact hO | simpa only [OpqR] using hO)

/-- The initial shape with the start-window ghost, needing only the argument's two start conditions. -/
theorem initShape_startDLP_wal (B : BoardOKLP p bl nFn F S) (hA : WinAlign.StartWinAl (progL p F S) bl.b)
    (hR : WinAlign.StartRegOut (progL p F S) bl.b) :
    InitShapeD (progL p F S) (startDL p bl F S) bl.b.devOf (some (WinAlign.startWal (progL p F S) bl.b)) :=
  initShape_startDLPG B (WinAlign.start_wal B.arg.2.1 hA hR) (lineVRR_wal B _)

/-! (ii) The ghost along every run, and the six alignment / configuration-window finals. -/

theorem walRunLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hA : WinAlign.StartWinAl (progL p F S) bl.b) (hR : WinAlign.StartRegOut (progL p F S) bl.b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c) :
    SysInvOD (progL p F S) k arch Init bl.b.devOf c (some (WinAlign.startWal (progL p F S) bl.b)) :=
  od_run (Init := Init) (oblX_boardLP B) hk
    (A9SpawnFinal.startOKX_of_initOK (initOK_of (initShape_startDLP B) trivial))
    (od_init (initShape_startDLP_wal B hA hR)) hr

theorem winRead_alignedLP {k : Promises.Knobs} {arch : Arch} (B : BoardOKLP p bl nFn F S)
    (hA : WinAlign.StartWinAl (progL p F S) bl.b) (hR : WinAlign.StartRegOut (progL p F S) bl.b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ b0 A ow, ws.map (·.val) = [.num b0, .num A, ow] ∧ ∀ o, ow = .num o → winOk w A o = true →
      Wd.bits w / 8 ∣ b0 + o ∧ ∃ m f, WinAlign.startWal (progL p F S) bl.b (b0 + o) m f ∧ Wd.bits w ≤ m :=
  WinAlign.winAl_of_od (walRunLP (Init := .zero) B hA hR hk hr) hth hterm hev

theorem mmioD_alignedLP {k : Promises.Knobs} {arch : Arch} (B : BoardOKLP p bl nFn F S)
    (hA : WinAlign.StartWinAl (progL p F S) bl.b) (hR : WinAlign.StartRegOut (progL p F S) bl.b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc}
    {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRD d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWD d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧
      ((∃ m, WinAlign.startWal (progL p F S) bl.b r m true) → Wd.bits w / 8 ∣ r ∧
        ∃ m f, WinAlign.startWal (progL p F S) bl.b r m f ∧ Wd.bits w ≤ m) :=
  WinAlign.regAl_of_od (walRunLP (Init := .zero) B hA hR hk hr) hth hterm hev

theorem winRead_cfgLP {k : Promises.Knobs} {arch : Arch} (B : BoardOKLP p bl nFn F S)
    (hA : WinAlign.StartWinAl (progL p F S) bl.b) (hR : WinAlign.StartRegOut (progL p F S) bl.b)
    (hD : WinAlign.StartWinDisj (progL p F S) bl.b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ b0 A ow, ws.map (·.val) = [.num b0, .num A, ow] ∧ ∀ o, ow = .num o → winOk w A o = true →
      WinAlign.startWal (progL p F S) bl.b (b0 + o) 32 true →
      (b0 + o) / 4 = (b0 + o + Wd.bits w / 8 - 1) / 4 ∨
        ∃ m, WinAlign.startWal (progL p F S) bl.b (b0 + o) m false ∧ Wd.bits w ≤ m := by
  obtain ⟨b0, A, ow, hw, h⟩ := winRead_alignedLP B hA hR hk hr hth hterm hev
  refine ⟨b0, A, ow, hw, fun o ho hok hc => ?_⟩
  obtain ⟨hd, m, f, hm, hle⟩ := h o ho hok
  cases f with
  | true => exact .inl (WinAlign.no_cross4 (WinAlign.startWal_fixed_eq hD hm hc ▸ hle) hd)
  | false => exact .inr ⟨m, hm, hle⟩

theorem mmioD_cfgLP {k : Promises.Knobs} {arch : Arch} (B : BoardOKLP p bl nFn F S)
    (hA : WinAlign.StartWinAl (progL p F S) bl.b) (hR : WinAlign.StartRegOut (progL p F S) bl.b)
    (hD : WinAlign.StartWinDisj (progL p F S) bl.b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc}
    {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRD d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWD d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧
      (WinAlign.startWal (progL p F S) bl.b r 32 true → r / 4 = (r + Wd.bits w / 8 - 1) / 4 ∨
        ∃ m, WinAlign.startWal (progL p F S) bl.b r m false ∧ Wd.bits w ≤ m) := by
  obtain ⟨l, r, rest, hw, h⟩ := mmioD_alignedLP B hA hR hk hr hth hterm hev
  refine ⟨l, r, rest, hw, fun hc => ?_⟩
  obtain ⟨hd, m, f, hm, hle⟩ := h ⟨32, hc⟩
  cases f with
  | true => exact .inl (WinAlign.no_cross4 (WinAlign.startWal_fixed_eq hD hm hc ▸ hle) hd)
  | false => exact .inr ⟨m, hm, hle⟩

theorem winReadS_alignedLP {k : Promises.Knobs} {arch : Arch} (B : BoardOKLP p bl nFn F S)
    (hA : WinAlign.StartWinAl (progL p F S) bl.b) (hR : WinAlign.StartRegOut (progL p F S) bl.b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ b0 A ow, ws.map (·.val) = [.num b0, .num A, ow] ∧ ∀ o, ow = .num o → winOk w A o = true →
      Wd.bits w / 8 ∣ b0 + o ∧ ∃ m f, WinAlign.startWal (progL p F S) bl.b (b0 + o) m f ∧ Wd.bits w ≤ m :=
  WinAlign.winAlS_of_od (walRunLP (Init := .zero) B hA hR hk hr) hth hterm hev

theorem mmioS_alignedLP {k : Promises.Knobs} {arch : Arch} (B : BoardOKLP p bl nFn F S)
    (hA : WinAlign.StartWinAl (progL p F S) bl.b) (hR : WinAlign.StartRegOut (progL p F S) bl.b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc}
    {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ r rest, ws.map (·.val) = .num r :: rest ∧
      ((∃ m, WinAlign.startWal (progL p F S) bl.b r m true) → Wd.bits w / 8 ∣ r ∧
        ∃ m f, WinAlign.startWal (progL p F S) bl.b r m f ∧ Wd.bits w ≤ m) :=
  WinAlign.sregAl_of_od (walRunLP (Init := .zero) B hA hR hk hr) hth hterm hev

/-! ## Token and typing finals at this start (as `TermStartLThm` :131-167 and `WinTokensP`) -/

/-- This start is an `InitOK` start. -/
theorem initOK_startDLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S) :
    InitOK (progL p F S) k arch Init (fun _ => True) (startDL p bl F S) :=
  initOK_of (initShape_startDLP B) trivial

/-- **Region-token race freedom at the binding start with a window package** (`.rg n`), as
`TermStartLThm.token_unique_net_boardL` and `WinTokensP.token_unique_net_boardP`. A token/ownership fact over all
runs; it makes no statement about a line's slot being private, and it is not data-level. -/
theorem token_unique_net_boardLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      FrameTie (progL p F S) k arch c Eg Tot ∧ SysInvN (progL p F S) k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      ∀ n, Debt c db (.rg n) = 0 →
      ∀ i j, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  ExtArmZ.token_unique_net_em0 (oblX_boardLP (Init := Init) B) hk (initOK_startDLP (Init := Init) B) hr

/-- **Gross form** at promise-free configurations, as `token_unique_final_boardL`. -/
theorem token_unique_final_boardLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c) (hn : AllNoProm c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), FrameTie (progL p F S) k arch c Eg Tot ∧ ∀ i j n, i < c.ths.size → j < c.ths.size →
      1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  ExtArmZ.token_unique_final_em0 (oblX_boardLP (Init := Init) B) hk (initOK_startDLP (Init := Init) B) hr hn

/-- **`machine_tokens_main_em0` at the binding start with a window package**, as `machine_tokens_main_boardL`. -/
theorem machine_tokens_main_boardLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvN (progL p F S) k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      (∀ key, ExclKey key → KeyNet c Tot HP HS cr db key) ∧
      (AllNoProm c → SysInvW (progL p F S) k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
        ∀ i j n, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j) ∧
      ∀ i th, c.ths[i]? = some th → ∃ S' ρ η cx Rf Rs, CE η = Cut Eg i S' ∧ EnvOK (progL p F S) η ∧ Typed (progL p F S) cx th.term ∧
        FInvR ρ η th.σs (ResumeR (progL p F S) th.stack Rs) cx th.env Rf ∧ Rf + Rs = Tot i ∧
        MemInv (gOf (progL p F S) k arch c i) (CE η) (stOf c.mem c.pairs th) :=
  ExtArmZ.machine_tokens_main_em0 (oblX_boardLP (Init := Init) B) hk (initOK_startDLP (Init := Init) B) hr

/-- **Every thread of the binding start with a window package is well typed** along every run, as
`reachable_typed_boardL`. This makes no race-freedom claim. -/
theorem reachable_typed_boardLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), FrameTie (progL p F S) k arch c Eg Tot :=
  ExtArmZ.reachable_typed_em0 (oblX_boardLP (Init := Init) B) hk (initOK_startDLP (Init := Init) B) hr

/-! ## The remaining window finals at this start (as `TermStartP.winRead_ltP` and `WinOwn52`) -/

/-- **(Win) Event form**, as `TermStartP.winRead_ltP`. -/
theorem winRead_ltLP {k : Promises.Knobs} {arch : Arch} {Init : Res} (B : BoardOKLP p bl nFn F S)
    (hk : k.storeDepRts = true) (hL : WinWords.StartDevLtB bl.b = true) {c : Cfg}
    (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At}
    {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (Aw = 0 ∨ bw + Aw < 2 ^ 64) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → bw + o + Wd.bits w / 8 < 2 ^ 64 := by
  obtain ⟨l, bw, Aw, ow, hw, hd, -⟩ := winRead_own_deviceLP (Init := Init) B hk hr hth hterm hev
  have hlt := WinWords.win_lt hL hd
  refine ⟨bw, Aw, ow, hw, hlt, fun o _ hok => ?_⟩
  have hok' := hok
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hlt with h0 | h1
  · subst h0; rw [WinWords.winOk_zero] at hok; exact absurd hok (by decide)
  · omega

/-- **(Win, per byte) Exclusive windows**, as `WinOwn52.winRead_own52P`. -/
theorem winRead_own52LP {k : Promises.Knobs} {arch : Arch} (B : BoardOKLP p bl nFn F S)
    (hA : WinAlign.StartWinAl (progL p F S) bl.b) (hR : WinAlign.StartRegOut (progL p F S) bl.b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    WinOwn52.Own52 (progL p F S) bl.b w ws :=
  WinOwn52.own52_lift B.arg (WinOwn52.own52_of_od (walRunLP (Init := .zero) B hA hR hk hr) hth hterm hev)

/-- **(Win, per byte) Shared windows**, as `WinOwn52.winReadS_own52P`. -/
theorem winReadS_own52LP {k : Promises.Knobs} {arch : Arch} (B : BoardOKLP p bl nFn F S)
    (hA : WinAlign.StartWinAl (progL p F S) bl.b) (hR : WinAlign.StartRegOut (progL p F S) bl.b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    WinOwn52.Own52 (progL p F S) bl.b w ws :=
  WinOwn52.own52_lift B.arg (WinOwn52.own52S_of_od (walRunLP (Init := .zero) B hA hR hk hr) hth hterm hev)

end TermStartLP
#print axioms TermStartLP.initShape_startDLPG
#print axioms TermStartLP.oblX_boardLP
#print axioms TermStartLP.mmioD_own_deviceLP
#print axioms TermStartLP.mmioS_own_deviceLP
#print axioms TermStartLP.winRead_own_deviceLP
#print axioms TermStartLP.winReadS_own_deviceLP
#print axioms TermStartLP.winWordsLtLP
#print axioms TermStartLP.lineVRR_wal
#print axioms TermStartLP.walRunLP
#print axioms TermStartLP.winRead_alignedLP
#print axioms TermStartLP.mmioD_alignedLP
#print axioms TermStartLP.winRead_cfgLP
#print axioms TermStartLP.mmioD_cfgLP
#print axioms TermStartLP.winReadS_alignedLP
#print axioms TermStartLP.mmioS_alignedLP
#print axioms TermStartLP.initOK_startDLP
#print axioms TermStartLP.token_unique_net_boardLP
#print axioms TermStartLP.token_unique_final_boardLP
#print axioms TermStartLP.machine_tokens_main_boardLP
#print axioms TermStartLP.reachable_typed_boardLP
#print axioms TermStartLP.winRead_ltLP
#print axioms TermStartLP.winRead_own52LP
#print axioms TermStartLP.winReadS_own52LP
