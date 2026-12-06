import WeakCore.WinAlign
/-! # TermStartP: the window package start

The device start for programs that hold windows. Its argument is a non-PCI part `l` beside the GENERATED package
part `pkgTy k`, checked by `pkgArgOK`. The start is
`startDI`'s wrapper on `bp.b` (`startDP`). `BoardOKP` lists `BoardOKI`'s fields EXCEPT `noWinArg` (written out, NOT
`extends`), plus `pkg` and `pkgDev`. The window finals of `WinOwn`/`WinWords`/`WinAlign` are restated here over
`BoardOKP`/`startDP` (`…P`), by COPYING the proofs of their `BoardOKI` forms: under the older starts'
`noWinArg` the argument type holds no window type (a `tex` witness stays opaque: unpack gives a tvar), so the
`BoardOK`/`BoardOKI` forms do not cover window programs.
New module; no existing statement changes. -/

namespace TermStartP
open CoreLang CoreTerm CoreTyping TermRun TermSound TermCut TermScope TermInit TermStartW TermMain TermExtStep
open TermSys TermMem TermStep TermSpawn TermStartD TermStartDI TermClose TermTv TermSpawnStep DevOwn
open WeakMem (Arch Ts AllocLabel)

/-! ## (a) The generated package type (57 words) -/

/-- One BAR piece, inside a function's `∃d`: `∃n. (WinD[d, n, al 3, wr, w64] × Int[n]) × U64` — base, length,
offset. -/
def pieceTy : Ty :=
  .iex (.prod (.prod (.opq (.winD (.var 1) (.var 0) 3 true .w64)) (.intS (.var 0))) (.fix false .w64))

/-- The configuration window, inside a function's `∃d`: `∃n. WinD[d, n, al 12, ro, w32] × Int[n]` (
the same type as `Q1Probe.cfgPiece`). -/
def cfgTy : Ty :=
  .iex (.prod (.opq (.winD (.var 1) (.var 0) 12 false .w32)) (.intS (.var 0)))

/-- `k`-fold right-nested product of `t` (`k = 0`: `Unit`). -/
def prodN (t : Ty) : Nat → Ty
  | 0 => .unit
  | 1 => t
  | k + 2 => .prod t (prodN t (k + 1))

/-- One PCI function's package, first version (no lines): `∃d. Dev[d] × (18 pieces × cfg)`, BAR-major. -/
def fnPkgTy : Ty := .iex (.prod (.opq (.dev (.var 0))) (.prod (prodN pieceTy 18) cfgTy))

/-- **The generated package part** for `k` PCI functions. -/
def pkgTy (k : Nat) : Ty := prodN fnPkgTy k

/-! ## (b) The start-argument check (`noWin`/`noWinO` live in `TermStartD`, where the older starts' `noWinArg` reads them) -/

/-- The window start's argument: a non-PCI part `l` beside the generated package part, which must be exactly
`pkgTy k`; no window, shared window or shared register anywhere in `l`. -/
def pkgArgOK (k : Nat) (t : Ty) : Bool :=
  match t with
  | .prod l q => q == pkgTy k && noWin l
  | _ => false

/-- The boolean check is the real equality (`Ty` derives `DecidableEq`; no hand-written `BEq Ty`). -/
theorem pkgArgOK_iff (k : Nat) (t : Ty) :
    pkgArgOK k t = true ↔ ∃ l, t = .prod l (pkgTy k) ∧ noWin l = true := by
  constructor
  · intro h
    cases t
    case prod l q =>
      obtain ⟨hq, hl⟩ := Bool.and_eq_true_iff.mp (show (q == pkgTy k && noWin l) = true from h)
      exact ⟨l, congrArg (Ty.prod l) (eq_of_beq hq), hl⟩
    all_goals first | cases h | simp only [pkgArgOK] at h
  · rintro ⟨l, rfl, hl⟩
    show (pkgTy k == pkgTy k && noWin l) = true
    exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true' _, hl⟩

/-! ## The window start -/

/-- A window start: a device start (`Board`) and the number of PCI functions its generated part holds. -/
structure BoardP where
  b : Board
  nFn : Nat

/-- **The window start**: `startDI`'s wrapper on `bp.b`. -/
abbrev startDP (p : Prog) (bp : BoardP) : Cfg := startDI p bp.b

/-- **The program-side facts of a window start**: `BoardOKI`'s fields over `bp.b`, WITHOUT `noWinArg`, plus the
check `pkg` and the design restriction `pkgDev` (no window in the device-model type). -/
structure BoardOKP (p : Prog) (bp : BoardP) : Prop where
  checked : checkProg p = .ok ()
  scope : ProgScopeOKW p = true
  devKind : ((p.find? (·.name == bp.b.dev)).map (·.kind == .device)).getD false = true
  wrap : check p (bcx bp.b) (boardTermI bp.b.dev bp.b.devTy (mainRet p)) = .ok ()
  wrapW : checkW p (bcx bp.b) (boardTermI bp.b.dev bp.b.devTy (mainRet p)) = .ok ()
  wrapScope : allOK (boardTermI bp.b.dev bp.b.devTy (mainRet p)) = true
  argDrf : drf bp.b.argTy = true
  argTv : (TermClose.tb 0 bp.b.argTy && TermTv.mg bp.b.argTy && wrapOK bp.b.argTy) = true
  arg : BoardArgOK p bp.b
  regsIn : ∀ r v, bp.b.devOf r = some v → bp.b.devLo ≤ v ∧ v < bp.b.devLo + bp.b.nDev
  regsNodup : (bp.b.regs.map Prod.fst).Nodup
  devCode : bp.b.nDev = 0 ∨ p.length ≤ bp.b.devLo
  /-- the argument is a non-PCI part beside exactly `pkgTy nFn`, with no window in the non-PCI part. -/
  pkg : pkgArgOK bp.nFn bp.b.argTy = true
  /-- (design restriction) no window in the device-model type. -/
  pkgDev : noWin bp.b.devTy = true

/-! ## Support copies (proofs of the `BoardOKI` forms, copied with `B : BoardOKP`) -/

theorem entryOK_boardPG {p : Prog} {bp : BoardP} {i : Nat} {gw : Option (Nat → Nat → Bool → Prop)} (B : BoardOKP p bp)
    (hv : ∀ i, VRR (fun _ => 0) (Cut (Eg0 p bp.b.devLo bp.b.nDev bp.b.devOf gw) i S0) bp.b.argTy (shp bp.b.argTy)
      bp.b.args .zero) :
    EntryOK p i (boardThI p bp.b) bp.b.devLo bp.b.nDev bp.b.devOf gw := by
  have hv := hv i
  exact ⟨fun _ => 0, bcx bp.b, ⟨check_sound p _ _ B.wrap, B.wrapW, fun v hm => by
      simp only [bcx, List.mem_singleton] at hm; subst hm; have h3 := B.argTv; simp only [Bool.and_eq_true] at h3; exact h3.2,
      fun k hk _ => absurd hk (Nat.not_lt_zero _)⟩, bcx_tvOK B.argTv,
    ⟨TermSpawn.finv_entry (fun _ _ => trivial) rfl rfl hv B.arg.2.2, fun _ _ _ _ _ _ => rfl,
    heldOK_entry rfl hv⟩, dyFr_boardI annNew (progTgts p) p _ bp.b⟩

theorem initShape_startDPG {p : Prog} {bp : BoardP} {gw : Option (Nat → Nat → Bool → Prop)} (B : BoardOKP p bp)
    (hv : ∀ i, VRR (fun _ => 0) (Cut (Eg0 p bp.b.devLo bp.b.nDev bp.b.devOf gw) i S0) bp.b.argTy (shp bp.b.argTy)
      bp.b.args .zero) :
    InitShapeD p (startDP p bp) bp.b.devOf gw where
  mem := rfl
  pairs := rfl
  bf := rfl
  thr := fun i th hth => by
    obtain ⟨-, rfl⟩ := startDI_get hth
    exact ⟨rfl, rfl, rfl, entryOK_boardPG B hv⟩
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

theorem initShape_startDP {p : Prog} {bp : BoardP} (B : BoardOKP p bp) :
    InitShapeD p (startDP p bp) bp.b.devOf :=
  initShape_startDPG B B.arg.2.1

theorem runScope_startDP {p : Prog} {bp : BoardP} (B : BoardOKP p bp) : RunScope (startDP p bp) :=
  runDRF_init fun i th hth => by
    obtain ⟨-, rfl⟩ := startDI_get hth
    have hσ : AllDrf (boardThI p bp.b).σs := fun σ (hσ : σ ∈ ([] : List Ty)) => by cases hσ
    refine ⟨B.wrapScope, hσ, fun e he => ?_, rfl⟩
    simp only [boardThI, List.mem_singleton] at he
    subst he
    exact B.argDrf

theorem oblX_boardP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP}
    (B : BoardOKP p bp) :
    ObligationsFX p k arch (SpD p k arch) Init (fun _ => True) (startDP p bp) :=
  ⟨(TermSound.typed_dy_of_checked B.checked).1, (TermSound.typed_dy_of_checked B.checked).2, B.scope,
    runScope_startDP B⟩

theorem walRunP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP} (B : BoardOKP p bp)
    (hA : WinAlign.StartWinAl p bp.b) (hR : WinAlign.StartRegOut p bp.b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c) : SysInvOD p k arch Init bp.b.devOf c (some (WinAlign.startWal p bp.b)) :=
  od_run (Init := Init) (oblX_boardP B) hk
    (A9SpawnFinal.startOKX_of_initOK (initOK_of (initShape_startDP B) trivial))
    (od_init (initShape_startDPG B (WinAlign.start_wal B.arg.2.1 hA hR))) hr

/-! ## The window finals at the window start (9 P-forms) -/

/-- **(Win) Window reads stay in one device, at a window start.** As `WinOwn.winRead_own_deviceI`. -/
theorem winRead_own_deviceP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP}
    (B : BoardOKP p bp) (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDP p bp) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At}
    {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, bp.b.devOf (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8, bp.b.devOf (bw + o + j) = some l :=
  WinOwn.winRead_own_device_of_init (Init := Init) (oblX_boardP B) hk (initShape_startDP B) hr hth hterm hev

/-- **(Win) Window words stay below 2^64, at a window start.** As `WinWords.winWordsLtI`. -/
theorem winWordsLtP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP} (B : BoardOKP p bp)
    (hk : k.storeDepRts = true) (hL : WinWords.StartDevLtB bp.b = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧ Eg.devOf = bp.b.devOf ∧
      ∀ (i : Nat) (S : AllocLabel → Prop) (ρ : Nat → Nat) (d l : Idx) (al : Nat) (wr : Bool) (mw : Wd) (ws : List Word),
        (OpqR ρ (Cut Eg i S) (.winD d l al wr mw) ws ∨ OpqR ρ (Cut Eg i S) (.swin d l al wr mw) ws) →
        ∃ x, ws.map (·.val) = [.num x] ∧ (ev ρ l = 0 ∨ x + ev ρ l < 2 ^ 64) :=
  WinWords.winWordsLt_of_init (oblX_boardP B) hk (initShape_startDP B) hL hr

/-- **(Win) Event form, at a window start.** As `WinWords.winRead_ltI`. -/
theorem winRead_ltP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP} (B : BoardOKP p bp)
    (hk : k.storeDepRts = true) (hL : WinWords.StartDevLtB bp.b = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At}
    {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (Aw = 0 ∨ bw + Aw < 2 ^ 64) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → bw + o + Wd.bits w / 8 < 2 ^ 64 := by
  obtain ⟨l, bw, Aw, ow, hw, hd, -⟩ := winRead_own_deviceP (Init := Init) B hk hr hth hterm hev
  have hlt := WinWords.win_lt hL hd
  refine ⟨bw, Aw, ow, hw, hlt, fun o _ hok => ?_⟩
  have hok' := hok
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hlt with h0 | h1
  · subst h0; rw [WinWords.winOk_zero] at hok; exact absurd hok (by decide)
  · omega

/-- **(G′) Window reads are naturally aligned, at a window start.** As `WinAlign.winRead_aligned`. -/
theorem winRead_alignedP {p : Prog} {k : Promises.Knobs} {arch : Arch} {bp : BoardP} (B : BoardOKP p bp)
    (hA : WinAlign.StartWinAl p bp.b) (hR : WinAlign.StartRegOut p bp.b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ b0 A ow, ws.map (·.val) = [.num b0, .num A, ow] ∧ ∀ o, ow = .num o → winOk w A o = true →
      Wd.bits w / 8 ∣ b0 + o ∧ ∃ m f, WinAlign.startWal p bp.b (b0 + o) m f ∧ Wd.bits w ≤ m :=
  WinAlign.winAl_of_od (walRunP (Init := .zero) B hA hR hk hr) hth hterm hev

/-- **(G′) Indexed register accesses in a fixed start window are naturally aligned, at a window start.**
As `WinAlign.mmioD_aligned`. -/
theorem mmioD_alignedP {p : Prog} {k : Promises.Knobs} {arch : Arch} {bp : BoardP} (B : BoardOKP p bp)
    (hA : WinAlign.StartWinAl p bp.b) (hR : WinAlign.StartRegOut p bp.b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c) {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc}
    {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRD d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWD d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧
      ((∃ m, WinAlign.startWal p bp.b r m true) → Wd.bits w / 8 ∣ r ∧
        ∃ m f, WinAlign.startWal p bp.b r m f ∧ Wd.bits w ≤ m) :=
  WinAlign.regAl_of_od (walRunP (Init := .zero) B hA hR hk hr) hth hterm hev

/-- **(G′) The configuration-window corollary, window reads, at a window start.** As `WinAlign.winRead_cfg`. -/
theorem winRead_cfgP {p : Prog} {k : Promises.Knobs} {arch : Arch} {bp : BoardP} (B : BoardOKP p bp)
    (hA : WinAlign.StartWinAl p bp.b) (hR : WinAlign.StartRegOut p bp.b) (hD : WinAlign.StartWinDisj p bp.b)
    (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ b0 A ow, ws.map (·.val) = [.num b0, .num A, ow] ∧ ∀ o, ow = .num o → winOk w A o = true →
      WinAlign.startWal p bp.b (b0 + o) 32 true →
      (b0 + o) / 4 = (b0 + o + Wd.bits w / 8 - 1) / 4 ∨
        ∃ m, WinAlign.startWal p bp.b (b0 + o) m false ∧ Wd.bits w ≤ m := by
  obtain ⟨b0, A, ow, hw, h⟩ := winRead_alignedP B hA hR hk hr hth hterm hev
  refine ⟨b0, A, ow, hw, fun o ho hok hc => ?_⟩
  obtain ⟨hd, m, f, hm, hle⟩ := h o ho hok
  cases f with
  | true => exact .inl (WinAlign.no_cross4 (WinAlign.startWal_fixed_eq hD hm hc ▸ hle) hd)
  | false => exact .inr ⟨m, hm, hle⟩

/-- **(G′) The configuration-window corollary, indexed register accesses, at a window start.** As
`WinAlign.mmioD_cfg`. -/
theorem mmioD_cfgP {p : Prog} {k : Promises.Knobs} {arch : Arch} {bp : BoardP} (B : BoardOKP p bp)
    (hA : WinAlign.StartWinAl p bp.b) (hR : WinAlign.StartRegOut p bp.b) (hD : WinAlign.StartWinDisj p bp.b)
    (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c) {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc}
    {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRD d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWD d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧
      (WinAlign.startWal p bp.b r 32 true → r / 4 = (r + Wd.bits w / 8 - 1) / 4 ∨
        ∃ m, WinAlign.startWal p bp.b r m false ∧ Wd.bits w ≤ m) := by
  obtain ⟨l, r, rest, hw, h⟩ := mmioD_alignedP B hA hR hk hr hth hterm hev
  refine ⟨l, r, rest, hw, fun hc => ?_⟩
  obtain ⟨hd, m, f, hm, hle⟩ := h ⟨32, hc⟩
  cases f with
  | true => exact .inl (WinAlign.no_cross4 (WinAlign.startWal_fixed_eq hD hm hc ▸ hle) hd)
  | false => exact .inr ⟨m, hm, hle⟩

/-- **(G′) Shared window reads are naturally aligned, at a window start.** As `WinAlign.winReadS_aligned`. -/
theorem winReadS_alignedP {p : Prog} {k : Promises.Knobs} {arch : Arch} {bp : BoardP} (B : BoardOKP p bp)
    (hA : WinAlign.StartWinAl p bp.b) (hR : WinAlign.StartRegOut p bp.b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ b0 A ow, ws.map (·.val) = [.num b0, .num A, ow] ∧ ∀ o, ow = .num o → winOk w A o = true →
      Wd.bits w / 8 ∣ b0 + o ∧ ∃ m f, WinAlign.startWal p bp.b (b0 + o) m f ∧ Wd.bits w ≤ m :=
  WinAlign.winAlS_of_od (walRunP (Init := .zero) B hA hR hk hr) hth hterm hev

/-- **(G′) Shared register accesses in a fixed start window are naturally aligned, at a window start.** As
`WinAlign.mmioS_aligned`. -/
theorem mmioS_alignedP {p : Prog} {k : Promises.Knobs} {arch : Arch} {bp : BoardP} (B : BoardOKP p bp)
    (hA : WinAlign.StartWinAl p bp.b) (hR : WinAlign.StartRegOut p bp.b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c) {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc}
    {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ r rest, ws.map (·.val) = .num r :: rest ∧
      ((∃ m, WinAlign.startWal p bp.b r m true) → Wd.bits w / 8 ∣ r ∧
        ∃ m f, WinAlign.startWal p bp.b r m f ∧ Wd.bits w ≤ m) :=
  WinAlign.sregAl_of_od (walRunP (Init := .zero) B hA hR hk hr) hth hterm hev

end TermStartP

/-! ## Self-tests (type level; no program is started here: the witness is `WinStartBoard`) -/
#guard TermStartP.pkgArgOK 1 (.prod .unit (TermStartP.pkgTy 1))
#guard TermStartP.pkgArgOK 0 (.prod .unit .unit)
-- a window in the non-PCI part is refused
#guard !TermStartP.pkgArgOK 1
  (.prod (.opq (.winD (.lit 0) (.lit 16) 3 true .w64)) (TermStartP.pkgTy 1))
-- a near-miss package part (one piece short) is refused
#guard !TermStartP.pkgArgOK 1 (.prod .unit (TermStartP.prodN TermStartP.fnPkgTy 2))
#guard !TermStartP.pkgArgOK 1 (.prod .unit (.iex (.prod (.opq (.dev (.var 0)))
  (.prod (TermStartP.prodN TermStartP.pieceTy 17) TermStartP.cfgTy))))
-- an argument that is not a pair is refused
#guard !TermStartP.pkgArgOK 1 (TermStartP.pkgTy 1)

#print axioms TermStartP.pkgArgOK_iff
#print axioms TermStartP.walRunP
#print axioms TermStartP.oblX_boardP
#print axioms TermStartP.initShape_startDP
#print axioms TermStartP.winRead_own_deviceP
#print axioms TermStartP.winRead_alignedP
#print axioms TermStartP.mmioD_alignedP
#print axioms TermStartP.winRead_cfgP
#print axioms TermStartP.mmioD_cfgP
#print axioms TermStartP.winReadS_alignedP
#print axioms TermStartP.mmioS_alignedP
#print axioms TermStartP.winWordsLtP
#print axioms TermStartP.winRead_ltP
