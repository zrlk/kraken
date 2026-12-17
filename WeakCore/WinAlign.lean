import WeakCore.WinWords
/-! # WinAlign: window accesses are naturally aligned (G′)

The start-window ghost `TEnv.wal` (`GEnv.wal`) is DEFINED from the start: `startWal p b`, the windows that are opaque
leaves of the start value `b.args : b.argTy` (`StartLeafAt`). A leaf is found by following the value relation `VRR`
(pairs, packages, refinements, sums, type packages, recursive and universal types), with every package witness one
under which the sub-value is a value. A window leaf's extent is FIXED when its words fix it: a literal length, or a
window paired with its length word `WinD[d,l] × Int[l]`; otherwise (a lone `∃`-length window) its extent is any
admissible one.

Hypotheses (start conditions, not checked): `StartWinAl p b`, every start window's base is a multiple of `2^al`
(T-W3); `StartRegOut p b`, no register named by a start `Reg`/`Blk`/`SReg` handle lies in a start window of fixed
extent (implied by T-W2). -/
namespace WinAlign
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermSpawn TermExtStep TermSpawnStep TermStartD TermStartDI DevOwn
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- A window handle whose length index is closed (a literal length). -/
def LitLen : Opq → Prop
  | .winD _ l _ _ _ => ∃ n, l.closed = some n
  | .swin _ l _ _ _ => ∃ n, l.closed = some n
  | _ => False

/-- A pair `WinD[d,l] × Int[l]` (or `SWin[d,l] × Int[l]`): the length word fixes the window's extent. -/
def PairLen (a b : Ty) : Prop :=
  ∃ d l al wr mw, (a = .opq (.winD d l al wr mw) ∨ a = .opq (.swin d l al wr mw)) ∧ b = .intS l

/-- **The leaves of a value.** `LeafOf ρ η t rt ws R ρ' o ws' f`: the handle `o` with words `ws'`, at valuation `ρ'`,
is an opaque leaf of the value `ws : t` (`VRR ρ η t rt ws R`). Package witnesses are ones under which the sub-value is
a value. `f = true` only for a window leaf of fixed extent (`LitLen`, or the first half of a `PairLen` pair). -/
def LeafOf : (Nat → Nat) → TEnv → Ty → Shp → List Word → Res → (Nat → Nat) → Opq → List Word → Bool → Prop
  | ρ, _, .opq o, _, ws, _, ρ', o', ws', f => ρ' = ρ ∧ o' = o ∧ ws' = ws ∧ (f = true → LitLen o)
  | ρ, η, .refine t _, rt, ws, R, ρ', o', ws', f => LeafOf ρ η t rt ws R ρ' o' ws' f
  | ρ, η, .iex b, rt, ws, R, ρ', o', ws', f => ∃ n rb w, rt = .iex n rb ∧ VRR (vcons w ρ) η b rb ws R ∧
      LeafOf (vcons w ρ) η b rb ws R ρ' o' ws' f
  | ρ, η, .prod a b, rt, ws, R, ρ', o', ws', f => ∃ ra rb Ra Rb n, rt = .prod ra rb ∧ R = Ra + Rb ∧
      ra.wc = some n ∧ n ≤ ws.length ∧ VRR ρ η a ra (ws.take n) Ra ∧ VRR ρ η b rb (ws.drop n) Rb ∧
      (LeafOf ρ η a ra (ws.take n) Ra ρ' o' ws' f ∨
        (PairLen a b ∧ f = true ∧ LeafOf ρ η a ra (ws.take n) Ra ρ' o' ws' false) ∨
        LeafOf ρ η b rb (ws.drop n) Rb ρ' o' ws' f)
  | ρ, η, .sum a b, rt, ws, R, ρ', o', ws', f => ∃ n Ra Rb j p, rt = .sum n (.sum Ra Rb) ∧
      decodeArm (Ty.sum Ra Rb).tier (armsOf (.sum Ra Rb)) ws = some (j, p) ∧
      ((j < (armsOf Ra).length ∧ ∃ q, ofArm Ra j p = some q ∧ VRR ρ η a (shp Ra) q R ∧
          LeafOf ρ η a (shp Ra) q R ρ' o' ws' f) ∨
        ((armsOf Ra).length ≤ j ∧ ∃ q, ofArm Rb (j - (armsOf Ra).length) p = some q ∧ VRR ρ η b (shp Rb) q R ∧
          LeafOf ρ η b (shp Rb) q R ρ' o' ws' f))
  | ρ, η, .tex κ b, rt, ws, R, ρ', o', ws', f => ∃ n rb s, rt = .tex n rb ∧ Clo s ∧ WitOK κ s ∧
      VRR ρ (η.push0 s) b rb ws R ∧ LeafOf ρ (η.push0 s) b rb ws R ρ' o' ws' f
  | ρ, η, .mu b, rt, ws, R, ρ', o', ws', f => LeafOf ρ (η.push0 (cl ρ η.wit 0 0 (.mu b))) b rt ws R ρ' o' ws' f
  | ρ, η, .iall b, rt, ws, R, ρ', o', ws', f => ∃ n, LeafOf (vcons n ρ) η b rt ws R ρ' o' ws' f
  | _, _, _, _, _, _, _, _, _, _ => False

/-- **The transport**: a value at an environment with no boxes is a value at the same environment with any start-window
ghost, provided every leaf's handle relation transports. -/
theorem VRR_walSet (W : Option (Nat → Nat → Bool → Prop)) (t : Ty) : ∀ (ρ : Nat → Nat) (η : TEnv) (rt : Shp)
    (ws : List Word) (R : Res), (∀ l, η.box l = none) → VRR ρ η t rt ws R →
    (∀ ρ' o ws' f, LeafOf ρ η t rt ws R ρ' o ws' f → OpqR ρ' η o ws' → OpqR ρ' { η with wal := W } o ws') →
    VRR ρ { η with wal := W } t rt ws R := by
  induction t <;> intro ρ η rt ws R hb h hL
  case opq o =>
    simp only [VRR, VR] at h ⊢
    exact ⟨hL ρ o ws false ⟨rfl, rfl, rfl, nofun⟩ h.1, h.2⟩
  case refine t ψ ih =>
    simp only [VRR] at h ⊢
    exact ⟨ih ρ η rt ws R hb h.1 (fun ρ' o ws' f hl => hL ρ' o ws' f hl), h.2⟩
  case iex b ih =>
    simp only [VRR] at h ⊢
    obtain ⟨n, rb, w, e, h1⟩ := h
    exact ⟨n, rb, w, e, ih (vcons w ρ) η rb ws R hb h1 (fun ρ' o ws' f hl => hL ρ' o ws' f ⟨n, rb, w, e, h1, hl⟩)⟩
  case prod a b iha ihb =>
    simp only [VRR] at h ⊢
    obtain ⟨ra, rb, e, Ra, Rb, hR, hz, hf⟩ := h
    refine ⟨ra, rb, e, Ra, Rb, hR, hz, fun n hn => ?_⟩
    obtain ⟨e1, e2, e3⟩ := hf n hn
    exact ⟨e1, iha ρ η ra _ Ra hb e2 (fun ρ' o ws' f hl => hL ρ' o ws' f ⟨ra, rb, Ra, Rb, n, e, hR, hn, e1, e2, e3, .inl hl⟩),
      ihb ρ η rb _ Rb hb e3 (fun ρ' o ws' f hl => hL ρ' o ws' f ⟨ra, rb, Ra, Rb, n, e, hR, hn, e1, e2, e3, .inr (.inr hl)⟩)⟩
  case sum a b iha ihb =>
    simp only [VRR] at h ⊢
    obtain ⟨n, Ra, Rb, e, hbx | ⟨j, p, hd, h1, h2⟩⟩ := h
    · obtain ⟨-, x, s, B, -, -, hB, -⟩ := hbx
      rw [hb] at hB; cases hB
    · refine ⟨n, Ra, Rb, e, .inr ⟨j, p, hd, fun hj => ?_, fun hj => ?_⟩⟩
      · obtain ⟨q, hq, hv⟩ := h1 hj
        exact ⟨q, hq, iha ρ η _ q R hb hv (fun ρ' o ws' f hl => hL ρ' o ws' f ⟨n, Ra, Rb, j, p, e, hd, .inl ⟨hj, q, hq, hv, hl⟩⟩)⟩
      · obtain ⟨q, hq, hv⟩ := h2 hj
        exact ⟨q, hq, ihb ρ η _ q R hb hv (fun ρ' o ws' f hl => hL ρ' o ws' f ⟨n, Ra, Rb, j, p, e, hd, .inr ⟨hj, q, hq, hv, hl⟩⟩)⟩
  case tex κ b ih =>
    simp only [VRR] at h ⊢
    obtain ⟨n, rb, s, e, hc, hw, h1⟩ := h
    refine ⟨n, rb, s, e, hc, hw, ?_⟩
    have := ih ρ (η.push0 s) rb ws R hb h1 (fun ρ' o ws' f hl hO =>
      (OpqR_env rfl rfl rfl o ws').1 (hL ρ' o ws' f ⟨n, rb, s, e, hc, hw, h1, hl⟩ ((OpqR_env rfl rfl rfl o ws').1 hO)))
    exact this
  case mu b ih =>
    simp only [VRR] at h ⊢
    have := ih ρ (η.push0 (cl ρ η.wit 0 0 (.mu b))) rt ws R hb h (fun ρ' o ws' f hl hO =>
      (OpqR_env rfl rfl rfl o ws').1 (hL ρ' o ws' f hl ((OpqR_env rfl rfl rfl o ws').1 hO)))
    exact this
  case iall b ih =>
    simp only [VRR] at h ⊢
    exact fun n => ih (vcons n ρ) η rt ws R hb (h n) (fun ρ' o ws' f hl => hL ρ' o ws' f ⟨n, hl⟩)
  all_goals (simp only [VRR] at h ⊢ <;> exact h)

/-! ## The start-window ghost, defined from the start -/

/-- Thread `i`'s start environment: the empty cut of the board's empty global environment. -/
noncomputable def η0 (p : Prog) (b : Board) (i : Nat) : TEnv :=
  Cut (TermInit.Eg0 p b.devLo b.nDev b.devOf) i TermInit.S0

/-- An opaque leaf of the start value `b.args : b.argTy`, at thread `i`'s start environment. -/
def StartLeafAt (p : Prog) (b : Board) (i : Nat) (ρ : Nat → Nat) (o : Opq) (ws : List Word) (f : Bool) : Prop :=
  LeafOf (fun _ => 0) (η0 p b i) b.argTy (shp b.argTy) b.args .zero ρ o ws f

/-- **A start window**: a window leaf (`WinD` or `SWin`) of the start value, with base word `b0`, extent `len`,
alignment `al`, max width `mw`, and `f` whether its words fix its extent. -/
def StartWin (p : Prog) (b : Board) (b0 len al : Nat) (mw : Wd) (f : Bool) : Prop :=
  ∃ i ρ d l wr ws, (StartLeafAt p b i ρ (.winD d l al wr mw) ws f ∨ StartLeafAt p b i ρ (.swin d l al wr mw) ws f) ∧
    ws.map (·.val) = [.num b0] ∧ len = ev ρ l

/-- **The start-window ghost**: byte `x` lies in a start window of max width `m` bits, whose extent is fixed by the
start words when `f = true`. -/
def startWal (p : Prog) (b : Board) (x m : Nat) (f : Bool) : Prop :=
  ∃ b0 len al mw, StartWin p b b0 len al mw f ∧ b0 ≤ x ∧ x < b0 + len ∧ m = Wd.bits mw

/-- **Start condition (T-W3)**: every start window's base is a multiple of `2^al` (or the window is empty). -/
def StartWinAl (p : Prog) (b : Board) : Prop :=
  ∀ b0 len al mw f, StartWin p b b0 len al mw f → len = 0 ∨ 2 ^ al ∣ b0

/-- A register named by a start handle: the word of a start `Reg`/`SReg` handle, or a register of a start `Blk`
handle. -/
def StartReg (p : Prog) (b : Board) (r : Nat) : Prop :=
  ∃ i ρ o ws f, StartLeafAt p b i ρ o ws f ∧
    ((∃ d w acc, (o = .regD d w acc ∨ o = .sreg d w acc) ∧ ws.map (·.val) = [.num r]) ∨
      ∃ d n w acc st tk b0 k, o = .blkD d n w acc st tk ∧ ws.map (·.val) = [.num b0] ∧ k < n ∧ r = b0 + k * st)

/-- **Start condition (implied by T-W2)**: no register named by a start handle lies in a start window whose extent
the start words fix. -/
def StartRegOut (p : Prog) (b : Board) : Prop :=
  ∀ r, StartReg p b r → ∀ m, ¬ startWal p b r m true

/-- **The start value under the ghost.** Under the two start conditions, the start value is a value at the start
environment whose ghost is `startWal p b`. -/
theorem start_wal {p : Prog} {b : Board} (hv0 : ∀ i, VRR (fun _ => 0) (η0 p b i) b.argTy (shp b.argTy) b.args .zero)
    (hA : StartWinAl p b) (hR : StartRegOut p b) (i : Nat) :
    VRR (fun _ => 0) (Cut (TermInit.Eg0 p b.devLo b.nDev b.devOf (some (startWal p b))) i TermInit.S0) b.argTy
      (shp b.argTy) b.args .zero := by
  refine VRR_walSet (some (startWal p b)) b.argTy (fun _ => 0) (η0 p b i) _ _ _ (fun _ => rfl) (hv0 i) ?_
  intro ρ o ws f hl hO
  cases o <;> simp only [OpqR] at hO ⊢
  case winD d l al wr mw =>
    obtain ⟨b0, hb0, hdev, -⟩ := hO
    refine ⟨b0, hb0, hdev, fun W hW => ?_⟩
    cases hW
    have hw : StartWin p b b0 (ev ρ l) al mw f := ⟨i, ρ, d, l, wr, ws, .inl hl, hb0, rfl⟩
    rcases Nat.eq_zero_or_pos (ev ρ l) with h0 | hpos
    · exact .inl h0
    · exact .inr ⟨(hA _ _ _ _ _ hw).resolve_left (by omega),
        fun k hk => ⟨Wd.bits mw, f, ⟨b0, ev ρ l, al, mw, hw, by omega, by omega, rfl⟩, Nat.le_refl _⟩⟩
  case swin d l al wr mw =>
    obtain ⟨b0, hb0, hdev, -⟩ := hO
    refine ⟨b0, hb0, hdev, fun W hW => ?_⟩
    cases hW
    have hw : StartWin p b b0 (ev ρ l) al mw f := ⟨i, ρ, d, l, wr, ws, .inr hl, hb0, rfl⟩
    rcases Nat.eq_zero_or_pos (ev ρ l) with h0 | hpos
    · exact .inl h0
    · exact .inr ⟨(hA _ _ _ _ _ hw).resolve_left (by omega),
        fun k hk => ⟨Wd.bits mw, f, ⟨b0, ev ρ l, al, mw, hw, by omega, by omega, rfl⟩, Nat.le_refl _⟩⟩
  case regD d w acc =>
    obtain ⟨r, hr, hdev, -⟩ := hO
    refine ⟨r, hr, hdev, fun W hW hin => ?_⟩
    cases hW
    obtain ⟨m, hm⟩ := hin
    exact absurd hm (hR r ⟨i, ρ, _, ws, f, hl, .inl ⟨d, w, acc, .inl rfl, hr⟩⟩ m)
  case sreg d w acc =>
    obtain ⟨r, hr, hdev, -⟩ := hO
    refine ⟨r, hr, hdev, fun W hW hin => ?_⟩
    cases hW
    obtain ⟨m, hm⟩ := hin
    exact absurd hm (hR r ⟨i, ρ, _, ws, f, hl, .inl ⟨d, w, acc, .inr rfl, hr⟩⟩ m)
  case blkD d n w acc st tk =>
    obtain ⟨b0, hb0, hdev, -⟩ := hO
    refine ⟨b0, hb0, hdev, fun k hk W hW hin => ?_⟩
    cases hW
    obtain ⟨m, hm⟩ := hin
    exact absurd hm (hR _ ⟨i, ρ, _, ws, f, hl, .inr ⟨d, n, w, acc, st, tk, b0, k, rfl, hb0, hk, rfl⟩⟩ m)
  all_goals exact hO

/-! ## The run invariant with the ghost -/

/-- **The ghost along every run of a device start**: the run invariant holds with a witness whose register map is the
board's and whose start-window ghost is `startWal p b`.
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem walRun {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board} (B : BoardOK p b)
    (hA : StartWinAl p b) (hR : StartRegOut p b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startD p b) c) : SysInvOD p k arch Init b.devOf c (some (startWal p b)) :=
  od_run (Init := Init) (oblX_board B) hk
    (A9SpawnFinal.startOKX_of_initOK (initOK_of (initShape_startD B) trivial))
    (od_init (initShape_startDG B (start_wal B.arg.2.1 hA hR))) hr

/-- **As `walRun`, at a `spawnI` device start.**
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem walRunI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board} (B : BoardOKI p b)
    (hA : StartWinAl p b) (hR : StartRegOut p b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startDI p b) c) : SysInvOD p k arch Init b.devOf c (some (startWal p b)) :=
  od_run (Init := Init) (oblX_boardI B) hk
    (A9SpawnFinal.startOKX_of_initOK (initOK_of (initShape_startDI B) trivial))
    (od_init (initShape_startDIG B (start_wal B.arg.2.1 hA hR))) hr

/-! ## The finals -/

/-- The window-read fact at one reachable configuration, from a `SysInvOD` witness with the ghost `W`. -/
theorem winAl_of_od {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {dv : Nat → Option Nat}
    {W : Nat → Nat → Bool → Prop} {c : Cfg} (h : SysInvOD p k arch Init dv c (some W)) {i : Nat} {th : TTh}
    {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty}
    {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ ∀ o, ow = .num o → winOk w Aw o = true →
      Wd.bits w / 8 ∣ bw + o ∧ ∃ m f, W (bw + o) m f ∧ Wd.bits w ≤ m := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -, -, -, hwl⟩ := h
  obtain ⟨S, ρ, η, cx, Rf, Rs, hCE, -, -, hT, -, hFI, -⟩ := (hN.thr i th hth).env hN.clo
  have hη : η.wal = some W := (congrArg TEnv.wal hCE).trans hwl
  have hT2 := hT.2
  rw [hterm] at hT2
  obtain ⟨c', -, hop, -, -, -⟩ := TermA4.CkW_let hT2
  cases hop with
  | extPeek _ hpk _ _ _ => simp [ExtName.isPeek] at hpk
  | ext hu hok hsub hb =>
    obtain ⟨hi1, rt1, ws1, hev1, hvr1, hl1⟩ := use_FInv hu hFI.1
    rw [hev] at hev1; cases hev1
    have hv := VR_sub hi1.1 hsub _ _ hvr1
    have hwc : (shp rt).wc ≠ none := by rw [shp_wc]; exact hl1.2.2.1
    obtain ⟨w1, w2, w3, rfl, ⟨bw, hb1, -, hal⟩, h2⟩ := WinOwn.win3_args hv hwc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb1
    simp only [ExtName.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨bw, ev ρ a, w3.val, by simp [hb1, h2], fun o _ hwo => ?_⟩
    have hwo2 := hwo
    simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwo2
    rcases hal W hη with h0 | ⟨ha, hc⟩
    · rw [h0, WinWords.winOk_zero] at hwo; exact absurd hwo (by decide)
    · have h8 : 1 ≤ Wd.bits w / 8 := by cases w <;> decide
      refine ⟨Nat.dvd_add (Nat.dvd_trans (wbytes_dvd_pow hok.2.2) ha) (Nat.dvd_of_mod_eq_zero hwo2.2), ?_⟩
      obtain ⟨m, f, hm, hle⟩ := hc o (by omega)
      exact ⟨m, f, hm, Nat.le_trans hok.2.1 hle⟩

/-- **(G′) Window reads are naturally aligned, at a device start.** Under `BoardOK p b` and the start conditions
`StartWinAl p b` (T-W3) and `StartRegOut p b` (implied by T-W2), at every configuration reachable from `startD p b`, a
thread about to run a checked window read `winReadAtD … w …` evaluates an argument `[b0, A, o]`; when the read passes
its check (`winOk w A o`, the only case with a read event, at `x = b0 + o`), `x` is a multiple of the access width in
bytes `w/8`, and `x` lies in a start window (`startWal p b x m f`) whose max width `m` is at least `w`.
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem winRead_aligned {p : Prog} {k : Promises.Knobs} {arch : Arch} {b : Board} (B : BoardOK p b)
    (hA : StartWinAl p b) (hR : StartRegOut p b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startD p b) c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ b0 A ow, ws.map (·.val) = [.num b0, .num A, ow] ∧ ∀ o, ow = .num o → winOk w A o = true →
      Wd.bits w / 8 ∣ b0 + o ∧ ∃ m f, startWal p b (b0 + o) m f ∧ Wd.bits w ≤ m :=
  winAl_of_od (walRun (Init := .zero) B hA hR hk hr) hth hterm hev

/-- The register fact at one reachable configuration, from a `SysInvOD` witness with the ghost `W`. -/
theorem regAl_of_od {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {dv : Nat → Option Nat}
    {W : Nat → Nat → Bool → Prop} {c : Cfg} (h : SysInvOD p k arch Init dv c (some W)) {i : Nat} {th : TTh}
    {x : String} {d : Idx} {w : Wd} {acc : RegAcc} {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRD d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWD d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧
      ((∃ m, W r m true) → Wd.bits w / 8 ∣ r ∧ ∃ m f, W r m f ∧ Wd.bits w ≤ m) := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -, -, -, hwl⟩ := h
  obtain ⟨S, ρ, η, cx, Rf, Rs, hCE, -, -, hT, -, hFI, -⟩ := (hN.thr i th hth).env hN.clo
  have hη : η.wal = some W := (congrArg TEnv.wal hCE).trans hwl
  have hT2 := hT.2
  rcases hterm with hterm | hterm <;> rw [hterm] at hT2 <;> obtain ⟨c', -, hop, -, -, -⟩ := TermA4.CkW_let hT2 <;>
    cases hop with
    | extPeek _ hpk _ _ _ => simp [ExtName.isPeek] at hpk
    | ext hu hok hsub hb =>
      obtain ⟨hi1, rt1, ws1, hev1, hvr1, hl1⟩ := use_FInv hu hFI.1
      rw [hev] at hev1; cases hev1
      have hv := VR_sub hi1.1 hsub _ _ hvr1
      have hwc : (shp rt).wc ≠ none := by rw [shp_wc]; exact hl1.2.2.1
      first
      | (obtain ⟨dw, ws', rfl, hdw, rb, -, hvb⟩ := vr_dev_head hv hwc
         obtain ⟨r, hr, -, hral⟩ := hvb
         exact ⟨ev ρ d, r, [], by simp only [List.map_cons, hdw]; rw [hr], hral W hη⟩)
      | (obtain ⟨dw, ws', rfl, hdw, rb, hrb, hvb⟩ := vr_dev_head hv hwc
         obtain ⟨ra2, rb2, rfl, h2⟩ := hvb
         cases hra : ra2.wc with
         | none => simp [Shp.wc, hra] at hrb
         | some k =>
           obtain ⟨-, hm, -⟩ := h2 k hra
           obtain ⟨r, hr, -, hral⟩ := hm
           obtain ⟨w2, rest, rfl, hw2⟩ := head_of_take hr
           exact ⟨ev ρ d, r, rest.map (·.val), by simp [hdw, hw2], hral W hη⟩)

/-- **(G′) Indexed register accesses in a fixed start window are naturally aligned, at a device start.** As
`winRead_aligned`, for a thread about to run an indexed register access `mmioRD`/`mmioWD … w …`: its argument is a
device word and a register word `r`; if `r` lies in a start window whose extent the start words fix, `r` is a multiple
of `w/8` and lies in a start window whose max width is at least `w`. A register access at a byte that lies only in a
lone `∃`-length window gets no claim.
**After `noWinArg`:** the alignment part is vacuous (no start window exists); the word-shape part stands. See
`TermStartP` for the window-start form. -/
theorem mmioD_aligned {p : Prog} {k : Promises.Knobs} {arch : Arch} {b : Board} (B : BoardOK p b)
    (hA : StartWinAl p b) (hR : StartRegOut p b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startD p b) c) {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc}
    {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRD d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWD d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧
      ((∃ m, startWal p b r m true) → Wd.bits w / 8 ∣ r ∧ ∃ m f, startWal p b r m f ∧ Wd.bits w ≤ m) :=
  regAl_of_od (walRun (Init := .zero) B hA hR hk hr) hth hterm hev

/-! ## The configuration-window corollary, under the windows part of T-W2 -/

/-- **Start condition (implied by T-W2)**: the start windows of fixed extent are pairwise disjoint (two leaves that
are the same window are allowed). -/
def StartWinDisj (p : Prog) (b : Board) : Prop :=
  ∀ b1 A1 al1 mw1 b2 A2 al2 mw2, StartWin p b b1 A1 al1 mw1 true → StartWin p b b2 A2 al2 mw2 true →
    A1 = 0 ∨ A2 = 0 ∨ b1 + A1 ≤ b2 ∨ b2 + A2 ≤ b1 ∨ (b1 = b2 ∧ A1 = A2 ∧ mw1 = mw2)

theorem startWal_fixed_eq {p : Prog} {b : Board} (hD : StartWinDisj p b) {x m1 m2 : Nat}
    (h1 : startWal p b x m1 true) (h2 : startWal p b x m2 true) : m1 = m2 := by
  obtain ⟨b1, A1, al1, mw1, hw1, l1, u1, rfl⟩ := h1
  obtain ⟨b2, A2, al2, mw2, hw2, l2, u2, rfl⟩ := h2
  rcases hD _ _ _ _ _ _ _ _ hw1 hw2 with h | h | h | h | ⟨-, -, h⟩
  · omega
  · omega
  · omega
  · omega
  · rw [h]

/-- An access of width at most 32 bits at a multiple of its width in bytes stays in one 4-byte word. -/
theorem no_cross4 {w : Wd} {x : Nat} (hw : Wd.bits w ≤ 32) (hd : Wd.bits w / 8 ∣ x) :
    x / 4 = (x + Wd.bits w / 8 - 1) / 4 := by
  obtain ⟨q, rfl⟩ := hd
  cases w <;> simp only [Wd.bits] at hw ⊢ <;> omega

/-- **(G′) The configuration-window corollary, window reads.** As `winRead_aligned`, and under `StartWinDisj p b`
(the fixed-extent start windows are pairwise disjoint, implied by T-W2): if the read's address `x` lies in a start
window of fixed extent whose max width is 32 bits (the configuration window), the read does not cross a 4-byte
boundary, or `x` also lies in a lone `∃`-length start window (at some admissible extent) whose max width is at least the
access width.
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem winRead_cfg {p : Prog} {k : Promises.Knobs} {arch : Arch} {b : Board} (B : BoardOK p b)
    (hA : StartWinAl p b) (hR : StartRegOut p b) (hD : StartWinDisj p b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startD p b) c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ b0 A ow, ws.map (·.val) = [.num b0, .num A, ow] ∧ ∀ o, ow = .num o → winOk w A o = true →
      startWal p b (b0 + o) 32 true →
      (b0 + o) / 4 = (b0 + o + Wd.bits w / 8 - 1) / 4 ∨ ∃ m, startWal p b (b0 + o) m false ∧ Wd.bits w ≤ m := by
  obtain ⟨b0, A, ow, hw, h⟩ := winRead_aligned B hA hR hk hr hth hterm hev
  refine ⟨b0, A, ow, hw, fun o ho hok hc => ?_⟩
  obtain ⟨hd, m, f, hm, hle⟩ := h o ho hok
  cases f with
  | true => exact .inl (no_cross4 (startWal_fixed_eq hD hm hc ▸ hle) hd)
  | false => exact .inr ⟨m, hm, hle⟩

/-- **(G′) The configuration-window corollary, indexed register accesses.** As `mmioD_aligned`, under
`StartWinDisj p b`: an indexed register access at a register `r` in a start window of fixed extent whose max width is
32 bits does not cross a 4-byte boundary, or `r` also lies in a lone `∃`-length start window whose max width is at
least the access width.
**After `noWinArg`:** the alignment part is vacuous (no start window exists); the word-shape part stands. See
`TermStartP` for the window-start form. -/
theorem mmioD_cfg {p : Prog} {k : Promises.Knobs} {arch : Arch} {b : Board} (B : BoardOK p b)
    (hA : StartWinAl p b) (hR : StartRegOut p b) (hD : StartWinDisj p b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startD p b) c) {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc}
    {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRD d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWD d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧
      (startWal p b r 32 true → r / 4 = (r + Wd.bits w / 8 - 1) / 4 ∨ ∃ m, startWal p b r m false ∧ Wd.bits w ≤ m) := by
  obtain ⟨l, r, rest, hw, h⟩ := mmioD_aligned B hA hR hk hr hth hterm hev
  refine ⟨l, r, rest, hw, fun hc => ?_⟩
  obtain ⟨hd, m, f, hm, hle⟩ := h ⟨32, hc⟩
  cases f with
  | true => exact .inl (no_cross4 (startWal_fixed_eq hD hm hc ▸ hle) hd)
  | false => exact .inr ⟨m, hm, hle⟩

/-! ## Shared handles: `winReadS` on an `SWin`, `mmioRS`/`mmioWS` on an `SReg` -/

/-- A shared window read's argument `(SWin[d,a] × Int[a]) × U64`: three words, the first the window, the second its
length. -/
theorem swin3_args {ρ : Nat → Nat} {η : TEnv} {d a : Idx} {al : Nat} {wr : Bool} {mw : Wd} {sh : Shp}
    {ws : List Word} (h : VR ρ η (.prod (.prod (.opq (.swin d a al wr mw)) (.intS a)) (.fix false .w64)) sh ws)
    (hwc : sh.wc ≠ none) :
    ∃ w1 w2 w3, ws = [w1, w2, w3] ∧ OpqR ρ η (.swin d a al wr mw) [w1] ∧ w2.val = .num (ev ρ a) := by
  obtain ⟨ra, rb, rfl, h⟩ := h
  cases hra : ra.wc with
  | none => simp [Shp.wc, hra] at hwc
  | some k =>
    obtain ⟨-, h1, h3⟩ := h k hra
    obtain ⟨ra1, ra2, rfl, h1⟩ := h1
    cases hr1 : ra1.wc with
    | none => simp [Shp.wc, hr1] at hra
    | some k1 =>
      obtain ⟨-, h11, h12⟩ := h1 k1 hr1
      obtain ⟨v, hv, -⟩ := OpqR_single h11
      rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, ws⟩⟩⟩⟩ <;>
        rcases k with _ | _ | _ | _ | k <;> rcases k1 with _ | _ | _ | k1 <;>
        (try simp [VR] at hv h12 h3) <;>
        (try exact ⟨w1, w2, w3, rfl, by simpa [VR] using h11, by simpa [VR] using h12⟩)

/-- The shared window-read fact at one reachable configuration, from a `SysInvOD` witness with the ghost `W`. -/
theorem winAlS_of_od {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {dv : Nat → Option Nat}
    {W : Nat → Nat → Bool → Prop} {c : Cfg} (h : SysInvOD p k arch Init dv c (some W)) {i : Nat} {th : TTh}
    {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty}
    {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ ∀ o, ow = .num o → winOk w Aw o = true →
      Wd.bits w / 8 ∣ bw + o ∧ ∃ m f, W (bw + o) m f ∧ Wd.bits w ≤ m := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -, -, -, hwl⟩ := h
  obtain ⟨S, ρ, η, cx, Rf, Rs, hCE, -, -, hT, -, hFI, -⟩ := (hN.thr i th hth).env hN.clo
  have hη : η.wal = some W := (congrArg TEnv.wal hCE).trans hwl
  have hT2 := hT.2
  rw [hterm] at hT2
  obtain ⟨c', -, hop, -, -, -⟩ := TermA4.CkW_let hT2
  cases hop with
  | extPeek _ hpk _ _ _ => simp [ExtName.isPeek] at hpk
  | ext hu hok hsub hb =>
    obtain ⟨hi1, rt1, ws1, hev1, hvr1, hl1⟩ := use_FInv hu hFI.1
    rw [hev] at hev1; cases hev1
    have hv := VR_sub hi1.1 hsub _ _ hvr1
    have hwc : (shp rt).wc ≠ none := by rw [shp_wc]; exact hl1.2.2.1
    obtain ⟨w1, w2, w3, rfl, ⟨bw, hb1, -, hal⟩, h2⟩ := swin3_args hv hwc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb1
    simp only [ExtName.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨bw, ev ρ a, w3.val, by simp [hb1, h2], fun o _ hwo => ?_⟩
    have hwo2 := hwo
    simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwo2
    rcases hal W hη with h0 | ⟨ha, hc⟩
    · rw [h0, WinWords.winOk_zero] at hwo; exact absurd hwo (by decide)
    · have h8 : 1 ≤ Wd.bits w / 8 := by cases w <;> decide
      refine ⟨Nat.dvd_add (Nat.dvd_trans (wbytes_dvd_pow hok.2.2) ha) (Nat.dvd_of_mod_eq_zero hwo2.2), ?_⟩
      obtain ⟨m, f, hm, hle⟩ := hc o (by omega)
      exact ⟨m, f, hm, Nat.le_trans hok.2.1 hle⟩

/-- **(G′) Shared window reads are naturally aligned, at a device start.** As `winRead_aligned`, for `winReadS`.
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem winReadS_aligned {p : Prog} {k : Promises.Knobs} {arch : Arch} {b : Board} (B : BoardOK p b)
    (hA : StartWinAl p b) (hR : StartRegOut p b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startD p b) c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ b0 A ow, ws.map (·.val) = [.num b0, .num A, ow] ∧ ∀ o, ow = .num o → winOk w A o = true →
      Wd.bits w / 8 ∣ b0 + o ∧ ∃ m f, startWal p b (b0 + o) m f ∧ Wd.bits w ≤ m :=
  winAlS_of_od (walRun (Init := .zero) B hA hR hk hr) hth hterm hev

/-- The shared-register fact at one reachable configuration, from a `SysInvOD` witness with the ghost `W`. -/
theorem sregAl_of_od {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {dv : Nat → Option Nat}
    {W : Nat → Nat → Bool → Prop} {c : Cfg} (h : SysInvOD p k arch Init dv c (some W)) {i : Nat} {th : TTh}
    {x : String} {d : Idx} {w : Wd} {acc : RegAcc} {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ r rest, ws.map (·.val) = .num r :: rest ∧
      ((∃ m, W r m true) → Wd.bits w / 8 ∣ r ∧ ∃ m f, W r m f ∧ Wd.bits w ≤ m) := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -, -, -, hwl⟩ := h
  obtain ⟨S, ρ, η, cx, Rf, Rs, hCE, -, -, hT, -, hFI, -⟩ := (hN.thr i th hth).env hN.clo
  have hη : η.wal = some W := (congrArg TEnv.wal hCE).trans hwl
  have hT2 := hT.2
  rcases hterm with hterm | hterm <;> rw [hterm] at hT2 <;> obtain ⟨c', -, hop, -, -, -⟩ := TermA4.CkW_let hT2 <;>
    cases hop with
    | extPeek _ hpk _ _ _ => simp [ExtName.isPeek] at hpk
    | ext hu hok hsub hb =>
      obtain ⟨hi1, rt1, ws1, hev1, hvr1, hl1⟩ := use_FInv hu hFI.1
      rw [hev] at hev1; cases hev1
      have hv := VR_sub hi1.1 hsub _ _ hvr1
      have hwc : (shp rt).wc ≠ none := by rw [shp_wc]; exact hl1.2.2.1
      first
      | (obtain ⟨r, hr, -, hral⟩ := hv
         rcases ws with _ | ⟨w1, _ | ⟨w2, ws⟩⟩ <;> simp at hr
         exact ⟨r, [], by simp [hr], hral W hη⟩)
      | (obtain ⟨ra2, rb2, hsp, h2⟩ := hv
         rw [hsp] at hwc
         have hra : ra2.wc ≠ none := by intro h0; apply hwc; simp [Shp.wc, h0]
         obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hra
         obtain ⟨-, hm, -⟩ := h2 k hk
         obtain ⟨r, hr, -, hral⟩ := hm
         obtain ⟨w2, rest, rfl, hw2⟩ := head_of_take hr
         exact ⟨r, rest.map (·.val), by simp [hw2], hral W hη⟩)

/-- **(G′) Shared register accesses in a fixed start window are naturally aligned, at a device start.** As
`mmioD_aligned`, for `mmioRS`/`mmioWS` on a shared register handle (argument: the register word first).
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem mmioS_aligned {p : Prog} {k : Promises.Knobs} {arch : Arch} {b : Board} (B : BoardOK p b)
    (hA : StartWinAl p b) (hR : StartRegOut p b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startD p b) c) {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc}
    {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ r rest, ws.map (·.val) = .num r :: rest ∧
      ((∃ m, startWal p b r m true) → Wd.bits w / 8 ∣ r ∧ ∃ m f, startWal p b r m f ∧ Wd.bits w ≤ m) :=
  sregAl_of_od (walRun (Init := .zero) B hA hR hk hr) hth hterm hev

end WinAlign

#print axioms WinAlign.VRR_walSet
#print axioms WinAlign.start_wal
#print axioms WinAlign.walRun
#print axioms WinAlign.walRunI
#print axioms WinAlign.winRead_aligned
#print axioms WinAlign.mmioD_aligned
#print axioms WinAlign.winRead_cfg
#print axioms WinAlign.mmioD_cfg
#print axioms WinAlign.winReadS_aligned
#print axioms WinAlign.mmioS_aligned
