import WeakCore.DevOwn
/-! # WinOwn: every checked window read lies in one device's registers (exclusive windows)

The window sibling of `DevOwn.mmioD_own_device`. A window read `winReadAtD` has argument words `[b, A, o]` and no
device word, so the device is named through the window's base word: every byte `b + k` with `k < A` is a register
that the start's map gives to ONE device label `l` (`OpqR`'s `winD` arm), and the read event at `b + o` (emitted only
when `winOk w A o`, so `o + w/8 ≤ A`) touches only bytes of that range. No disjointness hypothesis: `l` is unique
because the map is a function. -/
namespace WinOwn
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermSpawn TermExtStep TermSpawnStep TermStartD TermStartDI DevOwn
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- A window read's argument `(WinD[d,a] × Int[a]) × U64`: three words, the first the window, the second its length. -/
theorem win3_args {ρ : Nat → Nat} {η : TEnv} {d a : Idx} {al : Nat} {wr : Bool} {mw : Wd} {sh : Shp}
    {ws : List Word} (h : VR ρ η (.prod (.prod (.opq (.winD d a al wr mw)) (.intS a)) (.fix false .w64)) sh ws)
    (hwc : sh.wc ≠ none) :
    ∃ w1 w2 w3, ws = [w1, w2, w3] ∧ OpqR ρ η (.winD d a al wr mw) [w1] ∧ w2.val = .num (ev ρ a) := by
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

/-- The window-read fact at one reachable configuration, from any `SysInvOD dv` witness. -/
theorem winOwn_of_od {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {dv : Nat → Option Nat} {c : Cfg}
    (h : SysInvOD p k arch Init dv c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ ∀ j < Aw, dv (bw + j) = some l := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -, -, hd, -⟩ := h
  obtain ⟨S, ρ, η, cx, Rf, Rs, hCE, -, -, hT, -, hFI, -⟩ := (hN.thr i th hth).env hN.clo
  have hη : η.devOf = dv := (congrArg TEnv.devOf hCE).trans hd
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
    obtain ⟨w1, w2, w3, rfl, ⟨bw, hb1, hdm, -⟩, h2⟩ := win3_args hv hwc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb1
    exact ⟨ev ρ d, bw, ev ρ a, w3.val, by simp [hb1, h2], fun j hj => hη ▸ hdm j hj⟩

/-- The event form: a checked read that passes `winOk` touches only bytes of the window's device. -/
theorem win_event_bytes {dv : Nat → Option Nat} {l bw Aw o : Nat} {w : Wd} (hr : ∀ j < Aw, dv (bw + j) = some l)
    (hok : winOk w Aw o = true) : ∀ j < Wd.bits w / 8, dv (bw + o + j) = some l := by
  intro j hj
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [Nat.add_assoc]; exact hr _ (by omega)

/-- **(Win) Window reads stay in one device, at any initial-shape start.** Let `c0` be a start of the initial shape
`TermInit.InitShapeD p c0 dv` meeting the obligations `O`. At every configuration reachable from `c0`, a thread about to
run a checked window read `winReadAtD` evaluates an argument `[b, A, o]` such that every byte `b + j` with `j < A` is a
register that `dv` gives to one device label `l`; and if the read passes its check (`winOk w A o`, the only case in
which it emits a read event, at address `b + o`), every byte `b + o + j` with `j < w/8` is a register that `dv` gives
to `l`. That `dv` is true of the hardware is a platform obligation of the start, not checked. -/
theorem winRead_own_device_of_init {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg}
    {dv : Nat → Option Nat}
    (O : ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (hs : TermInit.InitShapeD p c0 dv) {c : Cfg} (hr : StepsE p k arch c0 c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr}
    {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, dv (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8, dv (bw + o + j) = some l := by
  obtain ⟨l, bw, Aw, ow, hw, hd⟩ :=
    winOwn_of_od (od_run (Init := Init) O hk (A9SpawnFinal.startOKX_of_initOK (initOK_of hs trivial)) (od_init hs) hr)
      hth hterm hev
  exact ⟨l, bw, Aw, ow, hw, hd, fun o _ hok => win_event_bytes hd hok⟩

/-- **(Win) Window reads stay in one device, at a device start.** At every configuration reachable from `startD p b`,
a thread about to run a checked window read `winReadAtD` evaluates an argument `[b0, A, o]` such that every byte
`b0 + j` with `j < A` is a register that the board assigns to one device label `l` (`b.devOf (b0 + j) = some l`); and if
the read passes its check (`winOk w A o`, the only case in which it emits a read event, at address `b0 + o`), every byte
`b0 + o + j` with `j < w/8` is a register that the board assigns to `l`. No disjointness of the board's windows is
assumed. That the board's map is true of the hardware is a platform obligation of the start, not checked.
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem winRead_own_device {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board} (B : BoardOK p b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startD p b) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr}
    {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, b.devOf (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8, b.devOf (bw + o + j) = some l :=
  winRead_own_device_of_init (Init := Init) (oblX_board B) hk (initShape_startD B) hr hth hterm hev

/-- **(Win) Window reads stay in one device, at a `spawnI` device start.** As `winRead_own_device`, from
`startDI p b` under `BoardOKI`.
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem winRead_own_deviceI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOKI p b) (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDI p b) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr}
    {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, b.devOf (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8, b.devOf (bw + o + j) = some l :=
  winRead_own_device_of_init (Init := Init) (oblX_boardI B) hk (initShape_startDI B) hr hth hterm hev

end WinOwn
#print axioms WinOwn.winRead_own_device_of_init
#print axioms WinOwn.winRead_own_device
#print axioms WinOwn.winRead_own_deviceI
