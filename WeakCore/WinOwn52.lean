import WeakCore.TermStartP
import WeakCore.WinLeaf
/-! # WinOwn52 — (Win) every byte a window read touches lies in a start window of its device



Structure:
- One word-level helper, `own52_of_words`, serves both the exclusive (`winReadAtD`) and shared (`winReadS`) reads.
- One start-level helper, `own52_start`, turns the ghost into a start window of the same device.
- Each read kind then needs only its extraction (`own52_of_od`, `own52S_of_od`) and its P-form.

New module: it edits no def.

Per-byte: every byte a passing window read touches lies inside a start window, and that
window and the byte are assigned to the same device. No handle tie; no checked disjointness.

Assumptions of the P-forms:
- `BoardOKP`;
- `storeDepRts`;
- `StartWinAl` (T-W3);
- `StartRegOut` (implied by T-W2).

These are agreed trust texts, so no new trust is introduced. There is no I-form: it would be vacuous after
`noWinArg`.
-/
namespace WinOwn52
open CoreLang CoreTerm CoreTyping TermRun TermSound TermMem TermStep TermCut TermSys TermMain TermExtStep
  TermStartD TermStartDI TermStartP DevOwn WinAlign
open WeakMem (Arch)

/-- **The word-level step.** A window value's handle facts give, for every byte that a passing read touches, the
device `l` and the ghost. The facts are the devOf range `hdm` and the `WinAl` clause `hal` at ghost `W`; `.winD` and
`.swin` have the same facts (TermSound :1613/:1615). -/
theorem own52_of_words {dv : Nat → Option Nat} {W : Nat → Nat → Bool → Prop} {l bw A o al : Nat} {mw w : Wd}
    (hdm : ∀ k < A, dv (bw + k) = some l)
    (hal : A = 0 ∨ (2 ^ al ∣ bw ∧ ∀ k < A, ∃ m f, W (bw + k) m f ∧ Wd.bits mw ≤ m))
    (hwm : Wd.bits w ≤ Wd.bits mw) (hwo : winOk w A o = true) :
    ∀ j < Wd.bits w / 8, dv (bw + o + j) = some l ∧ ∃ m f, W (bw + o + j) m f ∧ Wd.bits w ≤ m := by
  intro j hj
  have hwo2 := hwo
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwo2
  have hlt : o + j < A := by omega
  refine ⟨by rw [Nat.add_assoc]; exact hdm (o + j) hlt, ?_⟩
  rcases hal with h0 | ⟨-, hc⟩
  · omega
  · obtain ⟨m, f, hm, hle⟩ := hc (o + j) hlt
    exact ⟨m, f, by rw [Nat.add_assoc]; exact hm, Nat.le_trans hwm hle⟩

/-- **The per-byte exclusive window-read fact at one reachable configuration.** `SysInvOD` with register map `dv` and
ghost `W`. One extraction: `devOf` and `wal` are read from the same `η`. -/
theorem own52_of_od {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {dv : Nat → Option Nat}
    {W : Nat → Nat → Bool → Prop} {c : Cfg} (h : SysInvOD p k arch Init dv c (some W)) {i : Nat} {th : TTh}
    {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty}
    {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, dv (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8,
        dv (bw + o + j) = some l ∧ ∃ m f, W (bw + o + j) m f ∧ Wd.bits w ≤ m := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -, -, hd, hwl⟩ := h
  obtain ⟨S, ρ, η, cx, Rf, Rs, hCE, -, -, hT, -, hFI, -⟩ := (hN.thr i th hth).env hN.clo
  have hη : η.devOf = dv := (congrArg TEnv.devOf hCE).trans hd
  have hηw : η.wal = some W := (congrArg TEnv.wal hCE).trans hwl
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
    obtain ⟨w1, w2, w3, rfl, ⟨bw, hb1, hdm, hal⟩, h2⟩ := WinOwn.win3_args hv hwc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb1
    simp only [ExtName.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hdm' : ∀ k < ev ρ a, dv (bw + k) = some (ev ρ d) := fun k hk => hη ▸ hdm k hk
    exact ⟨ev ρ d, bw, ev ρ a, w3.val, by simp [hb1, h2], hdm',
      fun o _ hwo => own52_of_words hdm' (hal W hηw) hok.2.1 hwo⟩

/-- **As `own52_of_od`, for a shared window read `winReadS`.** `WinAlign.swin3_args` replaces `win3_args`. -/
theorem own52S_of_od {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {dv : Nat → Option Nat}
    {W : Nat → Nat → Bool → Prop} {c : Cfg} (h : SysInvOD p k arch Init dv c (some W)) {i : Nat} {th : TTh}
    {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty}
    {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, dv (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8,
        dv (bw + o + j) = some l ∧ ∃ m f, W (bw + o + j) m f ∧ Wd.bits w ≤ m := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -, -, hd, hwl⟩ := h
  obtain ⟨S, ρ, η, cx, Rf, Rs, hCE, -, -, hT, -, hFI, -⟩ := (hN.thr i th hth).env hN.clo
  have hη : η.devOf = dv := (congrArg TEnv.devOf hCE).trans hd
  have hηw : η.wal = some W := (congrArg TEnv.wal hCE).trans hwl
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
    obtain ⟨w1, w2, w3, rfl, ⟨bw, hb1, hdm, hal⟩, h2⟩ := WinAlign.swin3_args hv hwc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb1
    simp only [ExtName.ok, Bool.and_eq_true, decide_eq_true_eq] at hok   -- winReadS's ok arm has winReadAtD's shape (CoreTerm :818)
    have hdm' : ∀ k < ev ρ a, dv (bw + k) = some (ev ρ d) := fun k hk => hη ▸ hdm k hk
    exact ⟨ev ρ d, bw, ev ρ a, w3.val, by simp [hb1, h2], hdm',
      fun o _ hwo => own52_of_words hdm' (hal W hηw) hok.2.1 hwo⟩

/-- A byte of the start-window ghost lies in a start window, and every byte of that window is assigned to one device. -/
theorem startWal_dev {p : Prog} {b : Board} (hv : BoardArgOK p b) {x m : Nat} {f : Bool} (hx : startWal p b x m f) :
    ∃ b0 len al mw v, StartWin p b b0 len al mw f ∧ b0 ≤ x ∧ x < b0 + len ∧ m = Wd.bits mw ∧
      ∀ k < len, b.devOf (b0 + k) = some v := by
  obtain ⟨b0, len, al, mw, hw, h1, h2, hm⟩ := hx
  obtain ⟨v, hv'⟩ := WinLeaf.startWin_dev (WinLeaf.hv_of_arg hv) hw
  exact ⟨b0, len, al, mw, v, hw, h1, h2, hm, hv'⟩

/-- **The start-level step.** A byte of device `l` that the ghost places in a start window lies in a start window
whose bytes all belong to `l`. `devOf` is a function, so the window's device is the byte's. -/
theorem own52_start {p : Prog} {b : Board} (hv : BoardArgOK p b) {y m l : Nat} {f : Bool} {w : Wd}
    (hdl : b.devOf y = some l) (hm : startWal p b y m f) (hle : Wd.bits w ≤ m) :
    ∃ b0 len al' mw' f', StartWin p b b0 len al' mw' f' ∧ b0 ≤ y ∧ y < b0 + len ∧ Wd.bits w ≤ Wd.bits mw' ∧
      ∀ k' < len, b.devOf (b0 + k') = some l := by
  obtain ⟨b0, len, al', mw', v, hw, h1, h2, rfl, hv'⟩ := startWal_dev hv hm
  have hx : b.devOf y = some v := by
    have := hv' (y - b0) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this   --
  obtain rfl : v = l := Option.some.inj (hx.symm.trans hdl)
  exact ⟨b0, len, al', mw', f, hw, h1, h2, hle, hv'⟩

/-- The (b′) conclusion, shared by both P-forms. -/
def Own52 (p : Prog) (b : Board) (w : Wd) (ws : List Word) : Prop :=
  ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, b.devOf (bw + j) = some l) ∧
    ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8,
      b.devOf (bw + o + j) = some l ∧
      ∃ b0 len al' mw' f, StartWin p b b0 len al' mw' f ∧ b0 ≤ bw + o + j ∧ bw + o + j < b0 + len ∧
        Wd.bits w ≤ Wd.bits mw' ∧ ∀ k' < len, b.devOf (b0 + k') = some l

theorem own52_lift {p : Prog} {b : Board} (hv : BoardArgOK p b) {w : Wd} {ws : List Word}
    (h : ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, b.devOf (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8,
        b.devOf (bw + o + j) = some l ∧ ∃ m f, startWal p b (bw + o + j) m f ∧ Wd.bits w ≤ m) :
    Own52 p b w ws := by
  obtain ⟨l, bw, Aw, ow, hws, hall, hbyte⟩ := h
  refine ⟨l, bw, Aw, ow, hws, hall, fun o ho hok j hj => ?_⟩
  obtain ⟨hdl, m, f, hm, hle⟩ := hbyte o ho hok j hj
  exact ⟨hdl, own52_start hv hdl hm hle⟩

/-- **(Win, per byte) Exclusive windows, at a window start.**
- Setting: `BoardOKP p bp` plus T-W3 (`StartWinAl`) and T-W2 (`StartRegOut`), at every configuration reachable from
  `startDP p bp`.
- A thread about to run a checked window read `winReadAtD … w …` evaluates `[bw, Aw, o]`. There is one device `l`
  that every byte of the window is assigned to.
- When the read passes its check, every byte `x = bw + o + j` (`j < w/8`) lies inside a start window `[b0, b0 + len)`
  whose max width is at least `w`, and every byte of that window, `x` included, is assigned to `l`. -/
theorem winRead_own52P {p : Prog} {k : Promises.Knobs} {arch : Arch} {bp : BoardP} (B : BoardOKP p bp)
    (hA : StartWinAl p bp.b) (hR : StartRegOut p bp.b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    Own52 p bp.b w ws :=
  own52_lift B.arg (own52_of_od (walRunP (Init := .zero) B hA hR hk hr) hth hterm hev)

/-- **(Win, per byte) Shared windows, at a window start.** As `winRead_own52P`, for `winReadS`. -/
theorem winReadS_own52P {p : Prog} {k : Promises.Knobs} {arch : Arch} {bp : BoardP} (B : BoardOKP p bp)
    (hA : StartWinAl p bp.b) (hR : StartRegOut p bp.b) (hk : k.storeDepRts = true) {c : Cfg}
    (hr : StepsE p k arch (startDP p bp) c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    Own52 p bp.b w ws :=
  own52_lift B.arg (own52S_of_od (walRunP (Init := .zero) B hA hR hk hr) hth hterm hev)

end WinOwn52
#print axioms WinOwn52.own52_of_od
#print axioms WinOwn52.own52S_of_od
#print axioms WinOwn52.winRead_own52P
#print axioms WinOwn52.winReadS_own52P
