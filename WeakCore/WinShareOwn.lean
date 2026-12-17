import WeakCore.TermStartP
import WeakCore.WinOwn52
/-! # WinShareOwn — (Win) ownership of shared window reads and shared register accesses




New decls only. It does not edit `OpqR`, `ExtName.*`, `ExtName.devIndexed`, `DevOwn.own_of_od`, `WinOwn` or
`WinAlign`. `devIndexed` is load-bearing, and editing it would move a held text outside the boundary.

Forms: a generic `_of_init`, over any `InitShapeD` start, plus a P-form. No I-form.

Shared copies are ownership by any holder. The statements say which device's registers are touched, not who holds the copy.
The per-byte shared form is `WinOwn52.winReadS_own52P`.
-/
namespace WinShareOwn
open CoreLang CoreTerm CoreTyping TermRun TermSound TermMem TermStep TermCut TermSys TermMain TermExtStep
  TermStartD TermStartDI TermStartP DevOwn WinAlign
open WeakMem (Arch)

/-! ## (f) Shared window reads: `winReadS` -/

/-- The shared window-read fact at one reachable configuration, from any `SysInvOD dv` witness.
Copy of `WinOwn.winOwn_of_od` (WinOwn :36), with `winReadS` and `WinAlign.swin3_args`. -/
theorem winOwnS_of_od {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {dv : Nat → Option Nat} {c : Cfg}
    (h : SysInvOD p k arch Init dv c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool}
    {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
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
    obtain ⟨w1, w2, w3, rfl, ⟨bw, hb1, hdm, -⟩, h2⟩ := WinAlign.swin3_args hv hwc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb1
    exact ⟨ev ρ d, bw, ev ρ a, w3.val, by simp [hb1, h2], fun j hj => hη ▸ hdm j hj⟩

/-- **(Win, (f)) Shared window reads stay in one device, at any initial-shape start.** This is
`WinOwn.winRead_own_device_of_init`'s statement for `winReadS`. Shared copies may be held by several threads, and the
statement is about the device whose registers are read, not about the holder. -/
theorem winReadS_own_device_of_init {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg}
    {dv : Nat → Option Nat}
    (O : ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (hs : TermInit.InitShapeD p c0 dv) {c : Cfg} (hr : StepsE p k arch c0 c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At}
    {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, dv (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8, dv (bw + o + j) = some l := by
  obtain ⟨l, bw, Aw, ow, hw, hd⟩ :=
    winOwnS_of_od (od_run (Init := Init) O hk (A9SpawnFinal.startOKX_of_initOK (initOK_of hs trivial)) (od_init hs) hr)
      hth hterm hev
  exact ⟨l, bw, Aw, ow, hw, hd, fun o _ hok => WinOwn.win_event_bytes hd hok⟩

/-- **(Win, (f)) As above, at a window start.** -/
theorem winReadS_own_deviceP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP}
    (B : BoardOKP p bp) (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDP p bp) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At}
    {e : Expr} {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ l bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (∀ j < Aw, bp.b.devOf (bw + j) = some l) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → ∀ j < Wd.bits w / 8, bp.b.devOf (bw + o + j) = some l :=
  winReadS_own_device_of_init (Init := Init) (oblX_boardP B) hk (initShape_startDP B) hr hth hterm hev

/-! ## (g) Shared register accesses: `mmioRS` / `mmioWS` -/

/-- The shared-register fact at one reachable configuration, from any `SysInvOD dv` witness.
Copy of `WinAlign.sregAl_of_od` (WinAlign :438), keeping the OpqR `.sreg` arm's `devOf` clause (TermSound :1617) in place
of `RegAl`. No ghost premise. -/
theorem sregOwn_of_od {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {dv : Nat → Option Nat} {c : Cfg}
    (h : SysInvOD p k arch Init dv c) {i : Nat} {th : TTh}
    {x : String} {d : Idx} {w : Wd} {acc : RegAcc} {mo : Mo} {a : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .num r :: rest ∧ dv r = some l := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -, -, hd, -⟩ := h
  obtain ⟨S, ρ, η, cx, Rf, Rs, hCE, -, -, hT, -, hFI, -⟩ := (hN.thr i th hth).env hN.clo
  have hη : η.devOf = dv := (congrArg TEnv.devOf hCE).trans hd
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
      | (obtain ⟨r, hr, hdev, -⟩ := hv
         rcases ws with _ | ⟨w1, _ | ⟨w2, ws⟩⟩ <;> simp at hr
         exact ⟨ev ρ d, r, [], by simp [hr], hη ▸ hdev⟩)
      | (obtain ⟨ra2, rb2, hsp, h2⟩ := hv
         rw [hsp] at hwc
         have hra : ra2.wc ≠ none := by intro h0; apply hwc; simp [Shp.wc, h0]
         obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hra
         obtain ⟨-, hm, -⟩ := h2 k hk
         obtain ⟨r, hr, hdev, -⟩ := hm
         obtain ⟨w2, rest, rfl, hw2⟩ := head_of_take hr
         exact ⟨ev ρ d, r, rest.map (·.val), by simp [hw2], hη ▸ hdev⟩)

/-- **(Win, (g)) Shared register accesses touch a register of a device, at any initial-shape start.**
- At every reachable configuration, a thread about to run `mmioRS`/`mmioWS` on a shared register handle evaluates
  an argument whose first word is a register `r` that `dv` assigns to a device `l`.
- The device is existential: the shared register carries no device word.

- It does not need T-W3/T-W2.
- Unindexed (`mmioR`/`mmioW`) accesses are not covered. -/
theorem mmioS_own_device_of_init {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg}
    {dv : Nat → Option Nat}
    (O : ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (hs : TermInit.InitShapeD p c0 dv) {c : Cfg} (hr : StepsE p k arch c0 c)
    {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc} {mo : Mo} {a : At} {e : Expr} {rt : Ty}
    {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .num r :: rest ∧ dv r = some l :=
  sregOwn_of_od (od_run (Init := Init) O hk (A9SpawnFinal.startOKX_of_initOK (initOK_of hs trivial)) (od_init hs) hr)
    hth hterm hev

/-- **(Win, (g)) As above, at a window start.** -/
theorem mmioS_own_deviceP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP}
    (B : BoardOKP p bp) (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDP p bp) c)
    {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc} {mo : Mo} {a : At} {e : Expr} {rt : Ty}
    {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .num r :: rest ∧ bp.b.devOf r = some l :=
  mmioS_own_device_of_init (Init := Init) (oblX_boardP B) hk (initShape_startDP B) hr hth hterm hev

end WinShareOwn
#print axioms WinShareOwn.winOwnS_of_od
#print axioms WinShareOwn.winReadS_own_device_of_init
#print axioms WinShareOwn.winReadS_own_deviceP
#print axioms WinShareOwn.sregOwn_of_od
#print axioms WinShareOwn.mmioS_own_device_of_init
#print axioms WinShareOwn.mmioS_own_deviceP
