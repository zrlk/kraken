import WeakCore.TermStartDI
import WeakCore.TermLiveC
/-! # DevOwn: every indexed register access names a register of its device handle's device

`SysInvOD dv`: the run invariant `SysInvO` with its witness environment's register→device map equal to `dv`. It is
not a new field: every arm's post-environment keeps `devOf` (`GEnv.post`, `plantG`, `withFp`, `EgB`, `EgK`, `EgR` are
all `{ Eg with … }` on fields other than `devOf`), proved at each arm below. At a device start `dv` is the board's
assignment `b.devOf` (`TermInit.Eg0 … b.devOf`).

`mmioD_own_device`: at every reachable configuration of a device start, a thread at an indexed register access
(`mmioRD`/`mmioWD`) evaluates an argument whose first word is the location word of a reserved device label `l`
and whose second word is a register `r` that the start's assignment gives to `l`.
-/
namespace DevOwn
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermSpawn TermExtStep TermSpawnStep TermStartD TermStartDI
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- `SysInvO` with the witness's register→device map fixed to `dv`. -/
def SysInvOD (p : Prog) (k : Promises.Knobs) (arch : Arch) (Init : Res) (dv : Nat → Option Nat) (c : Cfg)
    (gw : Option (Nat → Nat → Bool → Prop) := none) : Prop :=
  ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
    SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧ OwnLive Eg c ∧ ObsAll Eg c ∧ Eg.devOf = dv ∧ Eg.wal = gw

section
variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg}

/-- The thread arm keeps `devOf`: the post environment is `EgT … = (Eg.post …).withFp …`. -/
theorem od_thread (O : Obligations p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0 TermPlantF.plantOf TermPlantF.plantN)
    {dv : Nat → Option Nat} {gw : Option (Nat → Nat → Bool → Prop)} {c c' : Cfg} {i : Nat} (hrun : StepsE p k arch c0 c) (h : SysInvOD p k arch Init dv c gw)
    (hc' : c' ∈ threadSteps p k arch c i) (hcert : Certified p k arch c' i) : SysInvOD p k arch Init dv c' gw := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, hOL, hOb, hd, hwl⟩ := h
  obtain ⟨pl, hPI⟩ := TermPoolThread.poolInv_of hN.pool
  obtain ⟨Eg', Tot', HP', HS', cr', db', hSys, hO, hX, hP, -⟩ :=
    sysInvO_threadRW O (TermMain.poolStaging_of O) (TermFgnNew.fgnNew_of O.scope) hrun hN hc' hcert hPI hOL hOb
      (fun Eg' => Eg'.devOf = Eg.devOf ∧ Eg'.wal = Eg.wal) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  exact ⟨Eg', Tot', HP', HS', cr', db', hSys, hO, hX, hP.1.trans hd, hP.2.trans hwl⟩

/-- (Lend, F7) The alloc arm keeps `devOf`: the post environment is `EgT …`, as at the thread arm
(`TermSpawn.sysInvO_allocRW`). -/
theorem od_alloc (O : Obligations p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0 TermPlantF.plantOf TermPlantF.plantN)
    {dv : Nat → Option Nat} {gw : Option (Nat → Nat → Bool → Prop)} {c c' : Cfg} {i : Nat} (hrun : StepsE p k arch c0 c) (h : SysInvOD p k arch Init dv c gw)
    (hc' : HavocStep k arch c i c' ∧ AllocMove c i c') (hcert : Certified p k arch c' i) : SysInvOD p k arch Init dv c' gw := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, hOL, hOb, hd, hwl⟩ := h
  obtain ⟨pl, hPI⟩ := TermPoolThread.poolInv_of hN.pool
  obtain ⟨Eg', Tot', HP', HS', cr', db', hSys, hO, hX, hP, -⟩ :=
    sysInvO_allocRW O (TermMain.poolStaging_of O) (TermFgnNew.fgnNew_of O.scope) hrun hN hc' hcert hPI hOL hOb
      (fun Eg' => Eg'.devOf = Eg.devOf ∧ Eg'.wal = Eg.wal) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  exact ⟨Eg', Tot', HP', HS', cr', db', hSys, hO, hX, hP.1.trans hd, hP.2.trans hwl⟩

/-- The promise arm keeps `devOf`: the post environment is `EgP … = (plantG …).withFp …`. -/
theorem od_prom (O : Obligations p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0 TermPlantF.plantOf TermPlantF.plantN)
    {dv : Nat → Option Nat} {gw : Option (Nat → Nat → Bool → Prop)} {c : Cfg} {j : Nat} {a : Address} {v : WeakMem.Val} {w : Ts}
    (hrun : StepsE p k arch c0 c) (h : SysInvOD p k arch Init dv c gw)
    (hj : j < c.ths.size) (hw : w < c.mem.size) (hcert : Certified p k arch (promise c j a v w) j) :
    SysInvOD p k arch Init dv (promise c j a v w) gw := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, hOL, hOb, hd, hwl⟩ := h
  obtain ⟨Eg', Tot', HP', HS', cr', db', hSys, hO, hX, hQ, -⟩ :=
    sysInvO_promW O (TermMain.poolStaging_of O) hrun hN hj hw hcert hOL hOb (fun Eg' => Eg'.devOf = Eg.devOf ∧ Eg'.wal = Eg.wal)
      (fun _ _ _ => ⟨rfl, rfl⟩)
  exact ⟨Eg', Tot', HP', HS', cr', db', hSys, hO, hX, hQ.1.trans hd, hQ.2.trans hwl⟩

/-- The spawn arm keeps `devOf` (`TermSpawnMid.sysInvN_spawnStepW`'s last conjunct). -/
theorem od_spawn {dv : Nat → Option Nat} {gw : Option (Nat → Nat → Bool → Prop)} {c c' : Cfg} (h : SysInvOD p k arch Init dv c gw)
    (hS : TrustedStep p k arch c c') (hSc : TermScope.RunScopeI c) (hp : TermScope.ProgScopeOKW p = true)
    (hPT : CoreTyping.ProgT p) : SysInvOD p k arch Init dv c' gw := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, hOL, hOb, hd, hwl⟩ := h
  obtain ⟨Eg', Tot', HP', HS', cr', db', h1, h2, h3, -, -, -, h7⟩ :=
    TermSpawnMid.sysInvN_spawnStepW hN hOL hOb hS hSc hp hPT (TermSpawnMid.spawnTy_of_sysInvN hN)
  exact ⟨Eg', Tot', HP', HS', cr', db', h1, h2, h3, (congrArg Prod.fst h7).trans hd, (congrArg Prod.snd h7).trans hwl⟩

/-- The extern arm keeps `devOf` (`TermExtMid.sysInvN_extStepW`'s last conjunct). -/
theorem od_ext {dv : Nat → Option Nat} {gw : Option (Nat → Nat → Bool → Prop)} {c c' : Cfg} (h : SysInvOD p k arch Init dv c gw) (hX : Ext p k arch c c') :
    SysInvOD p k arch Init dv c' gw := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, hOL, hOb, hd, hwl⟩ := h
  obtain ⟨Eg', Tot', HP', HS', cr', db', h1, h2, h3, -, -, -, h7⟩ := TermExtMid.sysInvN_extStepW hN hOL hOb hX
  exact ⟨Eg', Tot', HP', HS', cr', db', h1, h2, h3, (congrArg Prod.fst h7).trans hd, (congrArg Prod.snd h7).trans hwl⟩

/-- **`SysInvOD` along every EM0 run** from a start meeting the EM0 obligations whose own witness has map `dv`. -/
theorem od_run (O : ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (hS : A9SpawnFinal.StartOKX p k arch Init c0)
    {dv : Nat → Option Nat} {gw : Option (Nat → Nat → Bool → Prop)} (h0 : SysInvOD p k arch Init dv c0 gw) {c : Cfg} (hr : StepsE p k arch c0 c) :
    SysInvOD p k arch Init dv c gw := by
  have L := ExtArmZ.spLeafArms_em0 (p := p) (k := k) (arch := arch) (TermScope.ProgScopeOKW.scope O.progScope)
  have OC := O.toObligationsCX hk (A9SpawnFinal.spArms_of O L hS)
  have key : ∀ {c1 c2 : Cfg}, StepsE p k arch c1 c2 → StepsE p k arch c0 c1 →
      SysInvOD p k arch Init dv c1 gw → SysInvOD p k arch Init dv c2 gw := by
    intro c1 c2 h12
    induction h12 with
    | refl => exact fun _ h => h
    | step hs _ ih =>
      refine fun h01 h1 => ih (h01.tail hs) ?_
      rcases hs with hs | hs | hs
      · cases hs with
        | thread i hc hcert => exact od_thread OC h01 h1 hc hcert
        | prom i a v w hi hw hcert => exact od_prom OC h01 h1 hi hw hcert
        | havoc i _ hh hcert =>
          obtain ⟨Eg, Tot, HP, HS, cr, db, hN, hOL, hOb, hd⟩ := h1
          rcases TermSetTh.havoc_setC hN hh with ⟨th', rfl, hna⟩ | hM
          · refine ⟨Eg, Tot, HP, HS, cr, db, TermSetTh.sysInvN_havoc hN hh hna, ?_, ?_, hd⟩
            · unfold OwnLive at *; rw [TermSetTh.setC_size]; exact hOL
            · unfold ObsAll at *; simpa only [TermSetTh.setC_size, TermSetTh.setC_mem, TermSetTh.setC_pairs] using hOb
          · exact od_alloc OC h01 ⟨Eg, Tot, HP, HS, cr, db, hN, hOL, hOb, hd⟩ ⟨hh, hM⟩ hcert
      · exact od_spawn h1 hs (ExtArmZ.runScopeI_em0 O h01) O.progScope O.typed
      · exact od_ext h1 hs
  exact key hr (.refl _) h0

end

/-- **The start**: an `InitShapeD … dv` start has a `SysInvOD dv` witness. This is `TermSpawnStart.sysInvO_of_initOK`
applied to `TermMain.initOK_of`'s own witness, which is `TermInit.Eg0 p c0.devLo c0.nDev dv gw`. Both proofs are
repeated here with that witness named, so its `devOf` can be read off (`EgR` keeps `devOf`). -/
theorem od_init {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg} {dv : Nat → Option Nat} {gw : Option (Nat → Nat → Bool → Prop)}
    (hs : TermInit.InitShapeD p c0 dv gw) : SysInvOD p k arch Init dv c0 gw := by
  have hW := TermInit.sysInvW_init (k := k) (arch := arch) (Init := Init) (MintOK := fun _ => True) hs trivial
  have h0 : (∃ (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvW p k arch Init (fun _ => True) c0 (TermInit.Eg0 p c0.devLo c0.nDev dv gw) Tot HP HS cr db ∧
      (∃ rc, RidOK c0 Tot HP HS cr db rc) ∧
      OwnFreshZ c0 Tot HP HS cr ∧ TermUndefZ.UndefAtG (TermInit.Eg0 p c0.devLo c0.nDev dv gw) c0.mem ∧
      (∀ i th (S : AllocLabel → Prop), c0.ths[i]? = some th →
        TermOwnCohZ.OwnCohZ (Cut (TermInit.Eg0 p c0.devLo c0.nDev dv gw) i S) (stOf c0.mem c0.pairs th)) ∧
      (∀ l, (TermInit.Eg0 p c0.devLo c0.nDev dv gw).box l = none) ∧
      (∀ l, (TermInit.Eg0 p c0.devLo c0.nDev dv gw).pfr l = none) ∧
      OwnKeyOwnG c0 (TermInit.Eg0 p c0.devLo c0.nDev dv gw) Tot ∧
      OwnPubG c0 (TermInit.Eg0 p c0.devLo c0.nDev dv gw) Tot HP HS ∧ StoNI (TermInit.Eg0 p c0.devLo c0.nDev dv gw) ∧
      (∀ l cl, (TermInit.Eg0 p c0.devLo c0.nDev dv gw).sto l = some cl → TermA4.wrapTop cl.ty = true) ∧
      TermPtrRts.LblSto (TermInit.Eg0 p c0.devLo c0.nDev dv gw) c0 ∧
      (∀ l cl, (TermInit.Eg0 p c0.devLo c0.nDev dv gw).sto l = some cl → TermSound.LayT cl.ty) ∧ c0.mem = #[] ∧
      TermViewInv.ViewInv c0 ∧
      (∀ (i : Nat) (th : TTh), c0.ths[i]? = some th → th.vs.vWr ≤ c0.mem.size - 1) ∧
      ∀ (i : Nat) (th : TTh), c0.ths[i]? = some th → th.tidLbl = none) ∧ AllNoProm c0 ∧
    TermLiveProps.CfgCoh c0 ∧ ∀ th ∈ c0.ths.toList, th.tys = [] :=
    ⟨⟨_, _, _, _, _, hW, ⟨fun _ => 0, TermInit.ridOK_init _⟩,
      TermOwnFresh.ownFreshZ_zero, TermUndefInv.undefAtG_empty (fun _ => rfl), TermOwnCoh.ownCoh_initW hW hs.mem,
      fun _ => rfl, fun _ => rfl,
      fun _ _ _ _ h => absurd rfl h, fun _ hl => hl.elim, fun _ _ h => by simp [TermInit.Eg0] at h,
      fun _ _ h => by simp [TermInit.Eg0] at h,
      lblSto_of_initShape hs _ (by rfl), fun _ _ h => by simp [TermInit.Eg0] at h, hs.mem,
      TermViewInv.viewInv_init hs.mem fun i th h => by
        obtain ⟨-, hst, hw, -⟩ := hs.thr i th h
        obtain ⟨h1, h2, h3, h4, -, he⟩ := hs.vs0 i th h
        exact ⟨hst, ⟨Nat.le_of_eq h1, Nat.le_of_eq hw, Nat.le_of_eq h2, Nat.le_of_eq h3, Nat.le_of_eq h4⟩, he⟩,
      fun i th h => by rw [(hs.thr i th h).2.2.1]; exact Nat.zero_le _, hs.tid0⟩,
      fun i th h => (hs.thr i th h).1, cfgCoh_of_initShape hs, fun th hth => by
        obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hth)
        exact hs.tys0 i _ (Array.getElem?_eq_getElem hi)⟩
  obtain ⟨⟨T0, H0, S0, cr0, db0, hw0, hr0, hof0, hu0, hoc0, hbx0, hpf0, hko0, hop0, hni0, hsw0, hlb0, hly0, hmem0, -,
    hvl0, htd0⟩, hn0, hcc0, hty0⟩ := h0
  have hw := sysInvW_R hw0 hpf0 hbx0
  have hpf : ∀ l, (EgR c0.ths.size (TermInit.Eg0 p c0.devLo c0.nDev dv gw)).pfr l = none := hpf0
  have hbx : ∀ l, (EgR c0.ths.size (TermInit.Eg0 p c0.devLo c0.nDev dv gw)).box l = none := hbx0
  refine ⟨EgR c0.ths.size (TermInit.Eg0 p c0.devLo c0.nDev dv gw), T0, H0, S0, cr0, db0,
    TermMain.SysInvW.toN hw hn0 hr0 hof0 (fun l cl hc => hu0 l cl (sto_R_sub hc))
      (fun i th S hth => by rw [cut_R (lt_of_get hth) hpf0 S]; exact hoc0 i th S hth) hbx
      (fun j th l hj hT => by
        rcases hko0 j th l hj hT with e | ⟨cl, e, ho⟩
        · exact Or.inl (sto_R_none e)
        · refine Or.inr ⟨cl, sto_R.2 ⟨e, ?_⟩, ho⟩
          rw [ho]; simp [liveB, lt_of_get hj])
      (fun l hl => absurd (hpf0 l) (hop0 l hl).1) (fun l cl hc => hni0 l cl (sto_R_sub hc))
      (TermUndefLow.undefLow_nil hmem0) (TermZwIni.zwIni_none hpf) (TermPredHold.predHold_none hpf) hvl0
      (fun t m cl hm _ => by rw [hmem0] at hm; simp at hm) hmem0 hpf (fun i th h => hlb0 i th h)
      (fun l cl hc => hly0 l cl (sto_R_sub hc)) hcc0 (fun l cl hc => hsw0 l cl (sto_R_sub hc))
      (fun i th h l hl => by rw [htd0 i th h] at hl; cases hl) hty0,
    ⟨fun l cl i hc ho => ?_, fun l B hB => by rw [hbx l] at hB; cases hB⟩, fun j _ => ⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · have := (sto_R.1 hc).2
    rw [ho] at this; simpa [liveB] using this
  · intro l cl f _ _ hf; rw [Cut_pfr, hpf l] at hf; cases hf
  · intro l cl f o _ _ hf; rw [Cut_pfr, hpf l] at hf; cases hf
  · intro l cl f b S us o _ _ hf; rw [Cut_pfr, hpf l] at hf; cases hf

/-- A pair whose left component is a device handle: its first word is that device's location word. -/
theorem vr_dev_head {ρ : Nat → Nat} {η : TEnv} {d : Idx} {b : Ty} {sh : Shp} {ws : List Word}
    (h : VR ρ η (.prod (.opq (.dev d)) b) sh ws) (hwc : sh.wc ≠ none) :
    ∃ dw ws', ws = dw :: ws' ∧ dw.val = .loc ⟨ev ρ d, 0⟩ 0 ∧ ∃ rb, rb.wc ≠ none ∧ VR ρ η b rb ws' := by
  obtain ⟨ra, rb, rfl, h⟩ := h
  cases hra : ra.wc with
  | none => simp [Shp.wc, hra] at hwc
  | some k =>
    have hrb : rb.wc ≠ none := by
      intro h0; apply hwc; simp [Shp.wc, hra, h0]
    obtain ⟨hk, hm0, h1⟩ := h k hra
    obtain ⟨-, hm⟩ := OpqR_dev hm0
    rcases ws with _ | ⟨w1, ws⟩
    · simp at hm
    rcases k with _ | _ | k
    · simp at hm
    · exact ⟨w1, ws, rfl, by simpa using hm, rb, hrb, by simpa using h1⟩
    · rcases ws with _ | ⟨w2, ws⟩
      · simp at hk
      · simp at hm

/-- A one-word prefix: the list starts with that word. -/
theorem head_of_take {ws : List Word} {k : Nat} {v : WeakMem.Val} (hm : (ws.take k).map (·.val) = [v]) :
    ∃ w rest, ws = w :: rest ∧ w.val = v := by
  rcases ws with _ | ⟨w1, ws⟩
  · simp at hm
  rcases k with _ | k
  · simp at hm
  · exact ⟨w1, ws, rfl, by simp at hm; exact hm.1⟩

/-- The device-ownership fact at one reachable configuration, from any `SysInvOD dv` witness. -/
theorem own_of_od {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {dv : Nat → Option Nat} {gw : Option (Nat → Nat → Bool → Prop)} {c : Cfg}
    (h : SysInvOD p k arch Init dv c gw) {i : Nat} {th : TTh} {x : String} {n : ExtName} {a : At} {e : Expr}
    {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th) (hterm : th.term = .let_ x (.ext n a) e)
    (hn : n.devIndexed = true) (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧ dv r = some l := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -, -, hd, -⟩ := h
  obtain ⟨S, ρ, η, cx, Rf, Rs, hCE, -, -, hT, -, hFI, -⟩ := (hN.thr i th hth).env hN.clo
  have hη : η.devOf = dv := (congrArg TEnv.devOf hCE).trans hd
  have hT2 := hT.2
  rw [hterm] at hT2
  obtain ⟨c', -, hop, -, -, -⟩ := TermA4.CkW_let hT2
  cases hop with
  | ext hu hok hsub hb =>
    obtain ⟨hi1, rt1, ws1, hev1, hvr1, hl1⟩ := use_FInv hu hFI.1
    rw [hev] at hev1; cases hev1
    have hv := VR_sub hi1.1 hsub _ _ hvr1
    have hwc : (shp rt).wc ≠ none := by rw [shp_wc]; exact hl1.2.2.1
    cases n with
    | mmioRD d w acc mo =>
      obtain ⟨dw, ws', rfl, hdw, rb, -, hvb⟩ := vr_dev_head hv hwc
      obtain ⟨r, hr, hdev, -⟩ := hvb
      exact ⟨ev ρ d, r, [], by simp only [List.map_cons, hdw]; rw [hr], hη ▸ hdev⟩
    | mmioWD d w acc mo =>
      obtain ⟨dw, ws', rfl, hdw, rb, hrb, hvb⟩ := vr_dev_head hv hwc
      obtain ⟨ra2, rb2, rfl, h2⟩ := hvb
      cases hra : ra2.wc with
      | none => simp [Shp.wc, hra] at hrb
      | some k =>
        obtain ⟨-, hm, -⟩ := h2 k hra
        obtain ⟨r, hr, hdev, -⟩ := hm
        obtain ⟨w2, rest, rfl, hw2⟩ := head_of_take hr
        exact ⟨ev ρ d, r, rest.map (·.val), by simp [hdw, hw2], hη ▸ hdev⟩
    | _ => simp [ExtName.devIndexed] at hn
  | extPeek _ hpk _ _ _ =>
    -- (devMapO) only `devMapO` peeks, and it is not device-indexed
    cases n <;> simp [ExtName.isPeek, ExtName.devIndexed] at hpk hn

/-- **(Dev) Device ownership at indexed register access, at any initial-shape start.** Let `c0` be a start of the
initial shape `TermInit.InitShapeD p c0 dv gw` meeting the obligations `O`, where `dv` is the start's register→device map
(the map its start words are checked against: a register word `r` names a register of the device label `l` when
`dv r = some l`). At every configuration reachable from `c0`, a thread about to run an indexed register access
(`mmioRD`/`mmioWD`) evaluates an argument whose first word is the location word of a reserved device label `l` and whose
second word is a register `r` with `dv r = some l`. The unindexed accesses `mmioR`/`mmioW`/`regAt` are not covered. That
`dv` is true of the hardware (each register it assigns to a device label is a register of the device that label stands
for) is a platform obligation of the start, not checked. -/
theorem mmioD_own_device_of_init {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg}
    {dv : Nat → Option Nat}
    (O : ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (hs : TermInit.InitShapeD p c0 dv) {c : Cfg} (hr : StepsE p k arch c0 c)
    {i : Nat} {th : TTh} {x : String} {n : ExtName} {a : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th) (hterm : th.term = .let_ x (.ext n a) e) (hn : n.devIndexed = true)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧ dv r = some l :=
  own_of_od (od_run (Init := Init) O hk (A9SpawnFinal.startOKX_of_initOK (initOK_of hs trivial)) (od_init hs) hr)
    hth hterm hn hev

/-- **(Dev) Device ownership at a device start.** At every configuration reachable from `startD p b`, a thread about to
run an indexed register access (`mmioRD`/`mmioWD`) evaluates an argument whose first word is the location word of a
reserved device label `l` and whose second word is a register `r` that the board assigns to `l` (`b.devOf r = some l`).
The unindexed accesses `mmioR`/`mmioW`/`regAt` are not covered. "Assigns" is the board's map `b.devOf`, which `BoardOK`
ties to the start words (`BoardOK.arg`); that this map is true of the hardware (each register it assigns to a device label
is a register of the device that label stands for) is a platform obligation of the start, not checked. -/
theorem mmioD_own_device {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board} (B : BoardOK p b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startD p b) c)
    {i : Nat} {th : TTh} {x : String} {n : ExtName} {a : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th) (hterm : th.term = .let_ x (.ext n a) e) (hn : n.devIndexed = true)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧ b.devOf r = some l :=
  mmioD_own_device_of_init (Init := Init) (oblX_board B) hk (initShape_startD B) hr hth hterm hn hev

/-- **(Dev) Device ownership at a `spawnI` device start.** At every configuration reachable from `startDI p b`, a thread
about to run an indexed register access (`mmioRD`/`mmioWD`) evaluates an argument whose first word is the location word
of a reserved device label `l` and whose second word is a register `r` that the board assigns to `l`
(`b.devOf r = some l`). The unindexed accesses `mmioR`/`mmioW`/`regAt` are not covered. "Assigns" is the board's map
`b.devOf`, which `BoardOKI` ties to the start words (`BoardOKI.arg`); that this map is true of the hardware (each register
it assigns to a device label is a register of the device that label stands for) is a platform obligation of the start, not
checked. -/
theorem mmioD_own_deviceI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOKI p b) (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDI p b) c)
    {i : Nat} {th : TTh} {x : String} {n : ExtName} {a : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th) (hterm : th.term = .let_ x (.ext n a) e) (hn : n.devIndexed = true)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧ b.devOf r = some l :=
  mmioD_own_device_of_init (Init := Init) (oblX_boardI B) hk (initShape_startDI B) hr hth hterm hn hev

end DevOwn
#print axioms DevOwn.mmioD_own_device_of_init
#print axioms DevOwn.mmioD_own_device
#print axioms DevOwn.mmioD_own_deviceI
