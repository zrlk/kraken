import WeakCore.KLayer
import WeakCore.TermAllocStep
import WeakCore.TermAllocFlatG
import WeakCore.TermAllocTOutT

/-! # TermAllocFlatK (Lend): the ♭ own-key step across an alloc move

The alloc twin of `TermOwnK3.Flat.stepK3_newBufB` (KLayer), as `stepK3_allocB`, and the glue `ownXLe_allocB` that
`TermOwnX2.Flat.ownXLe_havocB` (ShadowPubStep) uses at `HavocStep.alloc`.  The memory half (`MemInvB` at the alloc
environment) is `TermStep.Flat.memInv_allocBufLB`; the typing inversion is `allocExt_invB`. -/

namespace TermOwnK3.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat TermCut.Flat TermTyped.Flat TermBlkZ.Flat TermInterf.Flat TermPubW.Flat TermOwnX2.Flat TermOwnHeldQ.Flat TermOwnK1.Flat TermOwnK2.Flat TermOwnK3.Flat TermOwnK4.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermCert TermSound TermMem TermFul TermStep TermGlob
  TermCut TermSys TermTyped TermMain TermOwnX2 TermOwnHeldQ
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- A lendable cell type has no `iall`. -/
theorem noIallV_lendCellOK : ∀ {τ : Ty}, τ.lendCellOK = true → noIallV τ = true := by
  intro τ
  induction τ with
  | fix sg w => intro _; rfl
  | lanes sg w => intro _; rfl
  | prod a b iha ihb =>
      intro h
      simp only [Ty.lendCellOK, Bool.and_eq_true] at h
      simp [noIallV, iha h.1, ihb h.2]
  | _ => intro h; simp [Ty.lendCellOK] at h

/-- A lendable cell's value owns nothing: `VRF` gives `VRRB` at `Res.zero`. -/
theorem VRRB_lendCell : ∀ (τ : Ty) {ρ : Nat → Nat} {η : TEnv} {rt : Shp} {ws : List Word},
    τ.lendCellOK = true → (VRF False) ρ η τ rt ws → VRRB ρ η τ rt ws Res.zero := by
  intro τ
  induction τ with
  | fix sg w => intro ρ η rt ws _ h; exact ⟨h, rfl⟩
  | lanes sg w => intro ρ η rt ws _ h; exact ⟨h, rfl⟩
  | prod a b iha ihb =>
      intro ρ η rt ws hl h
      simp only [Ty.lendCellOK, Bool.and_eq_true] at hl
      obtain ⟨ra, rb, rfl, h⟩ := h
      refine ⟨ra, rb, rfl, .zero, .zero, by first | rfl | (funext _; simp [Res.add_apply, Res.zero_apply]) | simp,
        fun _ => rfl, fun n hn => ?_⟩
      obtain ⟨h1, h2, h3⟩ := h n hn
      exact ⟨h1, iha hl.1 h2, ihb hl.2 h3⟩
  | _ => intro ρ η rt ws hl; simp [Ty.lendCellOK] at hl

/-- A lendable cell's `ValOfB` is a `ValOfRB` at `Res.zero`. -/
theorem valOfRB_lendCell {E : TEnv} {τ : Ty} {ws : List Word} (hl : τ.lendCellOK = true) (h : ValOfB E τ ws) :
    ValOfRB E τ ws Res.zero :=
  ⟨VRRB_lendCell τ hl h.1, h.2⟩

/-- `TyOKE`/`RecFresh` across an alloc result whose environment changes `sto` only at the fresh label (an alloc
appends no allocation record: `TermAllocTOut.tysUpd_alloc`). -/
theorem tyOKE_allocResB {g : G} {E E' : TEnv} {mem : Memory} {pairs : List Ts} {th : TTh}
    {r : Memory × List Ts × TTh} (hA : AllocRes g.lbase g.n g.i mem pairs th r)
    (hsto : ∀ l, l ≠ freshLabel g.lbase g.n g.i th.nalloc → E'.sto l = E.sto l) (hT : TyOKE g E)
    (hR : RecFresh g g.i th.nalloc) :
    TyOKE { g with tys := tysUpd g.tys th r.2.2 } E' ∧ RecFresh { g with tys := tysUpd g.tys th r.2.2 } g.i r.2.2.nalloc := by
  rw [TermAllocTOut.tysUpd_alloc hA, TermAllocTOut.allocRes_nalloc hA]
  refine ⟨fun l t c ht hc => ?_, RecFresh_mono hR (Nat.le_succ _)⟩
  by_cases hl : l = freshLabel g.lbase g.n g.i th.nalloc
  · subst hl; exact absurd ht (hR th.nalloc (Nat.le_refl _) t)
  · rw [hsto l hl] at hc; exact hT l t c ht hc

/-- (alloc twin of `stepK3_newBufB`) **The own-key step across an alloc result**: `hA` replaces the `newBuf` term and
the `tstep` membership; the cells are lendable (`τ.lendCellOK`), so `noIallV τ` and `Res.zero` cell values come for
free, and every cell is defined (`iv = m`). -/
theorem stepK3_allocB {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {Rf Rs HP : Res} {xl : AllocLabel} {r : Memory × List Ts × TTh}
    (hA : AllocRes g.lbase g.n g.i mem pairs th r)
    (hT : Typed p cx th.term) (hCk : TermA4.CkW p η.wit cx th.term) (hi : FInvRB g.lbase g.n g.i ρ η th.σs (ResumeRB g.lbase g.n g.i p th.stack Rs) cx th.env Rf)
    (hE : EnvOKB p η) (htv : TvOK cx) (hm : MemInvB g (CE η) (stOf mem pairs th))
    (hH : MemHeldPB (CE η) (stOf mem pairs th) HP) (hnie : StoNIE (CE η)) (hxl : (CE η).sto xl ≠ none) (hRP : RetPw th.σs th.stack cx.ret)
    (hTyE : TyOKE g (CE η)) (hRc : RecFresh g g.i th.nalloc) (hDy : DyFr p annNew (progTgts p) η th.σs th.term) :
    StepCB p g xl (CE η) (stOf mem pairs th) th (Rf + Rs) HP r := by
  have hA0 := hA
  obtain ⟨x, nm, a, e, τ, m, us, vals, hterm, hal, hp0, rfl, hV⟩ := hA
  obtain ⟨d0, kI0, rt0, ws0, -, -, hok, hus, hlen, -⟩ := id hV
  obtain ⟨t, c₁, c', d, kI, hu, hsub, hb, hret, ⟨he, hck⟩, hsig, hev, hcl, hnm⟩ :=
    allocExt_invB hT hCk hi.1 hterm hal hV
  have htv1 := use_TvOK hu htv
  have htv' := (bind_TvOK hb htv1.1 (TermTv.extSig_tb _ _ (TermTv.ok_of_alloc hnm hok)) (TermTv.extSig_mg _ (TermTv.ok_of_alloc hnm hok))).1
  obtain ⟨rt1, ws1, R0, Rr, -, -, -, -, hi1, hle⟩ := useRB (bkG := False) hu hi hE.2.2.1
  rw [hsig] at hb
  subst hev
  have hclτ : ∀ W, cl ρ W 0 0 τ = τ := fun W => TermAllocStep.cl_lendCellOK ρ W 0 0 τ hok
  have hsubτ : ∀ (σs : List Ty) (c d : Nat), substTs σs c d τ = τ := (TermStep.Flat.lendCell_groundF τ hok).2.2.2.2.2
  have hniA : noIallV τ = true := noIallV_lendCellOK hok
  let K := ev ρ kI
  let lbl := freshLabel g.lbase g.n g.i th.nalloc
  let iv : Nat := ev ρ kI
  let ini' := bumpIni η.ini lbl iv
  let rini' := bumpIni η.rini lbl iv
  have hri' : ∀ l, η.rini l ≤ rini' l := bumpIni_le _ _ _
  let E0 := CE (η.withStoB η.sto ini' (Ri := rini'))
  let T := Ty.array (.lit K) τ
  let E' := allocE E0 lbl T
  let η' := η.withStoB E'.sto ini' (Ri := rini')
  obtain ⟨hmo, hoo, hpl, hfr, hsn, hoh, hpd, hopub, hpi, hbi, hpo⟩ := id hm
  obtain ⟨hnone, hfresh, hi0, -, hpf0⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  have hX := memHeldOn_offB hH (l := lbl) (fun h => by
    obtain ⟨⟨c0, hc0, -⟩, -⟩ := h; rw [hnone] at hc0; cases hc0)
  have hnone0 : E0.sto lbl = none := hnone
  have hx : ExtB η η' := Ext_withStoB (hSd := fun l c h h' => if e : l = lbl then e ▸ FreshLP.notDev hm.2.2.2.1.old _
      else by have h2 := h; simp only [η', E', E0, TEnv.withStoB, allocE, CE, e, ↓reduceIte] at h2; rw [h'] at h2; cases h2) (hIPd := fun l hl _ => ⟨if e : l = lbl then absurd (e ▸ hl) (FreshLP.notDev hm.2.2.2.1.old _)
      else bumpIni_other _ _ _ l e, rfl⟩) hE.2.1 (fun l c h => allocE_sub (η := E0) hnone0 h) (bumpIni_le _ _ _)
    (Ri := rini') (hRi := hri')
  let rtR : Ty := .refine (.loc .own (.array (.lit (ev ρ kI)) τ)) (.ini (.lit (ev ρ kI)))
  let R := allocBufL lbl (ev ρ kI * nWords us) vals (stOf mem pairs th)
  have hpw : R.2 = cst (.loc ⟨lbl, 0⟩ 0) := rfl
  have hi0' : η.ini lbl = 0 := hi0
  have hini : E0.ini lbl ≤ K := by
    show bumpIni η.ini lbl iv lbl ≤ K
    rw [bumpIni_self, hi0']
    exact Nat.max_le.2 ⟨Nat.zero_le _, Nat.le_refl _⟩
  have hiniE : E'.ini lbl = K := by
    show bumpIni η.ini lbl iv lbl = K
    rw [bumpIni_self, hi0']; exact Nat.zero_max _
  have hm' : MemInvB g E' R.1 :=
    memInv_allocBufLB (η := η) (s := stOf mem pairs th) (K := ev ρ kI) (e := τ) (us := us) (vals := vals) hm hus
      (allocVals_ValOfB hV)
  obtain ⟨hg, hpr, hna⟩ := TermAllocStep.allocBufL_grows lbl (ev ρ kI * nWords us) vals (stOf mem pairs th)
  have hcellR : ∀ j, j < ev ρ kI → ValOfRB E' τ (((vals.map cst).drop (j * nWords us)).take (nWords us)) Res.zero :=
    fun j hj => valOfRB_lendCell hok ((allocVals_ValOfB hV).2 E' j hj)
  have hfr' : FInvRB g.lbase g.n g.i ρ η' th.σs (ResumeRB g.lbase g.n g.i p th.stack Rs) c' ((x, rtR, [R.2]) :: th.env) (Rf + Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc))) := by
    refine bindRB hb (FInvR_extB hE.2.1 hE.2.2.1 hx (FInvR_monoB hi1 (le_of_add_le hle)))
      (RLink_ofB hx.1 hx.2.2.2.2.2.2.2.2.2.2.1) ?_ ?_
    · simp only [VRRB]
      refine ⟨⟨Or.inr ⟨⟨lbl, 0⟩, ⟨T, some η.tid⟩, _, by simp [hpw, cst, Promises.TVal.mk0],
        (show E'.sto lbl = _ from allocE_eq), ?_, .refl, by first | rfl | trivial, ?_⟩,
        (ownW_own_loc (a := ⟨lbl, 0⟩) (g := 0) (by simp [hpw, cst, Promises.TVal.mk0])).symm⟩, ?_⟩
      · first
        | exact AtOff.here (Or.inr ⟨_, _, rfl, by simp [hus]⟩)
        | (simp only [cl, clI_zero, hclτ]; exact AtOff.here (Or.inr ⟨_, _, rfl, by simp [hus]⟩))
      · intro N' e' h; left; exact ⟨by first | rfl | (simp only [cl, clI_zero, hclτ]; done) | (simp only [cl, clI_zero, hclτ]; rfl), rfl⟩
      · refine ⟨fun a ha => ?_, fun hp => hp.elim (fun hp => absurd hp (by rintro ⟨_, _, h⟩; simp [pp] at h)) (fun hq => by simp [RgnOwnE, TEnv.rgnTop, Ty.rgnLocHead] at hq)⟩
        have hav : a = ⟨lbl, 0⟩ := by simp [hpw, cst, Promises.TVal.mk0] at ha; exact ha.symm
        subst hav
        show ev ρ _ ≤ min (bumpIni η.ini lbl iv lbl) (bumpIni η.rini lbl iv lbl)
        refine Nat.le_min.2 ⟨?_, ?_⟩
        · rw [bumpIni_self]; exact Nat.le_max_right _ _
        · rw [bumpIni_self]; exact Nat.le_max_right _ _
    · refine ⟨fun us' h => by simp [rtR, accs] at h; subst h; rfl, ?_, by simp [rtR, wc, accs], ?_, ?_⟩
      · simp [rtR, skel, close, substTs, skelM, rf, hcl, hsubτ]
      · simp only [rtR, Valid]; exact Or.inr ⟨⟨lbl, 0⟩, by simp [hpw, cst, Promises.TVal.mk0]⟩
      · simp [rtR, close, substTs, lyt, anyB_zero, idxC, ofMs, modeC, hcl, hsubτ]
  let f : Nat → Msg := fun j => ⟨offs ⟨lbl, 0⟩ j, TermAllocStep.bufValL vals j, 0⟩
  have hget : ∀ t : Nat, R.1.mem[t]? = if t < (stOf mem pairs th).mem.size then (stOf mem pairs th).mem[t]?
      else if t < (stOf mem pairs th).mem.size + K * nWords us then some (f (t - (stOf mem pairs th).mem.size))
      else none := by
    intro t
    show (allocBufL lbl (K * nWords us) vals (stOf mem pairs th)).1.mem[t]? = _
    rw [TermAllocStep.allocBufL_mem]; exact fold_get f _ _ t
  have hVc : R.1.vs.coh = fun b => if b.label = lbl ∧ b.offset < K * nWords us
      then (stOf mem pairs th).mem.size + b.offset else (stOf mem pairs th).vs.coh b := rfl
  have hent : HeldEntryB E' R.1 lbl Res.zero := by
    refine HeldEntry_ownPB (vals := (List.range (K * nWords us)).map (fun j => cst (TermAllocStep.bufValL vals j)))
      allocE_eq (PromAt_privL (Priv_of allocE_eq rfl hpf0)) (fun o v hov => ?_) (Or.inr ?_)
    · obtain ⟨o, rfl⟩ : ∃ o' : Nat, o' = o := ⟨o, rfl⟩
      have ho' : o < K * nWords us := by
        have := (List.getElem?_eq_some_iff.1 hov).1; simpa using this
      rw [List.getElem?_map, List.getElem?_range ho'] at hov
      simp only [Option.map_some, Option.some.injEq] at hov; subst hov
      refine LatestS_of_latest ⟨⟨f o, ?_, by simp [f, offs], rfl, fun _ _ _ => Nat.zero_le _⟩,
        fun t m ht hm' => ?_⟩ ?_
      rotate_left 2
      · intro hp
        have hp' : R.1.vs.coh ⟨lbl, o⟩ ∈ (stOf mem pairs th).promises := by rw [← hpr]; exact hp
        have h1 := hpl _ hp'
        have e : R.1.vs.coh ⟨lbl, o⟩ = (stOf mem pairs th).mem.size + o := by rw [hVc]; simp [ho']
        rw [e] at h1; exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1)
      · rw [hVc, hget]; simp [ho']
      · obtain ⟨t, rfl⟩ : ∃ t' : Nat, t' = t := ⟨t, rfl⟩
        rw [hVc] at ht; simp [ho'] at ht
        replace ht : (stOf mem pairs th).mem.size + o < (t : Nat) := ht
        rw [hget t] at hm'
        have h0 : ¬ t < (stOf mem pairs th).mem.size := by omega
        simp only [h0, ite_false] at hm'
        split at hm'
        · simp only [Option.some.injEq] at hm'; subst hm'
          simp [f, offs]; intro h; replace h : (t : Nat) - (stOf mem pairs th).mem.size = o := h; omega
        · cases hm'
    · rw [TermAllocStep.range_map_bufValL hlen]
      refine ⟨K, τ, us, (List.range (E'.ini lbl)).map (fun _ => Res.zero), rfl, hus, hini,
        by rw [List.length_map]; exact hlen, by simp, (TermStep.sum_map_zero _).symm, fun j Rj hj hRj => ?_⟩
      rw [List.getElem?_map, List.getElem?_range hj] at hRj
      simp only [Option.map_some, Option.some.injEq] at hRj; subst hRj
      have hjK : j < K := Nat.lt_of_lt_of_le hj hini
      exact ⟨fun _ _ => rfl, fun _ => hcellR j hjK⟩
  have hX' := memHeldOn_trB (Q' := fun l' => Priv E' l' ∧ l' ≠ lbl) (E' := E') (s' := R.1) hX
    (fun l => ⟨fun ⟨⟨⟨c, hc, ho⟩, hp⟩, hne⟩ => ⟨⟨⟨c, by rw [allocE_ne hne] at hc; exact hc, ho⟩, hp⟩, hne⟩,
      fun ⟨⟨⟨c, hc, ho⟩, hp⟩, hne⟩ => ⟨⟨⟨c, by rw [allocE_ne hne]; exact hc, ho⟩, hp⟩, hne⟩⟩)
    (fun l' h => allocE_ne h.2) (fun l' h => bumpIni_other _ _ _ _ h.2) (fun l' h => bumpIni_other _ _ _ _ h.2)
    (fun _ _ => rfl) rfl rfl
    (fun l' h o w hl => LatestNP_growsAtA hg hpr h.2 hl)
    (fun h => ValOfR_monoB (η₁ := CE η) (η₂ := E') rfl rfl (fun l c h' => allocE_sub (η := E0) hnone0 h')
      (bumpIni_le _ _ _) h (hri := hri'))
  have hxne : xl ≠ lbl := fun e => hxl (by rw [e]; exact hnone)
  have hk := tyOKE_allocResB (E := CE η) (E' := E') hA0 (fun _ hl => allocE_ne hl) hTyE hRc
  refine ⟨E', Rf + Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc)) + Rs, Res.zero + HP,
    ⟨ρ, η', c', Rf + Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc)), Rs, rfl, ⟨hE.1, hx.1, hx.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.extB hx⟩, ⟨he, hck⟩, htv', hfr', rfl, by rw [hret]; exact hRP, hDy.letW hterm rfl⟩,
      hm', memHeldOn_unfocusB hX' hent (Priv_of allocE_eq rfl hpf0), fun l cl hcl => ?_,
      fun h => hxl (by rw [allocE_ne hxne] at h; exact h), ?_,
      anchStep_freshB (ext_CEB hx) (bumpIf_nb hterm (hop := by intro _ _ _ h; cases h) _) (fun _ hl => allocE_ne hl) hpf0
        (fun _ hl => bumpIni_other _ _ _ _ hl) hnone (Priv_of allocE_eq rfl hpf0)
        (fun _ hl => by first | rfl | exact bumpIni_other _ _ _ _ hl)
        (fun h => bumpIni_rle h _), hk.1, hk.2⟩
  · by_cases hl : l = lbl
    · subst hl; rw [allocE_eq] at hcl; cases hcl
      first | exact hniA | simpa [noIallV, T] using hniA
    · rw [allocE_ne hl] at hcl; exact hnie l cl hcl
  · have h2 : Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc)) (.own xl) = 0 := by simp [Res.one]; exact hxne
    simp only [Res.add_apply, Res.zero_apply]
    omega
end
end TermOwnK3.Flat

namespace TermOwnX2.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat TermCut.Flat TermTyped.Flat TermBlkZ.Flat TermInterf.Flat TermPubW.Flat TermOwnX2.Flat TermOwnHeldQ.Flat TermOwnK1.Flat TermOwnK2.Flat TermOwnK3.Flat TermOwnK4.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermCert TermSound TermMem TermFul TermStep TermGlob
  TermCut TermSys TermTyped TermMain TermOwnHeldQ
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- The non-promise messages of an alloc result lie where `WrLocG` says (`TermTyped.allocWL`). -/
theorem wrLocG_allocRes {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) (E E' : TEnv) :
    WrLocG g E E' (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) := by
  refine ⟨?_, fun Eu => TermTyped.allocWL hA Eu E E'⟩
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, rfl, -⟩ := hA
  exact (TermAllocStep.allocBufL_grows _ _ _ _).1.1

/-- (Lend) **An alloc move keeps `OwnXLeB`**: `stepK3_allocB` at the move's `AllocRes`, closed as in
`ownXStepL_ofB` (the `WrLocG` hypothesis from `wrLocG_allocRes`; an alloc keeps the records, `gOf_alloc`). -/
theorem ownXLe_allocB {p : Prog} {k : Promises.Knobs} {arch : Arch} {E0 : TEnv} {i : Nat} {x : AllocLabel} {n : Nat}
    {c c' : Cfg} (h : OwnXLeB p k arch E0 i x n c) (hs : AllocMove c i c') : OwnXLeB p k arch E0 i x n c' := by
  have hg := TermAllocTOut.gOf_alloc (p := p) (k := k) (arch := arch) hs i
  obtain ⟨th1, th', hth1, hth', hAR⟩ := hs.res
  obtain ⟨th, E, Tot, HP, hth, hT, hm, hP, hb, hni, hsx, hle, hx0, hA, hTy, hRc, hZ, hR⟩ := h
  rw [hth] at hth1; cases hth1
  obtain ⟨ρ, η, cx, Rf, Rs, rfl, hE, hTk, htv, hi, rfl, hRP, hDy⟩ := hT
  obtain ⟨E', Tot', HP', h1, h2, h3, h0, h4, h5, h6, h7, h8⟩ :=
    TermOwnK3.Flat.stepK3_allocB (g := gOf p k arch c i) hAR hTk.1 hTk.2 hi hE htv hm hP hni hsx hRP hTy hRc hDy
  obtain ⟨hx', hA'⟩ := h6.1 E0 hx0 hA hm.2.2.2.1.old h2 (fun _ => wrLocG_allocRes hAR _ _)
  rw [TermAllocTOut.tysUpd_alloc hAR] at h7 h8
  have hl' : c'.lbase = c.lbase ∧ c'.boxFence = c.boxFence := by
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, rfl, -⟩ := hs; exact ⟨rfl, rfl⟩
  refine ⟨th', E', Tot', HP', hth', (by rw [hl'.1]; exact h1), (by rw [hg]; exact h2), h3, (by rw [hg]; exact hb), h0, h4,
    by omega, hx', hA', (by rw [hg]; exact h7), (by rw [hg]; exact h8), fun hn0 => ?_, fun h => h6.2.2 (hR h)⟩
  subst hn0
  have hR0 : Rf (.own x) = 0 := by simp only [Res.add_apply] at hle; omega
  rcases h6.2.1 x hsx with h9 | h9
  · exact Nat.le_trans h9 (hZ rfl)
  · exact absurd h9 (not_bufInitL_ofB hE hTk.1 hi hR0)
end
end TermOwnX2.Flat
