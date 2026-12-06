import WeakCore.TermFootNF
import WeakCore.TermPtrRtsDefs

/-! # TermFootDevA (R2, DevQ): the `devNew` producers with `FootNCE` and clause (1) of `FootBP`

Copies of `TermStep.tstepMC_devNew` (credited) and `TermStep.tstepM_devNewA` (uncredited) whose
witness carries `FootNCE (CE η) E' r` and `DevB1` (clause (1) of `FootBP`, widened in R2 by its
third disjunct `E'.pfr l ≠ none`).  The fresh label `devNew` allocates is published in the same
step: the witness sets `pfr` at it (`TermStep.tstepMC_devNew`, `hpf2`: `pubEnvAt … pubP`), so a
word of the new binding naming it meets the third disjunct.  `FootNCE` holds by `footNC_alloc` at
`allocE` (the witness keeps `allocE`'s `sto`).  Proofs verbatim but for the inserted proofs.
-/

namespace TermFootDevA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermPlant TermFootNC
  TermFootNP TermFootNF TermPtrRts
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-- Clause (1) of `FootBP` (`TermFootBP0.FootB1`, definitionally): a counted word of the result
environment naming a label the step allocates is in an old binding, names a box of `E'`, or names a
cell `E'` publishes. -/
def DevB1 (g : G) (n : Nat) (env : Env) (r : Memory × List Ts × TTh) (E' : TEnv) : Prop :=
  ∀ l, FreshIn g n r.2.2.nalloc l → ∀ b ∈ r.2.2.env, ∀ w ∈ pubWords b.2.1 b.2.2, Names l w →
    E'.box l ≠ none ∨ b ∈ env ∨ E'.pfr l ≠ none

theorem devB1_nalloc {g : G} {n : Nat} {env : Env} {r : Memory × List Ts × TTh} {E' : TEnv}
    (h : r.2.2.nalloc ≤ n) : DevB1 g n env r E' := by
  intro l ⟨j, h1, h2, _⟩
  exact absurd (Nat.lt_of_lt_of_le h2 h) (Nat.not_lt_of_le h1)

/-- One new binding and one allocated label, published by the witness. -/
theorem devB1_dev {g : G} {n : Nat} {env : Env} {r : Memory × List Ts × TTh} {E' : TEnv}
    {b0 : String × Ty × List Word} (henv : r.2.2.env = b0 :: env) (hn : r.2.2.nalloc ≤ n + 1)
    (hp : E'.pfr (freshLabel g.lbase g.n g.i n) ≠ none) : DevB1 g n env r E' := by
  intro l hl b hb _ _ _
  rw [henv] at hb
  rcases List.mem_cons.1 hb with _ | hb
  · obtain ⟨j, h1, h2, rfl⟩ := hl
    have hj : j = n := by omega
    subst hj
    exact .inr (.inr hp)
  · exact .inr (.inl hb)

/-- `FootNCE` reads only the witness's `sto`. -/
theorem footNC_stoEq {E E1 E2 : TEnv} {r : Memory × List Ts × TTh} (h : FootNCE E E1 r)
    (he : ∀ l, E2.sto l = E1.sto l) : FootNCE E E2 r :=
  ⟨fun q hq m0 cl h0 h1 h2 => h.1 q hq m0 cl h0 (by rw [← he]; exact h1) h2,
   fun v mv cl o h0 h1 h2 h3 h4 h5 => h.2 v mv cl o h0 h1 (by rw [← he]; exact h2) h3 h4 h5⟩

/-- `TermStep.ThInvMO` with `Q` on the witness. -/
def ThInvMOF (Q : TEnv → Prop) (p : Prog) (g : G) (E0 : TEnv) (s : St) (S0 : AllocLabel → List Res) (mem : Memory)
    (pairs : List Ts) (th : TTh) (Tot H : Res) : Prop :=
  ∃ E, Q E ∧ EFoot g E0 E s (stOf mem pairs th) ∧ SeenOK E0 E Tot H ∧ BoxNewV E0 E s th ∧ ThInvRE p E th Tot ∧
    MemInv g E (stOf mem pairs th) ∧ MemHeldK E0 s S0 E (stOf mem pairs th) H ∧ CrKeep E0 E s (stOf mem pairs th)

/-- `TermStep.mc_ofKFO` keeping `Q` on the witness. -/
theorem mc_ofKFOQF {Q : TEnv → Prop} {Sp : AllocLabel → List Res} {p : Prog} {g : G} {mem mem' : Memory}
    {pairs pairs' : List Ts} {th th' : TTh} {η : TEnv} {Tot H' Rf Rs H F : Res} {cr db : Ts → Res}
    (hm : MemInv g (CE η) (stOf mem pairs th)) (hC : PromCr (CE η) (stOf mem pairs th) cr db)
    (hK : ThInvMOF Q p g (CE η) (stOf mem pairs th) Sp mem' pairs' th' Tot H')
    (hms : MintStepN g η (stOf mem pairs th) (stOf mem' pairs' th') .zero F) (hle : Tot + H' ≤ Rf + Rs + H + F) :
    ∃ Tot H' C F, ThInvMCFSQ Q p g (CE η) (stOf mem pairs th) Sp mem' pairs' th' Tot H' cr db ∧
      MintStepN g η (stOf mem pairs th) (stOf mem' pairs' th') C F ∧
      Tot + H' + pSum (stOf mem' pairs' th') cr + pSum (stOf mem pairs th) db + C ≤
        Rf + Rs + H + pSum (stOf mem pairs th) cr + pSum (stOf mem' pairs' th') db + F := by
  obtain ⟨E, hq, hF, hSO, hBV, hT, hm', hH', hk⟩ := hK
  obtain ⟨hC', e1, e2⟩ := CrKeep_pack (MemInv_promLt hm) (MemInv_nodup hm) hk cr db hC
  refine ⟨Tot, H', .zero, F, ⟨E, hq, hF, hSO, hBV, hT, hm', hH', hC'⟩, hms, ?_⟩
  rw [e1, e2]
  intro k
  have h1 := hle k
  simp only [Res.add_apply, Res.zero_apply] at h1 ⊢
  omega

/-- `TermStep.mc_keep` keeping `Q` on the (unchanged) witness. -/
theorem mc_keepQF {Q : TEnv → Prop} {Sp : AllocLabel → List Res} {p : Prog} {g : G} {mem mem' : Memory}
    {pairs pairs' : List Ts} {th th' : TTh} {η : TEnv} {Tot Rf Rs H C F : Res} {cr db : Ts → Res}
    (hT : ThInvRE p (CE η) th' Tot) (hm' : MemInv g (CE η) (stOf mem' pairs' th'))
    (e1 : (stOf mem' pairs' th').mem = (stOf mem pairs th).mem)
    (e2 : (stOf mem' pairs' th').promises = (stOf mem pairs th).promises)
    (hH : MemHeldL (CE η) (stOf mem pairs th) H Sp) (hC : PromCr (CE η) (stOf mem pairs th) cr db)
    (hM : MintStepN g η (stOf mem pairs th) (stOf mem' pairs' th') C F) (hle : Tot + C ≤ Rf + Rs + F)
    (hq : Q (CE η)) :
    ∃ Tot H' C F, ThInvMCFSQ Q p g (CE η) (stOf mem pairs th) Sp mem' pairs' th' Tot H' cr db ∧
      MintStepN g η (stOf mem pairs th) (stOf mem' pairs' th') C F ∧
      Tot + H' + pSum (stOf mem' pairs' th') cr + pSum (stOf mem pairs th) db + C ≤
        Rf + Rs + H + pSum (stOf mem pairs th) cr + pSum (stOf mem' pairs' th') db + F := by
  refine ⟨Tot, H, C, F, ⟨CE η, hq, EFoot_refl, (by seenT), (by boxT), hT, hm', MemHeldK_eqs hH e1 e2, PromCr_eqs hC e1 e2⟩, hM, ?_⟩
  rw [pSum_eqp cr e2, pSum_eqp db e2]
  intro k
  have h1 := hle k
  simp only [Res.add_apply] at h1 ⊢
  omega

/-- **(DevQ) `TermStep.tstepMC_devNew` with `FootNCE` and `DevB1` on the witness** (R2).  The success
witness keeps `allocE`'s `sto` (`footNC_alloc`) and sets `pfr` at the fresh label (`hpf2`, `pubP`), so the
new binding's word meets `DevB1`'s third disjunct; the `null` result keeps the count (`devB1_nalloc`). -/
theorem tstepMC_devNewF {Sp : AllocLabel → List Res} {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {x : String} {hd : At} {len : Option At} {τ : Ty} {e : Expr}
    {Rf Rs H : Res} {cr db : Ts → Res}
    (hterm : th.term = .let_ x (.devNew hd len τ) e) (hP : ProgT p) (hn : 0 < g.n)
    (hT : Typed p cx th.term) (hCk : TermA4.CkW p η.wit cx th.term) (hi : FInvR ρ η th.σs (ResumeR p th.stack Rs) cx th.env Rf)
    (hE : EnvOK p η) (htv : TvOK cx) (hm : MemInv g (CE η) (stOf mem pairs th))
    (hH : MemHeldL (CE η) (stOf mem pairs th) H Sp) (hC : PromCr (CE η) (stOf mem pairs th) cr db)
    (hfo : FpOK (CE η) (stOf mem pairs th)) (hfpD : ∀ t, t ∈ (CE η).fp → t ∉ (stOf mem pairs th).promises) (hz0f : (Rf + Rs + H) (.own (freshLabel g.lbase g.n g.i th.nalloc)) = 0)
    (hRP : RetPw th.σs th.stack cx.ret) (hPS : PwSkel) (hDy : DyFr p annNew (progTgts p) η th.σs th.term) :
    tstep g mem pairs th ≠ [] ∧ ∀ r ∈ tstep g mem pairs th, ∃ Tot H' C F,
      ThInvMCFSQ (fun E' => FootNCE (CE η) E' r ∧ DevB1 g th.nalloc th.env r E') p g (CE η) (stOf mem pairs th) Sp r.1 r.2.1 r.2.2 Tot H' cr db ∧ MintStepN g η (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) C F ∧
      Tot + H' + pSum (stOf r.1 r.2.1 r.2.2) cr + pSum (stOf mem pairs th) db + C ≤
        Rf + Rs + H + pSum (stOf mem pairs th) cr + pSum (stOf r.1 r.2.1 r.2.2) db + F := by
  rw [hterm] at hT hCk
  cases hT with
  | let_ hop he =>
  rename_i c'
  obtain ⟨c', -, hop, he, hck, -⟩ := TermA4.CkW_let hCk
  have htv' := OpT_TvOK hP hop htv
  have hRk := OpT_retSk hop
  cases hop with
  | devNew _ hdc hb =>
  obtain ⟨haf, hzb, -, -, hcl, hmg, hni, hcp, hno, hdr, hwt, ⟨us, hus⟩, -, -⟩ := devZ_ty τ hdc
  obtain ⟨zs, hzs, hwc, hzv⟩ := zp _ τ (Nat.lt_succ_self _) [] [] haf knone_nil hzb
  have hnw : nWords us = zs.length := by
    simp only [wc, hus, Option.map_some, Option.some.injEq] at hwc; exact hwc
  have hlen : (zs.map cst).length = nWords us := by rw [List.length_map, hnw]
  have hwcT : wc τ = some (nWords us) := by rw [hnw]; exact hwc
  have hacc : accs τ ≠ none := by rw [hus]; simp
  have key : ∀ r ∈ tstep g mem pairs th,
      r = ((stOf mem pairs th).mem, (stOf mem pairs th).pairs,
        withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst .null]) :: th.env } (stOf mem pairs th)) ∨
      ∃ s' pw, (s', pw) ∈ alloc g.k g.arch (freshLabel g.lbase g.n g.i th.nalloc) us (zs.map cst) (stOf mem pairs th) ∧
        r = ((fenceS s' .st).mem, (fenceS s' .st).pairs,
          withS { th with term := e, env := (x, .ptrOpt .dev τ, [pw]) :: th.env } (fenceS s' .st)) := by
    intro r hr
    simp only [tstep, hterm, evalOp, hus, hzs, List.map_cons, List.mem_cons, List.map_map, List.mem_map,
      Function.comp_def] at hr
    rcases hr with rfl | ⟨⟨s3, pw⟩, hal, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨s3, pw, hal, rfl⟩
  refine ⟨by simp [tstep, hterm, evalOp, hus, hzs], fun r hr => ?_⟩
  rcases key r hr with rfl | ⟨s', pw, hal, rfl⟩
  · -- creation fails: `null`, nothing changes
    have hvr : VRR ρ η (.ptrOpt .dev τ) (shp (.ptrOpt .dev τ)) [cst .null] .zero := by
      simp only [VRR]; exact ⟨Or.inl rfl, (ownW_dev _).symm⟩
    have hfr0 := bindR hb hi (RLink_of hE.2.1 hE.2.2.1) hvr (Lay_devNew hdc (.inl rfl))
    rw [Res.add_zero] at hfr0
    refine mc_keepQF (C := .zero) (F := .zero) ⟨ρ, η, c', Rf, Rs, rfl, hE, ⟨he, hck⟩, htv', by simpa [withS] using hfr0, rfl, retPw_skel hPS hRP (skel_subst_eq hRk th.σs 0 0 0), hDy.letW hterm rfl⟩
      (by rw [stOf_withS]; exact hm) (by rw [stOf_withS]) (by rw [stOf_withS]) hH hC .none ?_
      ⟨footNC_sto fun _ => rfl, devB1_nalloc (Nat.le_refl _)⟩
    first | exact Res.le_refl _ | (rw [Res.add_zero, Res.add_zero]; exact Res.le_refl _)
  -- creation succeeds
  obtain ⟨-, -, hpl, hfr, hsn, -, -, -, -, -, -⟩ := id hm
  obtain ⟨hnone, hfresh, hini0, -, hpf0⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  have hpf0' : η.pfr (freshLabel g.lbase g.n g.i th.nalloc) = none := hpf0
  obtain ⟨hg, hsubl, hna, -, hful⟩ := alloc_growsP hpl ⟨s', pw⟩ hal
  obtain ⟨hla1, -⟩ := alloc_latP (k := g.k) (arch := g.arch) (us := us) (ws := zs.map cst) hpl (MemInv_nodup hm)
    ⟨s', pw⟩ hal
  simp only at hg hsubl hna hful hla1
  have hval : ValOf (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ) τ
      ((zs.map cst).map (bumpW (stOf mem pairs th).vs.vRelSt)) :=
    ValOf_mono (η₁ := CE η) (η₂ := allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ)
      rfl rfl (fun l c h => allocE_sub hnone h) (fun _ => Nat.le_refl _)
      (EnvVal.store (η := CE η) ⟨(hzv _ (map_val_cst zs)).2 _ _ (agree_nil _), (hzv _ (map_val_cst zs)).1⟩ hsn)
  have hm1 := memInv_alloc hn hm hwcT hlen hval hal
  have hpw : pw = cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0) := (alloc_unf hal).choose_spec.2.1
  subst hpw
  have hx : Ext η (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) :=
    Ext_withSto hE.2.1 (fun l c h => allocE_sub (η := CE η) hnone h) (fun _ => Nat.le_refl _)
      (hSd := fun l c h h' => if e : l = (freshLabel g.lbase g.n g.i th.nalloc) then e ▸ FreshLP.notDev hfr _
        else by have h2 := h; simp only [allocE, CE, e, ↓reduceIte] at h2; rw [h'] at h2; cases h2)
  have hE1 : EnvOK p (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) :=
    ⟨hE.1, hx.1, hx.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.ext hx⟩
  have hsto1 : (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto).sto (freshLabel g.lbase g.n g.i th.nalloc) = some ⟨τ, some η.tid⟩ := by
    simp [TEnv.withSto, allocE, CE]
  have hnh : NoHold (CE (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto)) s' (freshLabel g.lbase g.n g.i th.nalloc) := by
    have hw : ∀ u, ¬ HoldW (CE (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto)) s' (freshLabel g.lbase g.n g.i th.nalloc) u := by
      rintro u ⟨t, -, m, -, hml, -, -, hnw⟩
      refine hnw fun c N e0 us0 h1 h2 _ => ?_
      rw [hml] at h1
      have h3 : c = ⟨τ, some η.tid⟩ := Option.some.inj (h1.symm.trans hsto1)
      subst h3
      exact absurd h2 (devZ_notArr hdc _ _)
    refine ⟨fun f hf => absurd (hf.symm.trans hpf0) (by simp), .inr ?_, fun _ => hw⟩
    show η.ini (freshLabel g.lbase g.n g.i th.nalloc) ≤ _
    rw [show η.ini (freshLabel g.lbase g.n g.i th.nalloc) = 0 from hini0]; exact Nat.zero_le _
  have hF : (∀ b S, SegOf τ b S → accs S ≠ none → TearOK S) ∧ Ty.coupledOKIn [] τ = true ∧
      Ty.noOwnIn [] τ = true ∧ TermC1.drf1 τ = true := by
    refine ⟨fun b S hseg _ => ?_, hcp, hno, hdr⟩
    obtain ⟨-, rfl⟩ := SegOf_lay hacc hseg
    exact TearOK_of_cpl hcp
  have hx2 := Ext_withSto (η := (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto)) hE1.2.1
    (fun _ _ h => h) (fun _ => Nat.le_refl _)
    (pubP_mono (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr)
    (S := pubS (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc))
    (fun _ h => Or.inr h) (Bx := (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto).box)
    (Rd := η.rid) (hR := Nat.le_refl _)
    (hIPd := fun l _ hs => ⟨rfl, pubP_ne (fun e => by rw [e, hsto1] at hs; cases hs)⟩)
  have hm2 : MemInv g (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) (fenceS s' .st) :=
    MemInv_publish (E := CE (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto))
      (E' := (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)))
      (hF := PubWin_of_NoHold hm1 hsto1 rfl hnh) hm1 hsto1 rfl rfl rfl rfl rfl rfl rfl rfl hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
  have hx3 := Ext_trans hx hx2
  -- the new environment at the fresh label
  have hsto2 : (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)).sto (freshLabel g.lbase g.n g.i th.nalloc) = some ⟨τ, some η.tid⟩ := by simp [pubEnvAt, TEnv.withSto, allocE, CE]
  have hpf2 : (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)).pfr (freshLabel g.lbase g.n g.i th.nalloc) = some s'.vs.vWr := by simp [pubEnvAt, TEnv.withSto, CE, pubP, hpf0']
  have hnv2 : ∀ o, ¬ VisU (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) ⟨(freshLabel g.lbase g.n g.i th.nalloc), o⟩ := fun o => not_VisU_dev (c := ⟨τ, some η.tid⟩) hsto2 hdc
  have hnq2 : ∀ o, ¬ PredU (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) ⟨(freshLabel g.lbase g.n g.i th.nalloc), o⟩ := fun o => not_PredU_dev (c := ⟨τ, some η.tid⟩) hsto2 hdc
  -- the footprint
  have hEF : EFoot g (CE η) (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) (stOf mem pairs th) (fenceS s' .st) :=
    EFoot_devNew (V := s'.vs.vWr) (s := stOf mem pairs th) (s' := fenceS s' .st) (T := τ) (hini0 := rfl) (hvw2 := Nat.le_refl _) (hnA := hdc) rfl rfl
      (by show (stOf mem pairs th).nalloc < s'.nalloc; rw [hna]; exact Nat.lt_succ_self _) rfl hnone hpf0
      (fun l => by by_cases h : l = (freshLabel g.lbase g.n g.i th.nalloc) <;> simp [h, pubEnvAt, TEnv.withSto, CE, allocE, stOf])
      ⟨⟨(devZ_ty τ hdc).2.2.2.1, hcl⟩, hmg, hni, hwt⟩
      (show UndefAtT (fenceS s' .st).mem _ _ from alloc_undefT (s' := s') hal hwcT)
      (show NewAtT (stOf mem pairs th).mem.size (fenceS s' .st).mem _ _ from alloc_newT (s' := s') hal hwcT) rfl
      (fun _ => ⟨Nat.le_refl _, .inl rfl⟩)
      (fun l => by
        by_cases h : l = (freshLabel g.lbase g.n g.i th.nalloc)
        · subst h; simp [pubEnvAt, TEnv.withSto, CE, pubP, stOf]; rw [show η.pfr _ = none from hpf0]; rfl
        · simp [h, pubEnvAt, TEnv.withSto, CE, pubP, stOf])
      (Nat.le_refl _) (fun _ => Iff.rfl) rfl (fun _ => Nat.le_refl _) (fun h => h) (RiniW_of_eq rfl) (fun _ => .inl rfl) rfl
  -- the frame
  have hvr2 : VRR ρ (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid) (.ptrOpt .dev τ) (shp (.ptrOpt .dev τ)) [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)] .zero := by
    simp only [VRR]
    refine ⟨Or.inr ⟨⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩, ⟨τ, some η.tid⟩, by simp [cst, Promises.TVal.mk0], rfl,
      by simp [pubEnvAt, TEnv.withSto, allocE, CE], by rw [hcl]; exact .refl, ⟨s'.vs.vWr, ?_, .inl (.inl rfl)⟩, Or.inl hacc⟩,
      (ownW_dev _).symm⟩
    simp [pubEnvAt, TEnv.withSto, CE, pubP]; rw [show η.pfr _ = none from hpf0]; rfl
  have hfrR : FInvR ρ (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid) th.σs (ResumeR p th.stack Rs) c'
      ((x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env) Rf := by
    have h := bindR hb (FInvR_ext hE.2.1 hE.2.2.1 hx3 hi) (RLink_of hx3.1 hx3.2.2.2.2.2.2.2.2.2.2.1) hvr2
      (Lay_devNew hdc (.inr ⟨⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩, by simp [cst, Promises.TVal.mk0]⟩))
    rw [Res.add_zero] at h; exact h
  have hTR : ThInvRE p (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env }
      (fenceS s' .st)) (Rf + Rs) :=
    ⟨ρ, (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid), c', Rf, Rs, rfl, ⟨hE.1, hx3.1, hx3.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.ext hx3⟩,
      TypedK_wit hx3 ⟨he, hck⟩, htv', hfrR, rfl, retPw_skel hPS hRP (skel_subst_eq hRk th.σs 0 0 0), hDy.letW hterm rfl⟩
  -- memory's holding: the new cell's entry is empty
  obtain ⟨R0, H0, hHe, hent0, hX⟩ := MemHeldL_focusE hH (freshLabel g.lbase g.n g.i th.nalloc)
  have hR0 : R0 = .zero := hent0.1 hnone
  obtain ⟨zs', hzs', -, hzvR⟩ := zpR _ τ (Nat.lt_succ_self _) [] [] haf knone_nil hzb
  rw [hzs] at hzs'; cases hzs'
  have hpick : ∀ o v, (zs.map cst)[o]? = some v →
      ∃ w, WLe1 v w ∧ LatestNP s'.mem (s'.promises ++ (CE η).fp) ⟨(freshLabel g.lbase g.n g.i th.nalloc), o⟩ w := by
    intro o v hov
    have ho : o < nWords us := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hov).1
    obtain ⟨w, h1, h2⟩ := LatestP_NPF (hla1 o v ho hov) (fun m hm' hl hF => by
      have hlt := hfo.1 _ hF
      have hm'' : (stOf mem pairs th).mem[s'.vs.coh ⟨(freshLabel g.lbase g.n g.i th.nalloc), o⟩]? = some m := by rw [← hg.2.1 _ hlt]; exact hm'
      exact hfpD _ hF (hfresh _ m hm'' (by rw [hl])))
    exact ⟨w, ⟨h1.1, fun a g hv => Nat.le_trans (Nat.le_max_left _ _) (h1.2 a g hv)⟩, h2⟩
  obtain ⟨vals, hwl, hvl⟩ := exists_WLe_pick (zs.map cst) hpick
  have hent : HeldEntry (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) (fenceS s' .st) (freshLabel g.lbase g.n g.i th.nalloc) .zero := by
    refine ⟨fun h => (by rw [hsto2] at h), fun c hc => ?_⟩
    rw [hsto2] at hc; cases hc
    refine ⟨vals, fun o w hw' => ?_, CellOKR_up hwl (.inl ⟨by rw [hlen]; exact hwcT,
      ⟨(hzvR _ (map_val_cst zs)).2 _ _ (agree_nil _), (hzvR _ (map_val_cst zs)).1⟩⟩)⟩
    rw [PromAt_nword (hnv2 o) (hnq2 o), FpAt_vis (a := ⟨(freshLabel g.lbase g.n g.i th.nalloc), o⟩) (Vis_pfr hpf2)]
    exact hvl o w hw'
  have hX' : MemHeldXL (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) (fenceS s' .st) (freshLabel g.lbase g.n g.i th.nalloc) H0 Sp :=
    MemHeldXL_tr hX (fun l' hl' => by simp [pubEnvAt, TEnv.withSto, allocE, CE, hl']) (fun _ _ => rfl)
      (fun l' hl' o w h => LatestNP_growsAtF hg (fun t h => hsubl.subset h) hful hl' h)
      (fun h => ValOfR_mono (η₁ := CE η) (η₂ := (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid))) rfl rfl (fun l c h' => allocE_sub (η := CE η) hnone h')
        (fun _ => Nat.le_refl _) h (hP := pubP_mono (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr))
      (hpf := fun l' hl' => pubP_ne hl')
  -- the credits
  have hCK : CrKeep (CE η) (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) (stOf mem pairs th) (fenceS s' .st) := by
    refine ⟨hsubl, hg.1, hg.2.1, fun t m _ _ => ?_, fun t m ht hn' hm' => ?_⟩
    · by_cases hl : m.loc.label = (freshLabel g.lbase g.n g.i th.nalloc)
      · exact ResEqv_nvis (not_VisD_none (by rw [hl]; exact hnone))
          (not_VisD_dev (c := ⟨τ, some η.tid⟩) (by rw [hl]; exact hsto2) hdc)
      · exact ResEqv_congr (by simp [pubEnvAt, TEnv.withSto, allocE, CE, hl]) rfl (pubP_ne hl) rfl
    · obtain ⟨m1, hm1, hl⟩ := hful t ht hn'
      rw [hm'] at hm1; cases hm1
      exact not_VisD_none (by rw [hl]; exact hnone)
  -- (Dev) the fresh cell is newly seen: its own key is gone (`hz0f`)
  have hSO : SeenOK (CE η) (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) (Rf + Rs) (.zero + H0) := by
    intro l hl hn _
    rcases hl with rfl | h
    · rw [hHe, hR0] at hz0f
      simp only [Res.add_apply, Res.zero_apply] at hz0f ⊢
      exact ⟨by omega, by omega⟩
    · exact absurd h hn
  -- (DevQ) the witness keeps `allocE`'s `sto` and publishes the fresh label (`hpf2`)
  have hNC : FootNCE (CE η) (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) ((fenceS s' .st).mem, (fenceS s' .st).pairs, (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))) :=
    footNC_stoEq (show FootNCE (CE η) (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ) ((fenceS s' .st).mem, (fenceS s' .st).pairs, (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))) from
      footNC_alloc (E := CE η) (s' := s') (th' := (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))) hal hus hfresh hm.2.2.2.2.2.2.2.2.2.2 hm.1.2.2 rfl)
      (fun l => by simp [pubEnvAt, TEnv.withSto, CE, allocE])
  have hB1 : DevB1 g th.nalloc th.env ((fenceS s' .st).mem, (fenceS s' .st).pairs, (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))) (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) :=
    devB1_dev rfl (by show s'.nalloc ≤ th.nalloc + 1; exact Nat.le_of_eq hna) (by rw [hpf2]; exact Option.some_ne_none _)
  have hK : ThInvMOF (fun E' => FootNCE (CE η) E' ((fenceS s' .st).mem, (fenceS s' .st).pairs, (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))) ∧ DevB1 g th.nalloc th.env ((fenceS s' .st).mem, (fenceS s' .st).pairs, (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))) E') p g (CE η) (stOf mem pairs th) Sp (fenceS s' .st).mem (fenceS s' .st).pairs
      (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))
      (Rf + Rs) (.zero + H0) := by
    unfold ThInvMOF
    rw [stOf_withS]
    exact ⟨(CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)), ⟨hNC, hB1⟩, hEF, hSO, BoxNewV_of_box (fun _ => rfl), hTR, hm2,
      MemHeldK_unfocus hX' hent (fun o h => h.1 hpf0), hCK⟩
  have hms : MintStepN g η (stOf mem pairs th) (stOf (fenceS s' .st).mem (fenceS s' .st).pairs
      (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st)))
      .zero .zero := .none
  refine mc_ofKFOQF hm hC hK hms ?_
  rw [hHe, hR0]
  intro k
  simp only [Res.add_apply, Res.zero_apply]
  omega
  -- (Dev arrays, R4b A) creation with a length `l` of index `j`: GS_MCARM_r0's arm of `tstepMC_devNew` with
  -- `FootNCE ∧ DevB1` on the witness, as this theorem's one-cell arm: `null` keeps `CE η` (`footNC_sto`,
  -- `devB1_nalloc`); on success the witness `CE E2` keeps `allocE`'s `sto` at `allocBuf` (`footNC_ofLocS`,
  -- `locNC_allocBuf`, as GS_ARMF_r0) and publishes the fresh label (`devB1_dev`, `hpf2`).
  | devNewArr _ hdc hint hb =>
  rename_i j _
  obtain ⟨haf, hzb, -, -, hcl, -, -, -, -, -, hwt, ⟨us, hus⟩, -, -⟩ := devZ_ty τ hdc
  obtain ⟨zs, hzs, -, -⟩ := zp _ τ (Nat.lt_succ_self _) [] [] haf knone_nil hzb
  have hacc : accs τ ≠ none := by rw [hus]; simp
  obtain ⟨ti, hpi, hti⟩ := hint
  obtain ⟨rti, wsi, hei, hvi, -⟩ := peek_VR hi.1.2.1 hpi
  have hK : numOf wsi = some (ev ρ j) := numOf_of_num (VR_intS hti hvi)
  have key := tstep_devNewArr_key (g := g) (mem := mem) (pairs := pairs) hterm hei hK hus hzs
  rw [key]
  refine ⟨by simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · -- creation fails: `null` at `Ptr? dev (Array K τ)`, nothing changes
    have hvr : VRR ρ η (.ptrOpt .dev (.array j τ)) (shp (.ptrOpt .dev (.array (.lit (ev ρ j)) τ))) [cst .null] .zero := by
      simp only [VRR]; exact ⟨Or.inl rfl, (ownW_dev _).symm⟩
    have hfr0 := bindR hb hi (RLink_of hE.2.1 hE.2.2.1) hvr (Lay_devNewArr hdc (.inl rfl))
    rw [Res.add_zero] at hfr0
    refine mc_keepQF (C := .zero) (F := .zero) ⟨ρ, η, c', Rf, Rs, rfl, hE, ⟨he, hck⟩, htv', by simpa [withS] using hfr0, rfl,
        retPw_skel hPS hRP (skel_subst_eq hRk th.σs 0 0 0), hDy.letW hterm rfl⟩
      (by rw [stOf_withS]; exact hm) (by rw [stOf_withS]) (by rw [stOf_withS]) hH hC .none ?_
      ⟨footNC_sto fun _ => rfl, devB1_nalloc (Nat.le_refl _)⟩
    first | exact Res.le_refl _ | (rw [Res.add_zero, Res.add_zero]; exact Res.le_refl _)
  -- creation succeeds: the view, MemInv and the footprint (`EFoot` = `EFootB wrapTop`) from `devNewArr_post`
  obtain ⟨-, -, -, hfr, -, -, -, -, -, -, -⟩ := id hm
  obtain ⟨hnone, hfresh, hini0, hrini0, hpf0⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  obtain ⟨hx, hE2, hm2, hEF, hs2, hso, hKi, -, hpf2, hse2, hA2, hna2⟩ :=
    devNewArr_post (W := fun T => TermA4.wrapTop T = true) (K := ev ρ j) hn hE hm hdc hus hzs
      (by first | exact hwt | simpa [TermA4.wrapTop, TermA4.wrapTopE] using hwt)
      (freshLabel g.lbase g.n g.i th.nalloc) rfl
  obtain ⟨hg, hpr, -⟩ := allocBuf_grows (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs)
    (stOf mem pairs th)
  -- (D2FIX_FDA_r2) the fresh label and the view `devArrPub …` are spelled out: no `set` without Mathlib
  -- the cells off `(freshLabel g.lbase g.n g.i th.nalloc)` are unchanged (devNewArr_post; bumpIni/pubP off the label)
  have hstone : ∀ l, l ≠ (freshLabel g.lbase g.n g.i th.nalloc) → (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)).sto l = (CE η).sto l := fun l hl => hso l hl
  have hinine : ∀ l, l ≠ (freshLabel g.lbase g.n g.i th.nalloc) → (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)).ini l = (CE η).ini l := fun l hl => by
    simp [CE, devArrPub, pubEnvAt, devArrEnv, TEnv.withSto, bumpIni, hl]
  have hrine : ∀ l, l ≠ (freshLabel g.lbase g.n g.i th.nalloc) → (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)).rini l = (CE η).rini l := fun l hl => by
    simp [CE, devArrPub, pubEnvAt, devArrEnv, TEnv.withSto, bumpIni, hl]
  have hpfne : ∀ l, l ≠ (freshLabel g.lbase g.n g.i th.nalloc) → (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)).pfr l = (CE η).pfr l := fun l hl => by
    first | (simp [CE, devArrPub, pubEnvAt, devArrEnv, TEnv.withSto, allocE, hl]; done) | exact pubP_ne hl
  have hle : (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)).ini (freshLabel g.lbase g.n g.i th.nalloc) ≤ (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)).rini (freshLabel g.lbase g.n g.i th.nalloc) := by
    show bumpIni η.ini (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) (freshLabel g.lbase g.n g.i th.nalloc) ≤ bumpIni η.rini (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) (freshLabel g.lbase g.n g.i th.nalloc)
    rw [bumpIni_self, bumpIni_self, show η.ini (freshLabel g.lbase g.n g.i th.nalloc) = 0 from hini0, show η.rini (freshLabel g.lbase g.n g.i th.nalloc) = 0 from hrini0]
    all_goals exact Nat.le_refl _
  -- the frame (as GS_K3ARM_r0)
  have hFd : Fd (.array (.lit (ev ρ j)) τ) (cl ρ (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr).wit 0 0 (.array j τ)) := by
    simp only [cl, clI_zero, hcl]; exact .refl
  have hvr2 : VRR ρ (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr) (.ptrOpt .dev (.array j τ)) (shp (.ptrOpt .dev (.array (.lit (ev ρ j)) τ)))
      [(allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).2] .zero := by
    rw [hA2]; exact vrr_devNewArr hs2 hpf2 hse2 hKi hacc hFd
  have hfrR : FInvR ρ (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr) th.σs (ResumeR p th.stack Rs) c'
      ((x, .ptrOpt .dev (.array (.lit (ev ρ j)) τ),
        [(allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).2]) :: th.env) Rf := by
    have h := bindR hb (FInvR_ext hE.2.1 hE.2.2.1 hx hi) (RLink_of hx.1 hx.2.2.2.2.2.2.2.2.2.2.1) hvr2
      (Lay_devNewArr hdc (.inr ⟨⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩, by simp [hA2, cst, Promises.TVal.mk0]⟩))
    rw [Res.add_zero] at h; exact h
  have hTR : ThInvRE p (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)) (withS { th with term := e, env := (x, .ptrOpt .dev (.array (.lit (ev ρ j)) τ),
      [(allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).2]) :: th.env }
      (fenceS (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1 .st)) (Rf + Rs) :=
    ⟨ρ, (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr), c', Rf, Rs, rfl, hE2, TypedK_wit hx ⟨he, hck⟩, htv', hfrR, rfl,
      retPw_skel hPS hRP (skel_subst_eq hRk th.σs 0 0 0), hDy.letW hterm rfl⟩
  -- memory's holding: the new array's entry is empty (GS_HELDARR_r0), the rest carried over (allocBuf only appends
  -- at `(freshLabel g.lbase g.n g.i th.nalloc)` and keeps the promises: `LatestNP_growsAtA`, as tstepMR_newBuf's hX')
  obtain ⟨R0, H0, hHe, hent0, hX⟩ := MemHeldL_focusE hH (freshLabel g.lbase g.n g.i th.nalloc)
  have hR0 : R0 = .zero := hent0.1 hnone
  have hent : HeldEntry (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)) (fenceS (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1 .st)
      (freshLabel g.lbase g.n g.i th.nalloc) .zero :=
    heldEntry_devArrPub (K := ev ρ j) hm hfo hdc hus hzs (freshLabel g.lbase g.n g.i th.nalloc) rfl hs2
  have hX' : MemHeldXL (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)) (fenceS (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1 .st)
      (freshLabel g.lbase g.n g.i th.nalloc) H0 Sp :=
    MemHeldXL_tr hX (fun l' hl' => hstone l' hl') (fun l' hl' => hinine l' hl')
      (fun l' hl' o w h => LatestNP_growsAtA hg hpr hl' h)
      (fun h => ValOfR_mono (η₁ := CE η) (η₂ := CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)) rfl rfl (fun l c h' => hx.2.2.2.2.1 l c h')
        hx.2.2.2.2.2.1 h (hP := hx.2.2.2.2.2.2.1) (hB := hx.2.2.2.2.2.2.2.2.1) (hri := hx.rini))
      (hpf := fun l' hl' => hpfne l' hl') (hri := fun l' hl' => hrine l' hl')
  -- the credits: allocBuf keeps the promises; at `(freshLabel g.lbase g.n g.i th.nalloc)` nothing is read before (no cell) or after (a device array,
  -- counted in full: `not_VisU_devArr`, `not_PredU_of_iniLe`); off `(freshLabel g.lbase g.n g.i th.nalloc)` the view is unchanged
  have hCK : CrKeep (CE η) (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)) (stOf mem pairs th)
      (fenceS (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1 .st) := by
    refine ⟨by
        show (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.promises.Sublist (stOf mem pairs th).promises
        rw [hpr]; exact List.Sublist.refl _,
      hg.1, hg.2.1, fun t m _ _ => ?_, fun t m ht hn' _ => absurd (by
        show t ∈ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.promises
        rw [hpr]; exact ht) hn'⟩
    by_cases hl : m.loc.label = (freshLabel g.lbase g.n g.i th.nalloc)
    · have hs2' : (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)).sto m.loc.label = some ⟨.array (.lit (ev ρ j)) τ, some η.tid⟩ := by rw [hl]; exact hs2
      refine ResEqv_nvis (not_VisD_none (by rw [hl]; exact hnone)) ?_
      rintro (h | ⟨h, -⟩)
      · exact not_VisU_devArr hs2' rfl hdc h
      · exact not_PredU_of_iniLe (by rw [hl]; exact hle) h
    · exact ResEqv_congr (hstone _ hl) rfl (hpfne _ hl) (hinine _ hl)
        (hr := TEnv.rc_congr (hinine _ hl) (hrine _ hl))
  -- (Dev) the fresh label is newly seen: its own key is gone (`hz0f`)
  have hSO : SeenOK (CE η) (CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr)) (Rf + Rs) (.zero + H0) := by
    intro l hl hn _
    rcases hl with hl | h
    · have e1 : l = (freshLabel g.lbase g.n g.i th.nalloc) := hl
      rw [e1]; rw [hHe, hR0] at hz0f
      simp only [Res.add_apply, Res.zero_apply] at hz0f ⊢
      exact ⟨by omega, by omega⟩
    · exact absurd h hn
  have hms : MintStepN g η (stOf mem pairs th)
      (stOf (fenceS (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1 .st).mem
        (fenceS (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1 .st).pairs
        (withS { th with term := e, env := (x, .ptrOpt .dev (.array (.lit (ev ρ j)) τ),
          [(allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).2]) :: th.env }
          (fenceS (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1 .st)))
      .zero .zero := .none
  -- (DevQ) the witness keeps `allocE`'s `sto` at `allocBuf` and publishes the fresh label (GS_ARMF_r0)
  refine mc_ofKFOQF (Tot := Rf + Rs) (H' := .zero + H0) hm hC ?gK hms ?gle
  case gle =>
    rw [hHe, hR0]
    intro k
    simp only [Res.add_apply, Res.zero_apply]
    omega
  case gK =>
    unfold ThInvMOF
    rw [stOf_withS]
    refine ⟨CE (devArrPub η (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j) τ (allocBuf (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j * nWords us) (some zs) (stOf mem pairs th)).1.vs.vWr), ⟨?_, devB1_dev rfl (by exact Nat.le_of_eq hna2) (fun h => Option.some_ne_none _ (hpf2.symm.trans h))⟩,
      hEF, hSO, BoxNewV_of_box (fun _ => rfl), hTR, hm2, MemHeldK_unfocus hX' hent (fun o h => h.1 hpf0), hCK⟩
    exact footNC_stoEq (footNC_ofLocS (lbl := (freshLabel g.lbase g.n g.i th.nalloc)) (T := .array (.lit (ev ρ j)) τ)
        (E0 := CE (η.withSto η.sto (bumpIni η.ini (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j)) (Ri := bumpIni η.rini (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j))))
        (fun _ => rfl) (locNC_allocBuf (fun zs' h => by cases h; exact TermBNamed.zeroWords_nv _ _ zs hzs)
          hfresh hm.2.2.2.2.2.2.2.2.2.2 hm.1.2.2))
      (fun l => by first | rfl | simp [devArrPub, pubEnvAt, devArrEnv, TEnv.withSto, CE, allocE])

/-- **(DevQ) `TermStep.tstepM_devNewA` with `FootNCE` and `DevB1` on the witness** (R2), in place of
`FreshArr`: as `tstepMC_devNewF`. -/
theorem tstepM_devNewF {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {x : String} {hd : At} {len : Option At} {τ : Ty} {e : Expr}
    (hterm : th.term = .let_ x (.devNew hd len τ) e) (hP : ProgT p) (hn : 0 < g.n)
    (hT : TypedK p η cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env)
    (hE : EnvOK p η) (htv : TvOK cx) (hm : MemInv g (CE η) (stOf mem pairs th)) (hRP : RetPw th.σs th.stack cx.ret)
    (hPS : PwSkel) (hDy : DyFr p annNew (progTgts p) η th.σs th.term) :
    tstep g mem pairs th ≠ [] ∧ ∀ r ∈ tstep g mem pairs th, ThInvMFQ (fun E' => FootNCE (CE η) E' r ∧ DevB1 g th.nalloc th.env r E') p g (CE η) (stOf mem pairs th) r.1 r.2.1 r.2.2 := by
  rw [hterm] at hT
  cases hT.1 with
  | let_ hop he =>
  rename_i c'
  obtain ⟨c', -, hop, he, hck, -⟩ := TermA4.CkW_let hT.2
  have htv' := OpT_TvOK hP hop htv
  have hRk := OpT_retSk hop
  cases hop with
  | devNew _ hdc hb =>
  obtain ⟨haf, hzb, -, -, hcl, hmg, hni, hcp, hno, hdr, -, ⟨us, hus⟩, -, -⟩ := devZ_ty τ hdc
  obtain ⟨zs, hzs, hwc, hzv⟩ := zp _ τ (Nat.lt_succ_self _) [] [] haf knone_nil hzb
  have hnw : nWords us = zs.length := by
    simp only [wc, hus, Option.map_some, Option.some.injEq] at hwc; exact hwc
  have hlen : (zs.map cst).length = nWords us := by rw [List.length_map, hnw]
  have hwcT : wc τ = some (nWords us) := by rw [hnw]; exact hwc
  have hacc : accs τ ≠ none := by rw [hus]; simp
  have key : ∀ r ∈ tstep g mem pairs th,
      r = ((stOf mem pairs th).mem, (stOf mem pairs th).pairs,
        withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst .null]) :: th.env } (stOf mem pairs th)) ∨
      ∃ s' pw, (s', pw) ∈ alloc g.k g.arch (freshLabel g.lbase g.n g.i th.nalloc) us (zs.map cst) (stOf mem pairs th) ∧
        r = ((fenceS s' .st).mem, (fenceS s' .st).pairs,
          withS { th with term := e, env := (x, .ptrOpt .dev τ, [pw]) :: th.env } (fenceS s' .st)) := by
    intro r hr
    simp only [tstep, hterm, evalOp, hus, hzs, List.map_cons, List.mem_cons, List.map_map, List.mem_map,
      Function.comp_def] at hr
    rcases hr with rfl | ⟨⟨s3, pw⟩, hal, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨s3, pw, hal, rfl⟩
  refine ⟨by simp [tstep, hterm, evalOp, hus, hzs], fun r hr => ?_⟩
  rcases key r hr with rfl | ⟨s', pw, hal, rfl⟩
  · -- creation fails: `null`, nothing changes
    have hvr : VR ρ η (.ptrOpt .dev τ) (shp (.ptrOpt .dev τ)) [cst .null] := by simp only [VR]; exact Or.inl rfl
    exact ⟨CE η, ⟨footNC_sto fun _ => rfl, devB1_nalloc (Nat.le_refl _)⟩,
      EFoot_refl, ⟨ρ, η, c', rfl, hE, ⟨he, hck⟩, htv',
      by simpa [withS] using bind_FInv hb hi hvr (Lay_devNew hdc (.inl rfl)),
      retPw_skel hPS hRP (skel_subst_eq hRk th.σs 0 0 0), hDy.letW hterm rfl⟩, hm⟩
  -- creation succeeds
  have hm0 := hm
  obtain ⟨-, -, hpl, hfr, hsn, -, -, -, -, -, -⟩ := hm
  obtain ⟨hnone, hfresh, hini0, -, hpf0⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  obtain ⟨-, -, hna, -, -⟩ := alloc_growsP hpl ⟨s', pw⟩ hal
  have hval : ValOf (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ) τ
      ((zs.map cst).map (bumpW (stOf mem pairs th).vs.vRelSt)) :=
    ValOf_mono (η₁ := CE η) (η₂ := allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ)
      rfl rfl (fun l c h => allocE_sub hnone h) (fun _ => Nat.le_refl _)
      (EnvVal.store (η := CE η) ⟨(hzv _ (map_val_cst zs)).2 _ _ (agree_nil _), (hzv _ (map_val_cst zs)).1⟩ hsn)
  have hm1 := memInv_alloc hn hm0 hwcT hlen hval hal
  have hpw : pw = cst (.loc ⟨freshLabel g.lbase g.n g.i th.nalloc, 0⟩ 0) := (alloc_unf hal).choose_spec.2.1
  subst hpw
  have hx : Ext η (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) :=
    Ext_withSto hE.2.1 (fun l c h => allocE_sub (η := CE η) hnone h) (fun _ => Nat.le_refl _)
      (hSd := fun l c h h' => if e : l = freshLabel g.lbase g.n g.i th.nalloc then e ▸ FreshLP.notDev hfr _
        else by have h2 := h; simp only [TEnv.withSto, allocE, CE, e, ↓reduceIte] at h2; rw [h'] at h2; cases h2)
  have hE1 : EnvOK p (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) :=
    ⟨hE.1, hx.1, hx.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.ext hx⟩
  have hsto1 : (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto).sto
      (freshLabel g.lbase g.n g.i th.nalloc) = some ⟨τ, some η.tid⟩ := by
    simp [TEnv.withSto, allocE, CE]
  have hnh : NoHold (CE (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto))
      s' (freshLabel g.lbase g.n g.i th.nalloc) := by
    have hw : ∀ u, ¬ HoldW (CE (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto))
        s' (freshLabel g.lbase g.n g.i th.nalloc) u := by
      rintro u ⟨t, -, m, -, hml, -, -, hnw⟩
      refine hnw fun c N e0 us0 h1 h2 _ => ?_
      rw [hml] at h1
      have h3 : c = ⟨τ, some η.tid⟩ := Option.some.inj (h1.symm.trans hsto1)
      subst h3
      exact absurd h2 (devZ_notArr hdc _ _)
    refine ⟨fun f hf => absurd (hf.symm.trans hpf0) (by simp), .inr ?_, fun _ => hw⟩
    show η.ini (freshLabel g.lbase g.n g.i th.nalloc) ≤ _
    rw [show η.ini (freshLabel g.lbase g.n g.i th.nalloc) = 0 from hini0]; exact Nat.zero_le _
  have hF : (∀ b S, SegOf τ b S → accs S ≠ none → TearOK S) ∧ Ty.coupledOKIn [] τ = true ∧
      Ty.noOwnIn [] τ = true ∧ TermC1.drf1 τ = true := by
    refine ⟨fun b S hseg _ => ?_, hcp, hno, hdr⟩
    obtain ⟨-, rfl⟩ := SegOf_lay hacc hseg
    exact TearOK_of_cpl hcp
  have hx2 := Ext_withSto (η := η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) hE1.2.1
    (fun _ _ h => h) (fun _ => Nat.le_refl _)
    (pubP_mono (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr)
    (S := pubS (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc))
    (fun _ h => Or.inr h) (Bx := (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto).box)
    (Rd := η.rid) (hR := Nat.le_refl _)
    (hIPd := fun l _ hs => ⟨rfl, pubP_ne (fun e => by rw [e, hsto1] at hs; cases hs)⟩)
  have hm2 : MemInv g (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto)
      (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) (fenceS s' .st) :=
    MemInv_publish (E := CE (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto))
      (E' := CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto)
        (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid))
      (hF := PubWin_of_NoHold hm1 hsto1 rfl hnh) hm1 hsto1 rfl rfl rfl rfl rfl rfl rfl rfl hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
  have hx3 := Ext_trans hx hx2
  have hpf0' : η.pfr (freshLabel g.lbase g.n g.i th.nalloc) = none := hpf0
  have hpf2 : (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)).pfr (freshLabel g.lbase g.n g.i th.nalloc) = some s'.vs.vWr := by simp [pubEnvAt, TEnv.withSto, CE, pubP, hpf0']
  have hNC : FootNCE (CE η) (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) ((fenceS s' .st).mem, (fenceS s' .st).pairs, (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))) :=
    footNC_stoEq (show FootNCE (CE η) (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ) ((fenceS s' .st).mem, (fenceS s' .st).pairs, (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))) from
      footNC_alloc (E := CE η) (s' := s') (th' := (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))) hal hus hfresh hm0.2.2.2.2.2.2.2.2.2.2 hm0.1.2.2 rfl)
      (fun l => by simp [pubEnvAt, TEnv.withSto, CE, allocE])
  have hB1 : DevB1 g th.nalloc th.env ((fenceS s' .st).mem, (fenceS s' .st).pairs, (withS { th with term := e, env := (x, .ptrOpt .dev τ, [cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0)]) :: th.env } (fenceS s' .st))) (CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto) (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid)) :=
    devB1_dev rfl (by show s'.nalloc ≤ th.nalloc + 1; exact Nat.le_of_eq hna) (by rw [hpf2]; exact Option.some_ne_none _)
  simp only [ThInvMFQ, stOf_withS_dv]
  refine ⟨CE (pubEnvAt (η.withSto (allocE (CE η) (freshLabel g.lbase g.n g.i th.nalloc) τ).sto)
      (freshLabel g.lbase g.n g.i th.nalloc) s'.vs.vWr η.rid), ?fa,
    EFoot_devNew (V := s'.vs.vWr) (s := stOf mem pairs th) (s' := fenceS s' .st) (T := τ) (hini0 := rfl) (hvw2 := Nat.le_refl _) (hnA := hdc) rfl rfl
      (by show (stOf mem pairs th).nalloc < s'.nalloc; rw [hna]; exact Nat.lt_succ_self _) rfl hnone hpf0
      (fun l => by by_cases h : l = freshLabel g.lbase g.n g.i th.nalloc <;> simp [h, pubEnvAt, TEnv.withSto, CE, allocE, stOf])
      ⟨⟨(devZ_ty τ hdc).2.2.2.1, hcl⟩, hmg, hni, trivial⟩
      (show UndefAtT (fenceS s' .st).mem _ _ from alloc_undefT (s' := s') hal hwcT)
      (show NewAtT (stOf mem pairs th).mem.size (fenceS s' .st).mem _ _ from alloc_newT (s' := s') hal hwcT) rfl
      (fun _ => ⟨Nat.le_refl _, .inl rfl⟩)
      (fun l => by
        by_cases h : l = freshLabel g.lbase g.n g.i th.nalloc
        · subst h; simp [pubEnvAt, TEnv.withSto, CE, pubP, stOf]; rw [show η.pfr _ = none from hpf0]; rfl
        · simp [h, pubEnvAt, TEnv.withSto, CE, pubP, stOf])
      (Nat.le_refl _) (fun _ => Iff.rfl) rfl (fun _ => Nat.le_refl _) (fun h => h) (RiniW_of_eq rfl) (fun _ => .inl rfl) rfl,
    ⟨ρ, _, c', rfl, ⟨hE.1, hx3.1, hx3.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.ext hx3⟩, TypedK_wit hx3 ⟨he, hck⟩, htv', ?_,
      retPw_skel hPS hRP (skel_subst_eq hRk th.σs 0 0 0), hDy.letW hterm rfl⟩, hm2⟩
  case fa => exact ⟨hNC, hB1⟩
  refine bind_FInv hb (FInv_ext hE.2.1 hx3 hi) ?_ (Lay_devNew hdc (.inr ⟨⟨freshLabel g.lbase g.n g.i th.nalloc, 0⟩, by simp [cst, Promises.TVal.mk0]⟩))
  simp only [VR]
  refine Or.inr ⟨⟨freshLabel g.lbase g.n g.i th.nalloc, 0⟩, ⟨τ, some η.tid⟩, by simp [cst, Promises.TVal.mk0], rfl,
    by simp [pubEnvAt, TEnv.withSto, allocE, CE], by rw [hcl]; exact .refl, ⟨s'.vs.vWr, ?_, .inl (.inl rfl)⟩, Or.inl hacc⟩
  simp [pubEnvAt, TEnv.withSto, CE, pubP]; rw [show η.pfr _ = none from hpf0]; rfl
  -- (Dev arrays, R4b A) creation with a length `l` of index `j`: `null`, or `K = ev ρ j` zero-filled cells at the
  -- next fresh label, published by the release fence (GROUPS_HELPERS_r0b `devNewArr_post`).  The twin of
  -- `TermStep.tstepM_devNewA`'s `devNewArr` arm (GS_ARMA_r0) with `FootNCE ∧ DevB1` in place of `FreshArr`:
  -- `FootNCE` by `footNC_ofLocS` at `allocBuf` (`locNC_allocBuf`, as `tstepMR_newNS`), `DevB1` by `devB1_dev`.
  | devNewArr _ hdc hint hb =>
  rename_i j _
  obtain ⟨haf, hzb, -, -, hcl, -, -, -, -, -, -, ⟨us, hus⟩, -, -⟩ := devZ_ty τ hdc
  obtain ⟨zs, hzs, -, -⟩ := zp _ τ (Nat.lt_succ_self _) [] [] haf knone_nil hzb
  have hacc : accs τ ≠ none := by rw [hus]; simp
  obtain ⟨ti, hpi, hti⟩ := hint
  obtain ⟨rti, wsi, hei, hvi, -⟩ := peek_VR hi.2.1 hpi
  have hK : numOf wsi = some (ev ρ j) := numOf_of_num (VR_intS hti hvi)
  -- at a literal-free index: `cl ρ W 0 0 (.array j τ) = .array (.lit (ev ρ j)) τ`
  have hFd : ∀ E : TEnv, Fd (.array (.lit (ev ρ j)) τ) (cl ρ E.wit 0 0 (.array j τ)) := fun E => by
    simp only [cl, clI_zero, hcl]; exact .refl
  have key := tstep_devNewArr_key (g := g) (mem := mem) (pairs := pairs) hterm hei hK hus hzs
  rw [key]
  refine ⟨by simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · -- creation fails: `null` at `Ptr? dev (Array K τ)`, nothing changes
    have hvr : VR ρ η (.ptrOpt .dev (.array j τ)) (shp (.ptrOpt .dev (.array (.lit (ev ρ j)) τ))) [cst .null] := by
      simp only [VR]; exact Or.inl rfl
    exact ⟨CE η, ⟨footNC_sto fun _ => rfl, devB1_nalloc (Nat.le_refl _)⟩,
      EFoot_refl, ⟨ρ, η, c', rfl, hE, ⟨he, hck⟩, htv',
      by simpa [withS] using bind_FInv hb hi hvr (Lay_devNewArr hdc (.inl rfl)),
      retPw_skel hPS hRP (skel_subst_eq hRk th.σs 0 0 0), hDy.letW hterm rfl⟩, hm⟩
  -- creation succeeds: everything environmental comes from `devNewArr_post` (no NoHold block: PubWin, r0b)
  have hfr := hm.2.2.2.1
  obtain ⟨hx, hE2, hm2, hEF, hs2, -, hKi, -, hpf2, hse2, hA2, hna2⟩ :=
    devNewArr_post (W := fun _ => True) (K := ev ρ j) hn hE hm hdc hus hzs trivial
      (freshLabel g.lbase g.n g.i th.nalloc) rfl
  simp only [ThInvMFQ, stOf_withS_dv]
  refine ⟨CE _, ?fa, hEF,
    ⟨ρ, _, c', rfl, hE2, TypedK_wit hx ⟨he, hck⟩, htv', ?_,
      retPw_skel hPS hRP (skel_subst_eq hRk th.σs 0 0 0), hDy.letW hterm rfl⟩, hm2⟩
  case fa =>
    -- `FootNCE`: the witness's `sto` is `allocE E0 lbl (Array K τ)` with `E0` keeping `η.sto` (devArrEnv)
    refine ⟨footNC_stoEq (footNC_ofLocS (lbl := freshLabel g.lbase g.n g.i th.nalloc) (T := .array (.lit (ev ρ j)) τ)
        (E0 := CE (η.withSto η.sto (bumpIni η.ini (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j))
          (Ri := bumpIni η.rini (freshLabel g.lbase g.n g.i th.nalloc) (ev ρ j))))
        (fun _ => rfl) ?_) (fun l => by first | rfl | simp [pubEnvAt, TEnv.withSto, CE, allocE]),
      devB1_dev rfl (by exact Nat.le_of_eq hna2) (fun h => Option.some_ne_none _ (hpf2.symm.trans h))⟩
    exact locNC_allocBuf (fun zs' h => by cases h; exact TermBNamed.zeroWords_nv _ _ zs hzs)
      (hfr.1 th.nalloc (Nat.le_refl _)).2.1 hm.2.2.2.2.2.2.2.2.2.2 hm.1.2.2
  refine bind_FInv hb (FInv_ext hE.2.1 hx hi) ?_
    (Lay_devNewArr hdc (.inr ⟨⟨freshLabel g.lbase g.n g.i th.nalloc, 0⟩, by rw [hA2]; simp [cst, Promises.TVal.mk0]⟩))
  rw [hA2]
  exact vr_devNewArr hs2 hpf2 hse2 hKi hacc (hFd _)

#print axioms footNC_stoEq
#print axioms devB1_dev
#print axioms mc_ofKFOQF
#print axioms mc_keepQF
#print axioms tstepMC_devNewF
#print axioms tstepM_devNewF

end TermFootDevA
