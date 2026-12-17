import WeakCore.TermAllocStep
/-! # TermAllocStepR — (Lend) the resource side of an alloc move

`allocRes_MR` is `tstepMR_newBuf`'s twin (TermStep) for an `AllocRes` result (`HavocStep.alloc`, own take-back /
`lnNew`): the memory half comes from `TermAllocStep.allocRes_core` at `allocEnv`, the typing of the
continuation from `TermAllocStep.allocExt_inv`; this file adds the frame (`Res.one (.own lbl)` for the handle), the
held entry (`.zero`: lendable cells are numbers) and the `ThInvMK` packaging; also `fresh_ne_of_sto`, `ownXLe_alloc`.
-/

namespace TermAllocStepR
open CoreLang CoreTerm CoreTyping TermRun TermSound TermStep TermClose TermTv TermMem TermAllocStep
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-- (Lend) An array of a lendable cell type is `wrapTop` (fix / lanes / records of them). -/
theorem wrapTop_lendCell {τ : Ty} (h : τ.lendCellOK = true) (k : Idx) : TermA4.wrapTop (.array k τ) = true := by
  have key : ∀ (u : Ty), u.lendCellOK = true → TermA4.wrapTopE [] u = true := by
    intro u
    induction u with
    | fix _ _ => intro _; rfl
    | lanes _ _ => intro _; rfl
    | prod a b iha ihb =>
        intro hd
        simp only [Ty.lendCellOK, Bool.and_eq_true] at hd
        simp [TermA4.wrapTopE, iha hd.1, ihb hd.2]
    | _ => intro hd; simp [Ty.lendCellOK] at hd
  simpa [TermA4.wrapTop, TermA4.wrapTopE] using key τ h

/-- (Lend) Strengthen an `EFootB`'s new-cell promise where every fresh cell's type meets `W'`. -/
theorem EFootB.upgrade {W W' : Ty → Prop} {g : G} {E E' : TEnv} {s s' : St} (h : EFootB W g E E' s s')
    (hW : ∀ l T o, FreshIn g s.nalloc s'.nalloc l → E'.sto l = some ⟨T, o⟩ → W' T) : EFootB W' g E E' s s' := by
  obtain ⟨h1, h2, h3, hrest⟩ := h
  refine ⟨h1, h2, fun l => ?_, hrest⟩
  rcases h3 l with e | ⟨hf, T, hs, ⟨c1, c2, c3, -⟩, hu, hnw⟩
  · exact .inl e
  · exact .inr ⟨hf, T, hs, ⟨c1, c2, c3, hW l T _ hf hs⟩, hu, hnw⟩


/-- (Lend) Lendable cell types have no `iall` and no affine leaf (fix / lanes / records of them). -/
theorem lendCell_noIall_affine {τ : Ty} (h : τ.lendCellOK = true) :
    noIallV τ = true ∧ Ty.affineIn [] τ = false := by
  induction τ with
  | fix _ _ => exact ⟨rfl, rfl⟩
  | lanes _ _ => exact ⟨rfl, rfl⟩
  | prod a b iha ihb =>
      simp only [Ty.lendCellOK, Bool.and_eq_true] at h
      obtain ⟨a1, a2⟩ := iha h.1
      obtain ⟨b1, b2⟩ := ihb h.2
      simp [noIallV, Ty.affineIn, a1, a2, b1, b2]
  | _ => simp [Ty.lendCellOK] at h

/-- (Lend) A value of a lendable cell type carries nothing (`VR_VRR` + `VRR_copy_zero`). -/
theorem valOfR_lendCell {E : TEnv} {τ : Ty} {ws : List Word} (hok : τ.lendCellOK = true) (h : ValOf E τ ws) :
    ValOfR E τ ws .zero := by
  obtain ⟨hni, haf⟩ := lendCell_noIall_affine hok
  obtain ⟨R, hR⟩ := VR_VRR τ hni (RInv_CE _) h.1
  have hz := VRR_copy_zero τ [] _ _ _ _ _ haf
    (fun k hk => by first | simp [KEnv.ask] at hk | cases hk | exact absurd hk (by decide))
    (fun k hk => by first | simp [KEnv.ask] at hk | cases hk | exact absurd hk (by decide)) hR
  subst hz
  exact ⟨hR, h.2⟩

/-- (Lend) **The parts of an alloc move shared by the resource families** (`allocRes_MR`,
`stepK3_alloc`): at `allocEnv`, the footprint (`EFoot`), memory (`MemInv`), the result's `ThInvRE` with the handle carrying
`Res.one (.own L)`, and the new buffer's held entry `.zero` (lendable cells are numbers). -/
theorem allocRes_parts {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {Rf Rs : Res} {r : Memory × List Ts × TTh}
    (hp : g.p = p)
    (hT : TypedK p η cx th.term) (hi : FInvR ρ η th.σs (ResumeR p th.stack Rs) cx th.env Rf)
    (hE : EnvOK p η) (htv : TvOK cx) (hm : MemInv g (CE η) (stOf mem pairs th)) (hbf : g.boxFence = true)
    (hRP : RetPw th.σs th.stack cx.ret) (hTy : TyOKE g (CE η)) (hDy : DyFr p annNew (progTgts p) η th.σs th.term)
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    ∃ x nm a e τ m us vals, th.term = .let_ x (.ext nm a) e ∧ τ.lendCellOK = true ∧
      r = ((allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.mem, pairs,
           withS { th with
               term := e,
               env := (x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
                 [(allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).2]) :: th.env }
             (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1) ∧
      Ext (CE η) (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) ∧
      EFoot g (CE η) (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ))
        (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) ∧
      MemInv g (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) (stOf r.1 r.2.1 r.2.2) ∧
      ThInvRE p (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) r.2.2
        (Rf + Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc)) + Rs) ∧
      HeldEntry (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) (stOf r.1 r.2.1 r.2.2)
        (freshLabel g.lbase g.n g.i th.nalloc) Res.zero := by
  have hiF : FInv ρ η th.σs (Resume p th.stack) cx th.env :=
    FInvR_FInv htv.2.2.2.2.2.2.2 (fun E rd ws R h => ResumeR_Resume (fun _ h => h.2.2.2.2.2.2.2) th.stack Rs E rd ws R h) hi
  obtain ⟨x, nm, a, e, τ, m, us, vals, hterm, hal, hr, hV, hX, hF, hm', hval, -⟩ :=
    allocRes_core hp hT hiF hE htv hm hbf hRP hTy hDy hA
  obtain ⟨t, c₁, c', d, kI, hu, hsub, hb, hret, he, hsig2, hev, hclo, hnm⟩ := allocExt_inv hT hiF hterm hal hV
  obtain ⟨d0, kI0, rt0, ws0, hev0, hnum, hok, hacc, hlen, -⟩ := hV
  subst hr
  -- names
  let η' := η.withSto (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).sto (bumpIni η.ini (freshLabel g.lbase g.n g.i th.nalloc) m) (Ri := bumpIni η.rini (freshLabel g.lbase g.n g.i th.nalloc) m)
  have hCE' : CE η' = allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ) := rfl
  obtain ⟨hmo, hoo, hpl, hfr, hsn, hoh, hpd, hopub, hpi, hbi, hpo⟩ := id hm
  obtain ⟨hnone, hfresh, hi0, -, hpf0⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  have hx : Ext η η' := Ext_withSto hE.2.1 (fun l c h => allocE_sub hnone h) (bumpIni_le _ _ _)
    (Ri := bumpIni η.rini (freshLabel g.lbase g.n g.i th.nalloc) m) (hRi := bumpIni_le _ _ _)
    (hSd := fun l c h h' => if e : l = (freshLabel g.lbase g.n g.i th.nalloc) then e ▸ FreshLP.notDev hm.2.2.2.1 _
      else by have h2 := h; simp only [η', allocEnv, TEnv.withSto, allocE, CE, e, ↓reduceIte] at h2; rw [h'] at h2; cases h2)
    (hIPd := fun l hl _ => ⟨if e : l = (freshLabel g.lbase g.n g.i th.nalloc) then absurd (e ▸ hl) (FreshLP.notDev hm.2.2.2.1 _)
      else bumpIni_other _ _ _ l e, rfl⟩)
  have hcl : cl ρ η.wit 0 0 τ = τ := cl_lendCellOK ρ η.wit 0 0 τ hok
  have hcl' : cl ρ η'.wit 0 0 τ = τ := cl_lendCellOK ρ η'.wit 0 0 τ hok
  obtain ⟨-, -, -, -, -, hsT⟩ := lendCell_groundC τ hok
  have hi0' : η.ini (freshLabel g.lbase g.n g.i th.nalloc) = 0 := hi0
  have hiniE : (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).ini (freshLabel g.lbase g.n g.i th.nalloc) = m := by
    show bumpIni η.ini (freshLabel g.lbase g.n g.i th.nalloc) m (freshLabel g.lbase g.n g.i th.nalloc) = m
    rw [bumpIni_self, hi0']; exact Nat.zero_max m
  have hrcE : (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).rc (freshLabel g.lbase g.n g.i th.nalloc) = m := by
    have h1 : (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).ini (freshLabel g.lbase g.n g.i th.nalloc) ≤ (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).rini (freshLabel g.lbase g.n g.i th.nalloc) := by
      show bumpIni η.ini (freshLabel g.lbase g.n g.i th.nalloc) m (freshLabel g.lbase g.n g.i th.nalloc) ≤ bumpIni η.rini (freshLabel g.lbase g.n g.i th.nalloc) m (freshLabel g.lbase g.n g.i th.nalloc)
      rw [bumpIni_self, bumpIni_self, hi0']; omega
    rw [show (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).rc (freshLabel g.lbase g.n g.i th.nalloc) = (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).ini (freshLabel g.lbase g.n g.i th.nalloc) from Nat.min_eq_left h1, hiniE]
  -- the argument (device word × count) is consumed, as in `ThInvRE_ext`
  obtain ⟨rt1, ws1, R, Rr, hev1, hvr1, hl1, -, hi1, hle⟩ := useR hu hi hE.2.2.1
  have htv1 := use_TvOK hu htv
  have htv' := (bind_TvOK hb htv1.1 (TermTv.extSig_tb _ _ (TermTv.ok_of_alloc hnm hok)) (TermTv.extSig_mg _ (TermTv.ok_of_alloc hnm hok))).1
  -- the handle: a locative to the whole new buffer, all `m` cells initialised
  have hpw : (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).2 = cst (.loc ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ 0) := rfl
  have hfr' : FInvR ρ η' th.σs (ResumeR p th.stack Rs) c'
      ((x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
        [(allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).2]) :: th.env) (Rf + Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc))) := by
    refine bindR hb (FInvR_ext hE.2.1 hE.2.2.1 hx (FInvR_mono hi1 (le_of_add_le hle)))
      (RLink_of hx.1 hx.2.2.2.2.2.2.2.2.2.2.1) ?_ ?_
    · rw [hsig2]
      simp only [VRR]
      refine ⟨⟨Or.inr ⟨⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩, ⟨(.array (.lit m) τ), some η.tid⟩, _, by simp [hpw, cst, Promises.TVal.mk0],
        (show (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).sto (freshLabel g.lbase g.n g.i th.nalloc) = _ from allocE_eq), ?_, .refl, by first | rfl | trivial, ?_⟩,
        (ownW_own_loc (a := ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩) (g := 0) (by simp [hpw, cst, Promises.TVal.mk0])).symm⟩, ?_⟩
      · simp only [cl, clI_zero, hcl, hcl', hev]; exact AtOff.here (Or.inr ⟨m, τ, rfl, by simp [hacc]⟩)
      · intro N' e' h; left; exact ⟨by simp only [cl, clI_zero, hcl, hcl']; first | rfl | simp [hev], rfl⟩
      · intro a' ha
        have hav : a' = ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ := by simp [hpw, cst, Promises.TVal.mk0] at ha; exact ha.symm
        subst hav
        show ev ρ kI ≤ min (bumpIni η.ini (freshLabel g.lbase g.n g.i th.nalloc) m (freshLabel g.lbase g.n g.i th.nalloc)) (bumpIni η.rini (freshLabel g.lbase g.n g.i th.nalloc) m (freshLabel g.lbase g.n g.i th.nalloc))
        rw [hev, bumpIni_self, bumpIni_self]
        exact Nat.le_min.2 ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
    · rw [hsig2]
      refine ⟨fun us' h => by simp [accs] at h; subst h; rfl, ?_, by simp [wc, accs], ?_, ?_⟩
      · (try simp [skel, close, substTs, skelM, rf, hclo, hsT]) <;> rfl
      · simp only [Valid]; exact Or.inr ⟨⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩, by simp [hpw, cst, Promises.TVal.mk0]⟩
      · (try simp [close, substTs, lyt, anyB_zero, idxC, ofMs, modeC, hclo, hsT]) <;> rfl
  -- memory: the new buffer's entry holds nothing (its cells are numbers); every other entry is unchanged
  obtain ⟨hg, hpr, hna⟩ := allocBufL_grows (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)
  let f : Nat → Msg := fun j => ⟨offs ⟨(freshLabel g.lbase g.n g.i th.nalloc), 0⟩ j, vals.getD j .undef, 0⟩
  have hget : ∀ t : Nat, (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.mem[t]? =
      if t < (stOf mem pairs th).mem.size then (stOf mem pairs th).mem[t]?
      else if t < (stOf mem pairs th).mem.size + m * nWords us then some (f (t - (stOf mem pairs th).mem.size))
      else none := by
    intro t
    show ((List.range (m * nWords us)).foldl (fun mm j => mm.push (f j)) (stOf mem pairs th).mem)[t]? = _
    exact fold_get f _ _ t
  have hV : (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.vs.coh = fun b =>
      if b.label = (freshLabel g.lbase g.n g.i th.nalloc) ∧ b.offset < m * nWords us then (stOf mem pairs th).mem.size + b.offset
      else (stOf mem pairs th).vs.coh b := rfl
  have hent : HeldEntry (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1 (freshLabel g.lbase g.n g.i th.nalloc) Res.zero := by
    refine HeldEntry_ownP (vals := vals.map cst) allocE_eq (PromAt_privL (Priv_of allocE_eq rfl hpf0))
      (fun o v hov => ?_) (Or.inr ?_)
    · have ho' : o < m * nWords us := by
        have := (List.getElem?_eq_some_iff.1 hov).1; rw [List.length_map, hlen] at this; exact this
      rw [List.getElem?_map] at hov
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hov
      have hfo : (f o).val = y := by simp only [f, List.getD_eq_getElem?_getD, hy, Option.getD_some]
      refine LatestS_of_latest ⟨⟨f o, ?_, by simp [f, offs], by first | rfl | (simp [cst, hfo]; done) | (simp [cst, hfo]; first | rfl | simp [Promises.TVal.mk0]) | exact hfo.symm,
        fun _ _ _ => Nat.zero_le _⟩, fun t m' ht hm' => ?_⟩ ?_
      rotate_left 2
      · intro hp
        have hp' : (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.vs.coh ⟨(freshLabel g.lbase g.n g.i th.nalloc), o⟩ ∈
            (stOf mem pairs th).promises := by rw [← hpr]; exact hp
        have h1 := hpl _ hp'
        have e : (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.vs.coh ⟨(freshLabel g.lbase g.n g.i th.nalloc), o⟩ =
            (stOf mem pairs th).mem.size + o := by rw [hV]; simp [ho']
        rw [e] at h1; exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1)
      · rw [hV, hget]; simp [ho']
      · obtain ⟨t, rfl⟩ : ∃ t' : Nat, t' = t := ⟨t, rfl⟩
        rw [hV] at ht; simp [ho'] at ht
        replace ht : (stOf mem pairs th).mem.size + o < (t : Nat) := ht
        rw [hget t] at hm'
        have h0 : ¬ t < (stOf mem pairs th).mem.size := by omega
        simp only [h0, ite_false] at hm'
        split at hm'
        · simp only [Option.some.injEq] at hm'; subst hm'
          simp [f, offs]; intro h; replace h : (t : Nat) - (stOf mem pairs th).mem.size = o := h; omega
        · cases hm'
    · refine ⟨m, τ, us, (List.range ((allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).ini (freshLabel g.lbase g.n g.i th.nalloc))).map (fun _ => Res.zero), rfl, hacc, by rw [hiniE]; try exact Nat.le_refl _,
        by rw [List.length_map]; exact hlen, by simp, (sum_map_zero _).symm, fun j Rj hj hRj => ?_⟩
      rw [List.getElem?_map, List.getElem?_range hj] at hRj
      simp only [Option.map_some, Option.some.injEq] at hRj; subst hRj
      have hjm : j < m := by rw [hiniE] at hj; exact hj
      exact ⟨fun _ _ => rfl, fun _ => valOfR_lendCell hok (hval j hjm (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)))⟩
  have hnaS : (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.nalloc = th.nalloc + 1 := hna
  refine ⟨x, nm, a, e, τ, m, us, vals, hterm, hok, rfl, hX, EFootB.upgrade hF.1 (fun l T' o hf hs => ?_), hm',
    ⟨ρ, η', c', Rf + Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc)), Rs, hCE', ⟨hE.1, hx.1, hx.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.ext hx⟩,
      he, htv', hfr', rfl, fun fr rest hst ws2 => by rw [hret]; exact hRP fr rest hst ws2, hDy.letW hterm rfl⟩, hent⟩
  -- the only fresh label is `(freshLabel g.lbase g.n g.i th.nalloc)`, whose cell is an array of the lendable `τ`
  obtain ⟨j, hj1, hj2, rfl⟩ := hf
  have hj : j = th.nalloc := by
    have : (stOf mem pairs th).nalloc ≤ j := hj1
    have h2 : j < th.nalloc + 1 := by rw [← hnaS]; exact hj2
    exact Nat.le_antisymm (by omega) this
  subst hj
  have h2 : (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).sto (freshLabel g.lbase g.n g.i th.nalloc) = some ⟨(.array (.lit m) τ), some η.tid⟩ := allocE_eq
  rw [h2] at hs; cases hs
  exact wrapTop_lendCell hok _

/-- (Lend) **`tstepMR_newBuf` for an alloc move** (`AllocRes`): `allocRes_parts`, plus every other held
entry unchanged (`MemHeldXL_tr`) and `CrKeep`.  Same arguments as `tstepMR_newBuf` (`hterm`/`hniA`/`hCk` replaced by
`hA`). -/
theorem allocRes_MR {Sp : AllocLabel → List Res} {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {Rf Rs H : Res} {r : Memory × List Ts × TTh}
    (hp : g.p = p)
    (hT : TypedK p η cx th.term) (hi : FInvR ρ η th.σs (ResumeR p th.stack Rs) cx th.env Rf)
    (hE : EnvOK p η) (htv : TvOK cx) (hm : MemInv g (CE η) (stOf mem pairs th)) (hbf : g.boxFence = true)
    (hH : MemHeldL (CE η) (stOf mem pairs th) H Sp) (hRP : RetPw th.σs th.stack cx.ret)
    (hTy : TyOKE g (CE η)) (hDy : DyFr p annNew (progTgts p) η th.σs th.term)
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    ∃ Tot H', ThInvMK p g (CE η) (stOf mem pairs th) Sp r.1 r.2.1 r.2.2 Tot H' ∧
      FreshIn g (stOf mem pairs th).nalloc (stOf r.1 r.2.1 r.2.2).nalloc (freshLabel g.lbase g.n g.i th.nalloc) ∧
      Tot + H' ≤ Rf + Rs + H + Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc)) := by
  obtain ⟨x, nm, a, e, τ, m, us, vals, hterm, hok, rfl, -, hF, hm', hRE, hent⟩ :=
    allocRes_parts hp hT hi hE htv hm hbf hRP hTy hDy hA
  obtain ⟨-, -, -, hfr, -, -, -, -, -, -, -⟩ := id hm
  obtain ⟨hnone, -, -, -, hpf0⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  obtain ⟨R0, H0, hHe, hent0, hXH⟩ := MemHeldL_focusE hH (freshLabel g.lbase g.n g.i th.nalloc)
  have hR0 : R0 = .zero := hent0.1 hnone
  obtain ⟨hg, hpr, hna⟩ := allocBufL_grows (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)
  have hX' : MemHeldXL (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1 (freshLabel g.lbase g.n g.i th.nalloc) H0 Sp :=
    MemHeldXL_tr hXH (fun l' hl' => allocE_ne hl') (fun l' hl' => bumpIni_other _ _ _ _ hl')
      (fun l' hl' o w h => LatestNP_growsAtA hg hpr hl' h)
      (fun h => ValOfR_mono (η₁ := CE η) (η₂ := (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ))) rfl rfl (fun l c h' => allocE_sub hnone h')
        (bumpIni_le _ _ _) h (hri := bumpIni_le _ _ _))
  have hnaS : (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.nalloc = th.nalloc + 1 := hna
  refine ⟨Rf + Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc)) + Rs, Res.zero + H0,
    ⟨(allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)), hF, (by first | seenT | (simp only [allocEnv]; seenT)),
      (by first | boxT | (simp only [allocEnv]; boxT)), hRE, hm',
      MemHeldK_unfocus hX' hent (fun _ h => h.1 hpf0),
      CrKeep_alloc (hini := fun l hl => bumpIni_other _ _ _ _ hl)
        (hrc := fun l hl => TEnv.rc_congr (bumpIni_other _ _ _ _ hl) (bumpIni_other _ _ _ _ hl)) hg
        (by show (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.promises.Sublist (stOf mem pairs th).promises
            rw [hpr]; exact List.Sublist.refl _)
        (fun t ht hn => absurd (by show t ∈ (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.promises
                                   rw [hpr]; exact ht) hn) (fun _ hl => allocE_ne hl) hnone
        (Or.inr ⟨⟨_, by simp [allocEnv, allocE]; rfl, rfl⟩, hpf0⟩)⟩,
    ⟨th.nalloc, Nat.le_refl _, by show th.nalloc < (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.nalloc; have : (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.nalloc = th.nalloc + 1 := hna; omega, rfl⟩,
    ?_⟩
  rw [hHe, hR0]
  intro k
  simp only [Res.add_apply, Res.zero_apply]
  omega

end TermAllocStepR
