import WeakCore.TermOwnK3
import WeakCore.TermAllocStepR
import WeakCore.TermAllocTOutT
import WeakCore.TermTyped
/-! # TermAllocK3 — (Lend) the own-key step conclusion at an alloc move

`stepK3_alloc` is `TermOwnK3.stepK3_newBuf`'s twin for an `AllocRes` result: the fresh label is not the tracked
`xl` (`fresh_ne_of_sto`), the handle's `Res.one (.own lbl)` does not count at `xl`, private holding is unchanged off
the new (empty-holding) buffer.  Nothing here is compiled yet (draft). -/

namespace TermAllocK3
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermCert TermSound TermMem TermFul TermStep TermGlob
open TermCut TermSys TermTyped TermMain TermOwnX2 TermOwnHeldQ TermAllocStep TermAllocStepR
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- (Lend) **The thread's next fresh label is not an allocated cell** (`FreshLP`). -/
theorem fresh_ne_of_sto {g : G} {E : TEnv} {s : St} {xl : AllocLabel} (hfr : FreshLP g E s) (hxl : E.sto xl ≠ none) :
    xl ≠ freshLabel g.lbase g.n g.i s.nalloc :=
  fun e => hxl (by rw [e]; exact (hfr.1 s.nalloc (Nat.le_refl _)).1)

/-- (Lend) `tysUpd` across an alloc move is the identity (`withS` keeps the records). -/
theorem tysUpd_alloc {t : AllocLabel → Option (Ty × Bool)} {th th' : TTh} (h : th'.tys = th.tys) :
    tysUpd t th th' = t := by
  funext l
  simp [tysUpd, h]

/-- (Lend) An alloc result only grows memory. -/
theorem allocRes_size {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) : mem.size ≤ r.1.size := by
  obtain ⟨_, _, _, _, _, m, us, vals, -, -, -, rfl, -⟩ := hA
  exact (allocBufL_grows _ (m * nWords us) vals (stOf mem pairs th)).1.1

/-- (Lend) An alloc result keeps the thread's allocation records. -/
theorem allocRes_tys {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) : r.2.2.tys = th.tys := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, rfl, -⟩ := hA
  rfl

/-- (Lend) **`stepK3_newBuf` for an alloc move.**  Same arguments as `stepK3_newBuf`
(`hterm`/`hniA`/`hCk`/`hP`/`hPS` replaced by `hp`/`hbf`/`hA`). -/
theorem stepK3_alloc {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {Rf Rs HP : Res} {xl : AllocLabel} {r : Memory × List Ts × TTh}
    (hp : g.p = p)
    (hT : TypedK p η cx th.term) (hi : FInvR ρ η th.σs (ResumeR p th.stack Rs) cx th.env Rf)
    (hE : EnvOK p η) (htv : TvOK cx) (hm : MemInv g (CE η) (stOf mem pairs th)) (hbf : g.boxFence = true)
    (hH : MemHeldP (CE η) (stOf mem pairs th) HP) (hnie : StoNIE (CE η)) (hxl : (CE η).sto xl ≠ none)
    (hRP : RetPw th.σs th.stack cx.ret)
    (hTyE : TyOKE g (CE η)) (hRc : RecFresh g g.i th.nalloc) (hDy : DyFr p annNew (progTgts p) η th.σs th.term)
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    StepC p g xl (CE η) (stOf mem pairs th) th (Rf + Rs) HP r := by
  obtain ⟨x, nm, a, e, τ, m, us, vals, hterm, hok, rfl, hX, -, hm', hRE, hent⟩ :=
    allocRes_parts hp hT hi hE htv hm hbf hRP hTyE hDy hA
  obtain ⟨-, -, -, hfr, -, -, -, -, -, -, -⟩ := id hm
  obtain ⟨hnone, -, -, -, hpf0⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  obtain ⟨hg, hpr, hna⟩ := allocBufL_grows (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)
  have hsto : (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).sto (freshLabel g.lbase g.n g.i th.nalloc) = some ⟨(.array (.lit m) τ), some η.tid⟩ := allocE_eq
  have hne : ∀ l, l ≠ (freshLabel g.lbase g.n g.i th.nalloc) → (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).sto l = (CE η).sto l := fun _ hl => allocE_ne hl
  have hX0 := memHeldOn_off hH (l := (freshLabel g.lbase g.n g.i th.nalloc)) (fun h => by
    obtain ⟨⟨c0, hc0, -⟩, -⟩ := h; rw [hnone] at hc0; cases hc0)
  have hX' := memHeldOn_tr (Q' := fun l' => Priv (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) l' ∧ l' ≠ (freshLabel g.lbase g.n g.i th.nalloc)) (E' := (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)))
    (s' := (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1) hX0
    (fun l => ⟨fun ⟨⟨⟨c, hc, ho⟩, hp'⟩, hne'⟩ => ⟨⟨⟨c, by rw [hne l hne'] at hc; exact hc, ho⟩, hp'⟩, hne'⟩,
      fun ⟨⟨⟨c, hc, ho⟩, hp'⟩, hne'⟩ => ⟨⟨⟨c, by rw [hne l hne']; exact hc, ho⟩, hp'⟩, hne'⟩⟩)
    (fun l' h => hne l' h.2) (fun l' h => bumpIni_other _ _ _ _ h.2) (fun l' h => bumpIni_other _ _ _ _ h.2)
    (fun _ _ => rfl) rfl rfl
    (fun l' h o w hl => LatestNP_growsAtA hg hpr h.2 hl)
    (fun h => ValOfR_mono (η₁ := CE η) (η₂ := (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ))) rfl rfl (fun l c h' => allocE_sub hnone h')
      (bumpIni_le _ _ _) h (hri := bumpIni_le _ _ _))
  have hxne : xl ≠ (freshLabel g.lbase g.n g.i th.nalloc) := fresh_ne_of_sto hfr hxl
  have htu := tysUpd_alloc (t := g.tys) (th := th)
    (th' := withS { th with term := e, env := (x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
      [(allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).2]) :: th.env }
      (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1) rfl
  have hnaS : (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.nalloc = th.nalloc + 1 := hna
  refine ⟨(allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)), Rf + Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc)) + Rs, Res.zero + HP, hRE, hm',
    memHeldOn_unfocus hX' hent (Priv_of hsto rfl hpf0), fun l cl hcl => ?_,
    fun h => hxl (by rw [hne xl hxne] at h; exact h), ?_,
    anchStep_fresh hX (bumpIf_nb hterm (hop := by intro _ _ _ h; cases h) _) (fun _ hl => allocE_ne hl) hpf0
      (fun _ hl => bumpIni_other _ _ _ _ hl) hnone (Priv_of hsto rfl hpf0), ?_, ?_⟩
  · by_cases hl : l = (freshLabel g.lbase g.n g.i th.nalloc)
    · subst hl; rw [hsto] at hcl; cases hcl
      simpa [noIallV] using (lendCell_noIall_affine hok).1
    · rw [hne l hl] at hcl; exact hnie l cl hcl
  · have h2 : Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc)) (.own xl) = 0 := by simp [Res.one]; exact hxne
    simp only [Res.add_apply, Res.zero_apply]
    omega
  · rw [htu]
    intro l t c ht hc
    by_cases hl : l = (freshLabel g.lbase g.n g.i th.nalloc)
    · subst hl; exact absurd ht (hRc th.nalloc (Nat.le_refl _) t)
    · rw [hne l hl] at hc; exact hTyE l t c ht hc
  · rw [htu]
    exact RecFresh_mono hRc (by show th.nalloc ≤ (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.nalloc; omega)

/-- (Lend) **`OwnXLe` across an alloc move** (`TermOwnX2.OwnXStepA`, consumed by `ownXLe_run`):
`stepK3_alloc` at the move's `AllocRes`, the anchor step's write-location fact from `TermTyped.allocWL`, and `gOf`
unchanged (`TermAllocTOut.gOf_alloc`). -/
theorem ownXStepA_all {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {x : AllocLabel} {n : Nat} :
    TermOwnX2.OwnXStepA p k arch i x n := by
  intro E0 c c' h _ hM
  obtain ⟨th, E, Tot, HP, hth, hT, hm, hP, hb, hnie, hsx, hle, hx, hA, hTy, hRc⟩ := h
  obtain ⟨th0, th', h0, hth', hR⟩ := hM.res
  rw [hth] at h0; cases h0
  obtain ⟨ρ, η, cx, Rf, Rs, rfl, hE, hTK, htv, hFI, rfl, hRP, hDy⟩ := hT
  obtain ⟨E', Tot', HP', hT', hm', hH', hnie', hsto', hle', hAS, hTy', hRc'⟩ :=
    stepK3_alloc (g := gOf p k arch c i) rfl hTK hFI hE htv hm hb hP hnie hsx hRP hTy hRc hDy hR
  obtain ⟨hx', hA'⟩ := hAS E0 hx hA hm.2.2.2.1 hm'
    (fun _ => ⟨allocRes_size hR, fun Eu => TermTyped.allocWL hR Eu (CE η) E'⟩)
  have hg := TermAllocTOut.gOf_alloc (p := p) (k := k) (arch := arch) hM i
  have htu : tysUpd (gOf p k arch c i).tys th (c'.mem, c'.pairs, th').2.2 = (gOf p k arch c i).tys :=
    tysUpd_alloc (allocRes_tys hR)
  refine ⟨th', E', Tot', HP', hth', hT', by rw [hg]; exact hm', hH', by rw [hg]; exact hb, hnie', hsto',
    Nat.le_trans hle' hle, hx', hA', ?_, ?_⟩
  · rw [hg]; rw [htu] at hTy'; exact hTy'
  · rw [hg]; rw [htu] at hRc'; exact hRc'

end TermAllocK3
